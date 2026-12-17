import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxDist
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxJac

/-!
# Proof of `vol_le_of_end` (helper file; `vol_le_end` is the statement)

Plan: `vol{r ≤ R} ≤ vol{r ≤ ρ} + vol(endMap '' {ρ < |z|² ≤ R})`, `ρ = max (R₁+1) 4`.
1. `vol_image_le`: the library's `IsLocalDiffeomorphOn.setLIntegral_riemannianVolume_image` needs injectivity;
   cover the annulus by countably many measurable pieces on which `endMap` is injective (local injectivity,
   second countability), sum up: `vol (endMap '' A) ≤ ∫⁻_A √det gram`.
2. `jacobian_le`: `√det gram(endMap) ≤ C t` for `t ≥ T₀`. NOTE: Hadamard's inequality on the coordinate basis only
   gives `t²` (hence `R⁴`); the true size `√det g_TN = 32 (t-2)` needs `det g_TN = V² (det D)²`, `D` the
   `4×4` matrix with rows `dx₀, dx₁, dx₂, θ`, and `P ≤ (1+δ) G` as quadratic forms from `|P-G| ≤ C e^{-ct}`
   with `G ≥ (c/t)|v|²`.
3. `haar_ball_le`: Haar measure of `{|z|² ≤ R}` in `ℂ²` is `≤ C R²`.
-/

namespace EinsteinSmallDiameter.Construction.AHEndAux

open EinsteinSmallDiameter.Construction AHEndModel MeasureTheory
open scoped Manifold ENNReal ContDiff
open Bundle

variable (AH : AtiyahHitchinData)

noncomputable local instance : IsContinuousRiemannianBundle E4 (fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- Step 1: volume of the image of a measurable set in the end is at most the integral of the Jacobian. -/
theorem vol_image_le (b : Module.Basis (Fin 4) ℝ C2) (A : Set C2) (hA : MeasurableSet A)
    (hAR : A ⊆ {z | AH.R₁ < sqNorm z}) :
    TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y (AH.endMap '' A) ≤
      ∫⁻ z in A, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘(ℝ, E4)) b AH.endMap z) ∂b.addHaar := by
  classical
  have hSopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hdim : Module.finrank ℝ C2 = Module.finrank ℝ E4 := by
    rw [Module.finrank_prod]; simp [Complex.finrank_real_complex, E4]; exact finrank_euclideanSpace_fin.symm
  have hdiff : ∀ z, AH.R₁ < sqNorm z → MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z :=
    fun z hz => (AH.endMap_smooth.contMDiffAt (hSopen.mem_nhds hz)).mdifferentiableAt (by simp)
  have hloc : ∀ z ∈ {z : C2 | AH.R₁ < sqNorm z}, ∃ U : Set C2, IsOpen U ∧ z ∈ U ∧
      U ⊆ {z : C2 | AH.R₁ < sqNorm z} ∧ Set.InjOn AH.endMap U := by
    intro z hz
    obtain ⟨Φ, hΦ, heq⟩ := AH.endMap_localDiffeo ⟨z, hz⟩
    refine ⟨Φ.source ∩ {z : C2 | AH.R₁ < sqNorm z}, Φ.open_source.inter hSopen, ⟨hΦ, hz⟩,
      Set.inter_subset_right, ?_⟩
    intro a ha a' ha' h
    rw [heq ha.1, heq ha'.1] at h
    exact Φ.toPartialEquiv.injOn ha.1 ha'.1 h
  choose! U hUo hUz hUS hUi using hloc
  obtain ⟨t, htS, htc, htcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := {z : C2 | AH.R₁ < sqNorm z})
    (f := U) (fun z hz => mem_nhdsWithin_of_mem_nhds ((hUo z hz).mem_nhds (hUz z hz)))
  rcases t.eq_empty_or_nonempty with ht | ht
  · have : A = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      have := htcov (hAR hz)
      simp [ht] at this
    simp [this]
  obtain ⟨u, hu⟩ := htc.exists_eq_range ht
  set V : ℕ → Set C2 := fun n => U (u n) with hV
  have hVo : ∀ n, IsOpen (V n) := fun n => hUo _ (htS (hu ▸ Set.mem_range_self n))
  have hVS : ∀ n, V n ⊆ {z : C2 | AH.R₁ < sqNorm z} := fun n => hUS _ (htS (hu ▸ Set.mem_range_self n))
  have hVi : ∀ n, Set.InjOn AH.endMap (V n) := fun n => hUi _ (htS (hu ▸ Set.mem_range_self n))
  have hcov : A ⊆ ⋃ n, V n := by
    intro z hz
    have := htcov (hAR hz)
    simp only [Set.mem_iUnion, hu, Set.mem_range] at this
    obtain ⟨x, ⟨n, rfl⟩, hx⟩ := this
    exact Set.mem_iUnion.2 ⟨n, hx⟩
  set B : ℕ → Set C2 := fun n => A ∩ disjointed V n with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n =>
    hA.inter (MeasurableSet.disjointed (fun m => (hVo m).measurableSet) n)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun m n hmn =>
    ((disjoint_disjointed V) hmn).mono Set.inter_subset_right Set.inter_subset_right
  have hBU : (⋃ n, B n) = A := by
    rw [hB, ← Set.inter_iUnion, iUnion_disjointed]
    exact Set.inter_eq_left.2 hcov
  have hBsub : ∀ n, B n ⊆ V n := fun n z hz => disjointed_subset V n hz.2
  calc TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y (AH.endMap '' A)
      = TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y (⋃ n, AH.endMap '' B n) := by
        rw [← Set.image_iUnion, hBU]
    _ ≤ ∑' n, TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y (AH.endMap '' B n) := measure_iUnion_le _
    _ = ∑' n, ∫⁻ z in B n, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘(ℝ, E4)) b AH.endMap z)
          ∂b.addHaar := by
        congr 1; ext n
        have := b.setLIntegral_riemannianVolume_image_of_injOn hdim (hBm n) ((hVi n).mono (hBsub n))
          (fun x hx => hdiff x (hVS n (hBsub n hx))) (fun _ => 1)
        simpa using this
    _ = ∫⁻ z in A, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘(ℝ, E4)) b AH.endMap z)
          ∂b.addHaar := by
        rw [← hBU]
        exact (lintegral_iUnion hBm hBd _).symm

/-- Step 2: the Jacobian grows like `t = |z|²` (for the standard basis). -/
theorem jacobian_le (b : Module.Basis (Fin 4) ℝ C2) (hb : ∀ a, b a = basis a) :
    ∃ T₀ C : ℝ, ∀ z, T₀ ≤ sqNorm z → TauCeti.riemannianJacobian (I := 𝓘(ℝ, E4)) b AH.endMap z ≤ C * sqNorm z := by
  refine ⟨max (max 4 (AH.R₁ + 1)) (30720 * (AH.C 0 + 1) / AH.c ^ 5), 1440, fun z hz => ?_⟩
  have h4 : 4 ≤ sqNorm z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hR : AH.R₁ < sqNorm z := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz; linarith
  have hT : 30720 * (AH.C 0 + 1) / AH.c ^ 5 ≤ sqNorm z := le_trans (le_max_right _ _) hz
  have hε := exp_decay_small (AH.C 0) AH.c (sqNorm z) AH.c_pos (C0_nonneg AH) (by linarith) hT
  have hdet := jac_det_le AH z hR h4 hε
  have hg : Matrix.gram ℝ (fun i => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (b i)) =
      Matrix.of (pullMetric AH.endMap z) := by
    ext i j
    simp [Matrix.gram_apply, pullMetric, hb]
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hg, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_nonneg (sqNorm z)]

/-- Step 3: Haar measure of balls of `ℂ²`. -/
theorem haar_ball_le (b : Module.Basis (Fin 4) ℝ C2) :
    ∃ C : ℝ, ∀ R : ℝ, 1 ≤ R → b.addHaar {z : C2 | sqNorm z ≤ R} ≤ ENNReal.ofReal (C * R ^ 2) := by
  have hfin : Module.finrank ℝ C2 = 4 := by
    rw [Module.finrank_prod]; simp [Complex.finrank_real_complex]
  refine ⟨(b.addHaar (Metric.ball 0 1)).toReal, fun R hR => ?_⟩
  have hR0 : 0 ≤ R := by linarith
  have hsub : {z : C2 | sqNorm z ≤ R} ⊆ Metric.closedBall (0 : C2) (Real.sqrt R) := by
    intro z hz
    simp only [Set.mem_setOf_eq, sqNorm] at hz
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    apply max_le
    · apply Real.le_sqrt_of_sq_le
      have := Complex.normSq_nonneg z.2
      rw [Complex.sq_norm]; linarith
    · apply Real.le_sqrt_of_sq_le
      have := Complex.normSq_nonneg z.1
      rw [Complex.sq_norm]; linarith
  refine (measure_mono hsub).trans ?_
  rw [Measure.addHaar_closedBall _ _ (Real.sqrt_nonneg R), hfin]
  have : Real.sqrt R ^ 4 = R ^ 2 := by
    rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hR0]
  rw [this, mul_comm, ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := b.addHaar)).ne]
  rw [← ENNReal.ofReal_mul (by positivity)]
  simp

/-- The real basis `(1,0), (i,0), (0,1), (0,i)` of `ℂ²` as a `Module.Basis`. -/
noncomputable def stdBasis : Module.Basis (Fin 4) ℝ C2 :=
  (Complex.basisOneI.prod Complex.basisOneI).reindex finSumFinEquiv

theorem stdBasis_apply (a : Fin 4) : stdBasis a = basis a := by
  fin_cases a <;> simp [stdBasis, basis, Module.Basis.prod_apply] <;> rfl

/-- `{r ≤ ρ}` is compact. -/
theorem sublevel_compact (ρ : ℝ) : IsCompact {y : AH.Y | AH.r y ≤ ρ} := by
  have hmem : {y : AH.Y | ρ < AH.r y} ∈ Filter.cocompact AH.Y :=
    AH.r_tendsto.eventually (Filter.eventually_gt_atTop ρ)
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 hmem
  refine hK.of_isClosed_subset (isClosed_le AH.r_continuous continuous_const) ?_
  intro y hy
  by_contra hyK
  have := hKs hyK
  simp only [Set.mem_setOf_eq] at this hy
  linarith

/-- **`vol_le_of_end`** (statement of the lemma). -/
theorem vol_le_end : ∃ Cvol : ℝ, ∀ R : ℝ, 1 ≤ R →
    TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y {y | AH.r y ≤ R} ≤ ENNReal.ofReal (Cvol * R ^ 3) := by
  obtain ⟨T₀, C, hJ⟩ := jacobian_le AH stdBasis stdBasis_apply
  obtain ⟨Ch, hH⟩ := haar_ball_le stdBasis
  set ρ : ℝ := max (max (AH.R₁ + 1) 4) T₀ with hρ
  have hρR : AH.R₁ < ρ := by
    have := le_trans (le_max_left _ _) (le_max_left (max (AH.R₁ + 1) 4) T₀); linarith
  have hρ1 : 1 ≤ ρ := by
    have := le_trans (le_max_right (AH.R₁ + 1) 4) (le_max_left (max (AH.R₁ + 1) 4) T₀); linarith
  set K0 : ℝ := (TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y {y | AH.r y ≤ ρ}).toReal with hK0
  have hfin : TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y {y | AH.r y ≤ ρ} < ⊤ :=
    (sublevel_compact AH ρ).measure_lt_top
  have hC0 : 0 ≤ max C 0 := le_max_right _ _
  have hCm : 0 ≤ max Ch 0 := le_max_right _ _
  have hK0nn : 0 ≤ K0 := ENNReal.toReal_nonneg
  refine ⟨K0 + max C 0 * max Ch 0, fun R hR => ?_⟩
  set A : Set C2 := {z | ρ < sqNorm z} ∩ {z | sqNorm z ≤ R} with hA
  have hAm : MeasurableSet A :=
    (isOpen_lt continuous_const sqNorm_cont).measurableSet.inter
      (isClosed_le sqNorm_cont continuous_const).measurableSet
  have hAR : A ⊆ {z | AH.R₁ < sqNorm z} := fun z hz => lt_trans hρR hz.1
  have hsplit : {y : AH.Y | AH.r y ≤ R} ⊆ {y | AH.r y ≤ ρ} ∪ AH.endMap '' A := by
    intro y hy
    by_cases h : AH.r y ≤ ρ
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨z, hz, rfl⟩ := AH.endMap_surj y (lt_trans hρR h)
      have hy' : AH.r (AH.endMap z) ≤ R := hy
      rw [AH.r_endMap z hz] at h hy'
      exact ⟨z, ⟨h, hy'⟩, rfl⟩
  have h1 := vol_image_le AH stdBasis A hAm hAR
  have h2 : ∫⁻ z in A, ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘(ℝ, E4)) stdBasis AH.endMap z)
        ∂stdBasis.addHaar ≤ ENNReal.ofReal (max C 0 * R) * stdBasis.addHaar A := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hAm fun z hz => ENNReal.ofReal_le_ofReal ?_
    refine (hJ z (le_trans (le_max_right _ _) (le_of_lt (show ρ < sqNorm z from hz.1)))).trans ?_
    have hzρ : ρ < sqNorm z := hz.1
    have ht0 : 0 ≤ sqNorm z := by linarith [hρ1, hzρ]
    calc C * sqNorm z ≤ max C 0 * sqNorm z := mul_le_mul_of_nonneg_right (le_max_left _ _) ht0
      _ ≤ max C 0 * R := mul_le_mul_of_nonneg_left hz.2 (le_max_right _ _)
  have h3 : stdBasis.addHaar A ≤ ENNReal.ofReal (max Ch 0 * R ^ 2) :=
    (measure_mono (fun z hz => hz.2 : A ⊆ {z : C2 | sqNorm z ≤ R})).trans
      ((hH R hR).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))))
  have hR0 : 0 ≤ R := by linarith
  calc TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y {y | AH.r y ≤ R}
      ≤ TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y ({y | AH.r y ≤ ρ} ∪ AH.endMap '' A) := measure_mono hsplit
    _ ≤ TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y {y | AH.r y ≤ ρ} +
          TauCeti.riemannianVolume 𝓘(ℝ, E4) AH.Y (AH.endMap '' A) := measure_union_le _ _
    _ ≤ ENNReal.ofReal K0 + ENNReal.ofReal (max C 0 * R) * ENNReal.ofReal (max Ch 0 * R ^ 2) := by
        gcongr
        · rw [hK0, ENNReal.ofReal_toReal hfin.ne]
        · exact h1.trans (h2.trans (by gcongr))
    _ = ENNReal.ofReal (K0 + max C 0 * R * (max Ch 0 * R ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hK0nn (by positivity)]
    _ ≤ ENNReal.ofReal ((K0 + max C 0 * max Ch 0) * R ^ 3) := by
        apply ENNReal.ofReal_le_ofReal
        have hR3 : 1 ≤ R ^ 3 := one_le_pow₀ hR
        nlinarith [mul_nonneg hC0 hCm, mul_nonneg hK0nn (sub_nonneg.2 hR3)]

end EinsteinSmallDiameter.Construction.AHEndAux
