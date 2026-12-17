import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Approx.VolumeGeneric

/-! Helpers for `VolumeCore` (V4): pointwise Jacobian bound for `toWithMetric ∘ c ∘ f`. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff MatrixOrder

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The bilinear form `(u,v) ↦ formInner w (D u) (D v)` as a `LinearMap`. -/
noncomputable def vca_bil (w : Alt 3) (D : E7 →L[ℝ] E7) : E7 →ₗ[ℝ] E7 →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => Assembly.formInner w (D u) (D v))
    (fun u u' v => by simp) (fun a u v => by simp) (fun u v v' => by simp) (fun a u v => by simp)

theorem vca_bil_apply (w : Alt 3) (D : E7 →L[ℝ] E7) (u v : E7) :
    vca_bil w D u v = Assembly.formInner w (D u) (D v) := rfl

theorem vca_bil_symm (w : Alt 3) (D : E7 →L[ℝ] E7) (u v : E7) : vca_bil w D u v = vca_bil w D v u := by
  rw [vca_bil_apply, vca_bil_apply]; exact Assembly.formInner_symm _ _ _

theorem vca_det_le (w φQ : Alt 3) (D : E7 →L[ℝ] E7) (A : ℝ) (hA : 0 ≤ A)
    (hle : ∀ w' : E7, Assembly.formInner w (D w') (D w') ≤ A * Assembly.formInner φQ w' w')
    (u : Fin 7 → E7) :
    (Matrix.of fun i j : Fin 7 => vca_bil w D (u i) (u j)).det ≤
      A ^ 7 * (Matrix.of fun i j : Fin 7 => Assembly.formInner φQ (u i) (u j)).det := by
  have hp : ∀ v, 0 ≤ vca_bil w D v v := fun v => by
    rw [vca_bil_apply]
    by_cases hv : D v = 0
    · rw [hv]; simp [Assembly.formInner_apply]
    · exact (Assembly.formInner_pos _ _ hv).le
  have := vg_det_gram_le (n := Fin 7) (V := E7) (A := A) (vca_bil w D)
    (vca_bil φQ (ContinuousLinearMap.id ℝ E7)) (vca_bil_symm _ _) (vca_bil_symm _ _) hp hA
    (fun v => by simpa [vca_bil_apply] using hle v) u
  simpa [vca_bil_apply] using this

theorem vca_jac_le (D : G2Datum) {Q : Type} [TopologicalSpace Q] [ChartedSpace E7 Q]
    (c : Q → D.M) (f : E7 → Q) (x : E7)
    (hf : MDifferentiableAt 𝓘₇ 𝓘₇ f x) (hc : MDifferentiableAt 𝓘₇ 𝓘₇ c (f x)) (φQ : Alt 3) (A : ℝ)
    (hA : 0 ≤ A)
    (hle : ∀ w : E7, Assembly.formInner (D.φ (c (f x))) (mfderiv 𝓘₇ 𝓘₇ c (f x) w) (mfderiv 𝓘₇ 𝓘₇ c (f x) w) ≤
      A * Assembly.formInner φQ w w) :
    TauCeti.riemannianJacobian (I := 𝓘₇) G2.eb.toBasis
        (fun y => TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) (c (f y))) x ≤
      Real.sqrt A ^ 7 * Real.sqrt (Matrix.of fun i j : Fin 7 =>
        Assembly.formInner φQ (mfderiv 𝓘₇ 𝓘₇ f x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ f x (E7.e j))).det := by
  classical
  set g := Assembly.formMetric D with hg
  have hgd : MDifferentiableAt 𝓘₇ 𝓘₇ (TauCeti.WithMetric.toWithMetric g) (c (f x)) :=
    ((TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).mdifferentiable
      (by simp)) _
  have hcf : MDifferentiableAt 𝓘₇ 𝓘₇ (c ∘ f) x := hc.comp x hf
  have hd : mfderiv 𝓘₇ 𝓘₇ (fun y => TauCeti.WithMetric.toWithMetric g (c (f y))) x =
      (mfderiv 𝓘₇ 𝓘₇ (TauCeti.WithMetric.toWithMetric g) (c (f x))).comp
        ((mfderiv 𝓘₇ 𝓘₇ c (f x)).comp (mfderiv 𝓘₇ 𝓘₇ f x)) := by
    have h1 := mfderiv_comp x hgd hcf
    have h2 := mfderiv_comp x hc hf
    exact h1.trans (by rw [h2]; rfl)
  have hgram : Matrix.gram ℝ (fun i => mfderiv 𝓘₇ 𝓘₇
      (fun y => TauCeti.WithMetric.toWithMetric g (c (f y))) x (G2.eb.toBasis i)) =
      Matrix.of fun i j : Fin 7 => vca_bil (D.φ (c (f x))) (mfderiv 𝓘₇ 𝓘₇ c (f x))
        (mfderiv 𝓘₇ 𝓘₇ f x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ f x (E7.e j)) := by
    ext i j
    have hv : ∀ v : E7, mfderiv 𝓘₇ 𝓘₇
        (fun y => TauCeti.WithMetric.toWithMetric g (c (f y))) x v =
        mfderiv 𝓘₇ 𝓘₇ c (f x) (mfderiv 𝓘₇ 𝓘₇ f x v) := fun v => by
      rw [hd]
      exact TauCeti.WithMetric.mfderiv_toWithMetric_apply (g := g) _ _
    have hb : ∀ i, (G2.eb.toBasis i : E7) = E7.e i := fun i => by
      rw [OrthonormalBasis.coe_toBasis]; exact G2.eb_apply i
    rw [Matrix.gram_apply, Matrix.of_apply, TauCeti.WithMetric.inner_def,
      TauCeti.WithMetric.mfderiv_ofWithMetric_apply, TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
      hb i, hb j, hv, hv]
    rfl
  unfold TauCeti.riemannianJacobian
  rw [hgram]
  have hdet := vca_det_le (D.φ (c (f x))) φQ (mfderiv 𝓘₇ 𝓘₇ c (f x)) A hA hle
    (fun i : Fin 7 => mfderiv 𝓘₇ 𝓘₇ f x (E7.e i))
  have hs : Real.sqrt (A ^ 7) = Real.sqrt A ^ 7 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    rw [← pow_add, ← two_mul, pow_mul, Real.sq_sqrt hA]
  rw [← hs, ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hdet


theorem vca_injOn_comp {Q N : Type} [TopologicalSpace Q] [ChartedSpace E7 Q] [TopologicalSpace N] [ChartedSpace E7 N]
    {c : Q → N} (hc : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ c) {f : E7 → Q} {x : E7}
    (hcont : ContinuousAt f x) (V : Set E7) (hV : V ∈ 𝓝 x) (hinj : InjOn f V) :
    ∃ V' ∈ 𝓝 x, InjOn (c ∘ f) V' := by
  obtain ⟨Φ, hx, heq⟩ := hc (f x)
  have hW : Φ.source ∈ 𝓝 (f x) := Φ.open_source.mem_nhds hx
  refine ⟨V ∩ f ⁻¹' Φ.source, Filter.inter_mem hV (hcont hW), ?_⟩
  intro a ha b hb hab
  have h1 : c (f a) = Φ (f a) := heq ha.2
  have h2 : c (f b) = Φ (f b) := heq hb.2
  have : Φ (f a) = Φ (f b) := by
    rw [← h1, ← h2]; exact hab
  exact hinj ha.1 hb.1 (Φ.toPartialEquiv.injOn ha.2 hb.2 this)


theorem vca_sum_scale {α : Type*} [MeasurableSpace α] (μ : Measure α) (Sn : ℕ → Set α) (J : ℕ → α → ℝ)
    (c C : ℝ) (hc : 0 ≤ c) (X : ℝ≥0∞)
    (h : ∑' n, ∫⁻ x in Sn n, ENNReal.ofReal (J n x) ∂μ ≤ ENNReal.ofReal C * X) :
    ∑' n, ∫⁻ x in Sn n, ENNReal.ofReal (c * J n x) ∂μ ≤ ENNReal.ofReal (c * C) * X := by
  have e : ∀ n, ∫⁻ x in Sn n, ENNReal.ofReal (c * J n x) ∂μ =
      ENNReal.ofReal c * ∫⁻ x in Sn n, ENNReal.ofReal (J n x) ∂μ := fun n => by
    simp_rw [ENNReal.ofReal_mul hc]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hc, mul_assoc]
  exact mul_le_mul_right h _


variable {I : ConstructionInput} {K : ℝ → ℝ}

theorem vca_upper_assembly (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (F : Fam) (A : Set E3)
    (B : Set I.AH.Y) (Acst : ℝ) (hAcst : 0 ≤ Acst)
    (hcmp : ∀ q : CoreCover I.P I.AH, q.1.1 ∈ A → q.1.2 ∈ B → ∀ w : E7,
      Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ≤
        Acst * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w)
    (f : ℕ → E7 → CoreCover I.P I.AH) (Sn : ℕ → Set E7) (hS : ∀ n, MeasurableSet (Sn n))
    (hcov : {q : CoreCover I.P I.AH | q.1.1 ∈ A ∧ q.1.2 ∈ B} ⊆ ⋃ n, f n '' Sn n)
    (hprop : ∀ n, ∀ x ∈ Sn n, (f n x).1.1 ∈ A ∧ (f n x).1.2 ∈ B ∧ ContMDiffAt 𝓘₇ 𝓘₇ ∞ (f n) x ∧
      ∃ V ∈ 𝓝 x, InjOn (f n) V) :
    rvol (S.datum hgs hLb hτ) {z | z.ofWithMetric ∈ coreMap I F '' {q | q.1.1 ∈ A ∧ q.1.2 ∈ B}} ≤
      ∑' n, ∫⁻ x in Sn n, ENNReal.ofReal (Real.sqrt Acst ^ 7 * Real.sqrt (Matrix.of fun i j : Fin 7 ↦
          Assembly.formInner (atPoint (phiProd I.P I.AH) (f n x))
            (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e j))).det) := by
  set D := S.datum hgs hLb hτ with hD
  set g := Assembly.formMetric D with hg
  let Fn : ℕ → E7 → TauCeti.WithMetric g := fun n y => TauCeti.WithMetric.toWithMetric g (coreMap I F (f n y))
  have hsub : {z : TauCeti.WithMetric g | z.ofWithMetric ∈ coreMap I F '' {q | q.1.1 ∈ A ∧ q.1.2 ∈ B}} ⊆
      ⋃ n, Fn n '' Sn n := by
    intro z hz
    obtain ⟨q, hq, hqz⟩ := hz
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 (hcov hq)
    obtain ⟨x, hx, rfl⟩ := hn
    refine Set.mem_iUnion.2 ⟨n, x, hx, ?_⟩
    simp only [Fn, hqz]
  have hcs := (coreMap_smooth I F)
  have hcl := (coreMap_localDiffeo I F)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  refine ENNReal.tsum_le_tsum fun n => ?_
  have hmd : ∀ x ∈ Sn n, MDifferentiableAt 𝓘₇ 𝓘₇ (f n) x := fun x hx =>
    (hprop n x hx).2.2.1.mdifferentiableAt (by simp)
  have hdiffF : ∀ x ∈ Sn n, MDifferentiableAt 𝓘(ℝ, E7) 𝓘₇ (Fn n) x := fun x hx =>
    (((TauCeti.WithMetric.contMDiff_toWithMetric (g := g) (k := 1)).mdifferentiable (by simp)) _).comp x
      ((hcs.mdifferentiable (by simp)) _ |>.comp x (hmd x hx))
  have hloc : ∀ x ∈ Sn n, ∃ V ∈ 𝓝 x, InjOn (Fn n) V := fun x hx => by
    obtain ⟨V, hV, hVi⟩ := (hprop n x hx).2.2.2
    obtain ⟨V', hV', hV'i⟩ := vca_injOn_comp hcl (hprop n x hx).2.2.1.continuousAt V hV hVi
    refine ⟨V', hV', fun a ha b hb hab => hV'i ha hb ?_⟩
    exact (TauCeti.WithMetric.toWithMetric_injective g) hab
  refine (vg_image_le_lintegral G2.eb.toBasis rfl (hS n) hloc hdiffF).trans ?_
  rw [OrthonormalBasis.addHaar_eq_volume]
  refine lintegral_mono_ae ?_
  refine (ae_restrict_iff' (hS n)).2 (Filter.Eventually.of_forall fun x hx => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hxA, hxB, _, _⟩ := hprop n x hx
  have hq := (coreMap_localDiffeo I F) (f n x)
  let Bq : E7 ≃L[ℝ] E7 := hq.mfderivToContinuousLinearEquiv (by simp)
  have hpb : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) (f n x) =
      pullAlt (Bq : E7 →L[ℝ] E7) (atPoint S.φ (coreMap I F (f n x))) := by
    ext v
    have := TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (coreMap I F) S.φ (f n x) v
    refine this.trans ?_
    rfl
  have hp : IsPositive (atPoint S.φ (coreMap I F (f n x))) := S.positive _
  have hle : ∀ w : E7, Assembly.formInner (D.φ (coreMap I F (f n x)))
      (mfderiv 𝓘₇ 𝓘₇ (coreMap I F) (f n x) w) (mfderiv 𝓘₇ 𝓘₇ (coreMap I F) (f n x) w) ≤
      Acst * Assembly.formInner (atPoint (phiProd I.P I.AH) (f n x)) w w := fun w => by
    have h1 := hcmp (f n x) hxA hxB w
    rw [hpb, Assembly.formInner_pullAlt hp Bq] at h1
    exact h1
  exact vca_jac_le D (coreMap I F) (f n) x (hmd x hx) ((hcs.mdifferentiable (by simp)) _)
    (atPoint (phiProd I.P I.AH) (f n x)) Acst hAcst hle


/-- `coreVol_upper` from the parametrisation `core_param_cover` (given as hypothesis `hcp`). -/
theorem vca_coreVol_upper (S : ApproxSolution I (l4Inputs I) K) (hgs : I.P.gs < I.P.LT)
    (hLb : I.P.LT < Scales.Lb I.P) (hτ : Scales.τ₀ I.P ≠ 0) (F : Fam) (A : Set E3)
    (B : Set I.AH.Y) (Acst : ℝ) (hAcst : 0 ≤ Acst)
    (hcmp : ∀ q : CoreCover I.P I.AH, q.1.1 ∈ A → q.1.2 ∈ B → ∀ w : E7,
      Assembly.formInner (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap I F) S.φ) q) w w ≤
        Acst * Assembly.formInner (atPoint (phiProd I.P I.AH) q) w w)
    (hcp : ∃ (f : ℕ → E7 → CoreCover I.P I.AH) (Sn : ℕ → Set E7),
      (∀ n, MeasurableSet (Sn n)) ∧
      {q : CoreCover I.P I.AH | q.1.1 ∈ A ∧ q.1.2 ∈ B} ⊆ ⋃ n, f n '' Sn n ∧
      (∀ n, ∀ x ∈ Sn n, (f n x).1.1 ∈ A ∧ (f n x).1.2 ∈ B ∧ ContMDiffAt 𝓘₇ 𝓘₇ ∞ (f n) x ∧
        ∃ V ∈ 𝓝 x, InjOn (f n) V) ∧
      (∑' n, ∫⁻ x in Sn n, ENNReal.ofReal (Real.sqrt (Matrix.of fun i j : Fin 7 ↦
          Assembly.formInner (atPoint (phiProd I.P I.AH) (f n x))
            (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e i)) (mfderiv 𝓘₇ 𝓘₇ (f n) x (E7.e j))).det)) ≤
        ENNReal.ofReal (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4) * volume A *
          TauCeti.riemannianVolume 𝓘(ℝ, E4) I.AH.Y B) :
    rvol (S.datum hgs hLb hτ) {z | z.ofWithMetric ∈ coreMap I F '' {q | q.1.1 ∈ A ∧ q.1.2 ∈ B}} ≤
      ENNReal.ofReal (Real.sqrt Acst ^ 7 * (I.P.LT * I.P.L2 * I.P.L3 * I.P.gs ^ 4)) * volume A *
        TauCeti.riemannianVolume 𝓘(ℝ, E4) I.AH.Y B := by
  obtain ⟨f, Sn, hS, hcov, hprop, hsum⟩ := hcp
  refine (vca_upper_assembly S hgs hLb hτ F A B Acst hAcst hcmp f Sn hS hcov hprop).trans ?_
  rw [mul_assoc (ENNReal.ofReal _)]
  rw [mul_assoc (ENNReal.ofReal _)] at hsum
  exact vca_sum_scale volume Sn _ _ _ (by positivity) _ hsum

end Approx
end EinsteinSmallDiameter
