import EinsteinSmallDiameter.Approx.AtlasCptAux10
import EinsteinSmallDiameter.Approx.AtlasEndRawAux6
import EinsteinSmallDiameter.Approx.AtlasModelsDefsCore
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY0

/-!
# `exists_goodChartY`, helper 2: generic readings and the compact part

* `greadG AH f` — the reading of the metric of `Y` in an arbitrary chart `f : E4 → Y` (as `cptWReadG` for the triple);
  smooth where `f` is, with `C³` bounds on compact balls (`gread_bound`).
* `PreGood AH C G y` — an UNSQUASHED good chart `G` at `y` (smooth on `B(0, 2)`, `G 0 = y`, metric comparison and `C³`
  bounds of the readings on `B(0,1)`, `|r_Y(G v) − r_Y(y)| ≤ 1` on `B(0, 2)`); `GoodChartY` follows by composing with
  `sqBall 1` (`AtlasModelsCoreScalesAuxY3.lean`).
* `cpt_pre`: for every `ρ` a constant `C` such that every `y` with `r_Y y ≤ ρ` has a `PreGood` chart (finite cover
  `acpt_ydata` of `AtlasCptAux10`, unit-scaled).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreChartY

open Construction Existence Nil Phi1RR2 ShellReduceAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The reading of the metric of `Y` in an arbitrary chart `f : E4 → Y` (coefficients in the standard basis of `E4`). -/
noncomputable def greadG (AH : AtiyahHitchinData) (f : E4 → AH.Y) (z : E4) : Fin 4 → Fin 4 → ℝ :=
  fun a b => @inner ℝ (TangentSpace 𝓘₄ (f z)) _ (mfderiv 𝓘₄ 𝓘₄ f z (basisE4 a)) (mfderiv 𝓘₄ 𝓘₄ f z (basisE4 b))

theorem section_smooth (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) (v : E4) :
    ContMDiffOn 𝓘₄ (𝓘(ℝ, E4).tangent) ∞
      (fun z => (⟨f z, mfderiv 𝓘₄ 𝓘₄ f z v⟩ : TangentBundle 𝓘₄ AH.Y)) U := by
  have hT := hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn
  have hσ : ContMDiffOn 𝓘₄ (𝓘(ℝ, E4).tangent) ∞ (fun z : E4 => (⟨z, v⟩ : TangentBundle 𝓘₄ E4)) U := by
    intro z hz
    exact (contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (V := fun _ => v)).2 contDiffWithinAt_const
  have := hT.comp hσ (fun z hz => hz)
  refine this.congr (fun z hz => ?_)
  have hd : MDifferentiableAt 𝓘₄ 𝓘₄ f z :=
    ((hf.mdifferentiableOn (by simp)) z hz).mdifferentiableAt (hU.mem_nhds hz)
  exact (tangentMapWithin_eq_tangentMap (I := 𝓘₄) (I' := 𝓘₄) (f := f)
    (p := (⟨z, v⟩ : TangentBundle 𝓘₄ E4)) (hU.uniqueMDiffWithinAt hz) hd).symm

theorem gread_contDiffOn (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) : ContDiffOn ℝ ∞ (greadG AH f) U := by
  refine contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun b => ?_
  have h := ContMDiffOn.inner_bundle (IB := 𝓘₄) (n := ∞) (F := E4)
    (E := fun y : AH.Y => TangentSpace 𝓘₄ y) (IM := 𝓘₄) (b := f)
    (v := fun z => mfderiv 𝓘₄ 𝓘₄ f z (basisE4 a))
    (w := fun z => mfderiv 𝓘₄ 𝓘₄ f z (basisE4 b)) (s := U)
    (section_smooth AH f hU hf _) (section_smooth AH f hU hf _)
  exact contMDiffOn_iff_contDiffOn.1 h

theorem gread_bound (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) {ρ : ℝ} (hρ : closedBall (0 : E4) ρ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedBall (0 : E4) ρ, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (greadG AH f) z‖ ≤ C := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  exact exists_jet_bound (n := 3) hU ((gread_contDiffOn AH f hU hf).of_le h3) (isCompact_closedBall _ _) hρ

/-- Composition of a chart with the affine map `v ↦ z₀ + ε v`: the differential. -/
theorem mfderiv_aff (AH : AtiyahHitchinData) (f : E4 → AH.Y) (z₀ : E4) (ε : ℝ) (w : E4)
    (hf : MDifferentiableAt 𝓘₄ 𝓘₄ f (z₀ + ε • w)) (u : E4) :
    mfderiv 𝓘₄ 𝓘₄ (fun v => f (z₀ + ε • v)) w u = ε • mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) u := by
  have hA : HasFDerivAt (fun v : E4 => z₀ + ε • v) (ε • ContinuousLinearMap.id ℝ E4) w :=
    ((hasFDerivAt_id w).const_smul ε).const_add z₀
  have hAm : MDifferentiableAt 𝓘₄ 𝓘₄ (fun v : E4 => z₀ + ε • v) w := hA.differentiableAt.mdifferentiableAt
  have h1 := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) w (g := f) (f := fun v : E4 => z₀ + ε • v) hf hAm
  have h2 : mfderiv 𝓘₄ 𝓘₄ (fun v : E4 => z₀ + ε • v) w = ε • ContinuousLinearMap.id ℝ E4 := by
    rw [mfderiv_eq_fderiv]; exact hA.fderiv
  have h3 : mfderiv 𝓘₄ 𝓘₄ (fun v => f (z₀ + ε • v)) w = (mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w)).comp
      (ε • ContinuousLinearMap.id ℝ E4) := by
    rw [← h2]; exact h1
  rw [h3]
  show mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (ε • u) = _
  exact map_smul _ _ _

theorem gread_aff (AH : AtiyahHitchinData) (f : E4 → AH.Y) (z₀ : E4) (ε : ℝ) (w : E4)
    (hf : MDifferentiableAt 𝓘₄ 𝓘₄ f (z₀ + ε • w)) :
    greadG AH (fun v => f (z₀ + ε • v)) w = ε ^ 2 • greadG AH f (z₀ + ε • w) := by
  funext a b
  simp only [greadG, mfderiv_aff AH f z₀ ε w hf, Pi.smul_apply, smul_eq_mul]
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

theorem wread_aff (AH : AtiyahHitchinData) (f : E4 → AH.Y) (z₀ : E4) (ε : ℝ) (w : E4) (i : Fin 3)
    (hf : MDifferentiableAt 𝓘₄ 𝓘₄ f (z₀ + ε • w)) :
    cptWReadG AH (fun v => f (z₀ + ε • v)) i w = ε ^ 2 • cptWReadG AH f i (z₀ + ε • w) := by
  funext a b
  simp only [cptWReadG, mfderiv_aff AH f z₀ ε w hf, Pi.smul_apply, smul_eq_mul]
  have := ((AH.W i).val (f (z₀ + ε • w))).toContinuousMultilinearMap.map_smul_univ (fun _ : Fin 2 => ε)
    ![mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 a), mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 b)]
  have e : (![ε • mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 a), ε • mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 b)] :
      Fin 2 → TangentSpace 𝓘₄ (f (z₀ + ε • w))) = fun i => (fun _ : Fin 2 => ε) i •
        ![mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 a), mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 b)] i := by
    funext j; fin_cases j <;> rfl
  rw [e]
  have this' : ((AH.W i).val (f (z₀ + ε • w))) (fun j => (fun _ : Fin 2 => ε) j •
      ![mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 a), mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 b)] j) =
      (∏ _j : Fin 2, ε) • ((AH.W i).val (f (z₀ + ε • w)))
      ![mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 a), mfderiv 𝓘₄ 𝓘₄ f (z₀ + ε • w) (basisE4 b)] := this
  rw [this']
  simp [smul_eq_mul]

/-- Jets of a function composed with the affine map `v ↦ z₀ + ε v` on the unit ball. -/
theorem jb_comp_aff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (R : E4 → V) {U : Set E4}
    (hU : IsOpen U) (hR : ContDiffOn ℝ 3 R U) (z₀ : E4) (ε : ℝ)
    (hmaps : ∀ w ∈ ball (0 : E4) 1, z₀ + ε • w ∈ U) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ w ∈ ball (0 : E4) 1, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i R (z₀ + ε • w)‖ ≤ C) :
    JB 3 (ball (0 : E4) 1) (fun w => R (z₀ + ε • w))
      ((Nat.factorial 3 : ℝ) * C * (max (‖z₀‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3) := by
  have ha := jb_affine4G z₀ (ε • ContinuousLinearMap.id ℝ E4)
  have e : (fun p : E4 => z₀ + (ε • ContinuousLinearMap.id ℝ E4) p) = fun p => z₀ + ε • p := by
    funext p; simp
  rw [e] at ha
  exact JB.comp (n := 3) isOpen_ball hU hR ha hmaps hC0 hC


/-- An unsquashed good chart at `y` with constant `C`. -/
def PreGood (AH : AtiyahHitchinData) (C : ℝ) (G : E4 → AH.Y) (y : AH.Y) : Prop :=
  0 < C ∧ ContMDiffOn 𝓘₄ 𝓘₄ ∞ G (ball (0 : E4) 2) ∧ G 0 = y ∧ (mfderiv 𝓘₄ 𝓘₄ G 0).IsInvertible ∧
    (∀ w ∈ ball (0 : E4) 1, ∀ u : E4, C⁻¹ * ‖u‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ G w u‖ ^ 2 ∧
      ‖mfderiv 𝓘₄ 𝓘₄ G w u‖ ^ 2 ≤ C * ‖u‖ ^ 2) ∧
    (∀ v ∈ ball (0 : E4) 2, |AH.r (G v) - AH.r y| ≤ 1) ∧
    (∀ j ≤ 3, ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j (greadG AH G) w‖ ≤ C) ∧
    (∀ i : Fin 3, ∀ j ≤ 3, ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j (cptWReadG AH G i) w‖ ≤ C) ∧
    (∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j (fun w => hHat AH (AH.r (G w))) w‖ ≤ C)

theorem PreGood.mono {AH : AtiyahHitchinData} {C C' : ℝ} {G : E4 → AH.Y} {y : AH.Y} (h : PreGood AH C G y)
    (hC : C ≤ C') : PreGood AH C' G y := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hC' : 0 < C' := lt_of_lt_of_le h0 hC
  refine ⟨hC', h1, h2, h3, fun w hw u => ?_, h5, fun j hj w hw => (h6 j hj w hw).trans hC,
    fun i j hj w hw => (h7 i j hj w hw).trans hC, fun j hj1 hj3 w hw => (h8 j hj1 hj3 w hw).trans hC⟩
  obtain ⟨a, b⟩ := h4 w hw u
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ h0 hC) (by positivity)) a,
    b.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩

theorem exists_pos_le_fintype {ι : Type} [Fintype ι] (θ : ι → ℝ) (hθ : ∀ i, 0 < θ i) :
    ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ θ i := by
  classical
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · obtain ⟨i0, _, hmin⟩ := Finset.exists_min_image Finset.univ θ hne
    exact ⟨θ i0, hθ i0, fun i => hmin i (Finset.mem_univ i)⟩
  · exact ⟨1, one_pos, fun i => (hne ⟨i, Finset.mem_univ i⟩).elim⟩

theorem cptF_contMDiffOn (AH : AtiyahHitchinData) (yc : AH.Y) (A : E4 ≃L[ℝ] E4) :
    ContMDiffOn 𝓘₄ 𝓘₄ ∞ (cptF AH yc A) {z | extChartAt 𝓘₄ yc yc + A z ∈ (extChartAt 𝓘₄ yc).target} :=
  (contMDiffOn_extChartAt_symm yc).comp (contDiff_const.add A.contDiff).contMDiff.contMDiffOn (fun z hz => hz)

theorem isInv_of_lower (AH : AtiyahHitchinData) (G : E4 → AH.Y) {c : ℝ} (hc : 0 < c)
    (h : ∀ u : E4, c * ‖u‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ G 0 u‖ ^ 2) : (mfderiv 𝓘₄ 𝓘₄ G 0).IsInvertible := by
  have key : ∀ x : E4, mfderiv 𝓘₄ 𝓘₄ G 0 x = 0 → x = 0 := by
    intro x hx
    have h1 := h x
    rw [hx, norm_zero, zero_pow two_ne_zero] at h1
    have h3 : ‖x‖ ^ 2 ≤ 0 := by
      by_contra hh
      push Not at hh
      nlinarith [mul_pos hc hh]
    have : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
    exact norm_eq_zero.1 this
  refine prc_isInvertible_of_injective _ (fun u u' huu => ?_)
  have := key (u - u') (by rw [map_sub]; exact sub_eq_zero.2 huu)
  exact sub_eq_zero.1 this

/-- **The compact part.** For every `ρ` there is a constant `C` such that every `y` with `r_Y y ≤ ρ` has a `PreGood` chart. -/
theorem cpt_pre (AH : AtiyahHitchinData) (ρ : ℝ) :
    ∃ C : ℝ, ∀ y : AH.Y, AH.r y ≤ ρ → ∃ G : E4 → AH.Y, PreGood AH C G y := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  obtain ⟨δmin, hδmin, C1, hC10, hdata⟩ := acpt_ydata AH ρ (η := 1) one_pos
  obtain ⟨ι, hfin, yc, A, δ, hδ, hgood, hcov⟩ := hdata
  letI := hfin
  set U : ι → Set E4 := fun i => {z | extChartAt 𝓘₄ (yc i) (yc i) + A i z ∈ (extChartAt 𝓘₄ (yc i)).target} with hU
  have hUo : ∀ i, IsOpen (U i) := fun i =>
    (isOpen_extChartAt_target (I := 𝓘₄) (yc i)).preimage (continuous_const.add (A i).continuous)
  have hsm : ∀ i, ContMDiffOn 𝓘₄ 𝓘₄ ∞ (cptF AH (yc i) (A i)) (U i) := fun i => cptF_contMDiffOn AH (yc i) (A i)
  have hsub : ∀ i, closedBall (0 : E4) (3 * δ i) ⊆ U i := fun i z hz => (hgood i z hz).1
  have hδpos : ∀ i, 0 < δ i := fun i => lt_of_lt_of_le hδmin (hδ i)
  choose Cg hCg0 hCg using fun i => gread_bound AH (cptF AH (yc i) (A i)) (hUo i) (hsm i) (hsub i)
  choose Ch hCh0 hCh using fun i => cy_hr_bound AH (cptF AH (yc i) (A i)) (hUo i) (hsm i) (hsub i)
  have hθ : ∀ i, ∃ θ : ℝ, 0 < θ ∧ ∀ z ∈ closedBall (0 : E4) (3 * δ i), ∀ z' ∈ closedBall (0 : E4) (3 * δ i),
      dist z z' < θ → |AH.r (cptF AH (yc i) (A i) z) - AH.r (cptF AH (yc i) (A i) z')| < 1 := by
    intro i
    have hc : ContinuousOn (fun z => AH.r (cptF AH (yc i) (A i) z)) (closedBall (0 : E4) (3 * δ i)) :=
      AH.r_continuous.comp_continuousOn ((hsm i).continuousOn.mono (hsub i))
    have hu := (isCompact_closedBall (0 : E4) (3 * δ i)).uniformContinuousOn_of_continuous hc
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨θ, hθ, h⟩ := hu 1 one_pos
    exact ⟨θ, hθ, fun z hz z' hz' hd => by simpa [Real.dist_eq] using h z hz z' hz' hd⟩
  choose θ hθ0 hθ using hθ
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_fintype θ hθ0
  set ε : ℝ := min (min 1 δmin) (m / 2) with hε
  have hε0 : 0 < ε := lt_min (lt_min one_pos hδmin) (by linarith)
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δmin := (min_le_left _ _).trans (min_le_right _ _)
  have hεm : ε ≤ m / 2 := min_le_right _ _
  set D : ℝ := ∑ i, δ i with hD
  have hDi : ∀ i, δ i ≤ D := fun i =>
    Finset.single_le_sum (f := δ) (fun j _ => (hδpos j).le) (Finset.mem_univ i)
  set CH : ℝ := ∑ i, Ch i with hCH
  have hCH0 : 0 ≤ CH := Finset.sum_nonneg fun i _ => hCh0 i
  have hCHi : ∀ i, Ch i ≤ CH := fun i =>
    Finset.single_le_sum (f := Ch) (fun j _ => hCh0 j) (Finset.mem_univ i)
  set CG : ℝ := ∑ i, Cg i with hCG
  have hCG0 : 0 ≤ CG := Finset.sum_nonneg fun i _ => hCg0 i
  have hCGi : ∀ i, Cg i ≤ CG := fun i =>
    Finset.single_le_sum (f := Cg) (fun j _ => hCg0 j) (Finset.mem_univ i)
  set K : ℝ := (Nat.factorial 3 : ℝ) * (max (D + ε) 1) ^ 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun i _ => (hδpos i).le
  set C : ℝ := 1 + 2 / ε ^ 2 + 2 + ε ^ 2 * K * (CG + C1) + K * CH with hC
  have hε2 : 0 < ε ^ 2 := by positivity
  have h2e : 0 ≤ 2 / ε ^ 2 := by positivity
  have h4 : 0 ≤ ε ^ 2 * K * (CG + C1) := by positivity
  have h5 : 0 ≤ K * CH := by positivity
  have hCpos : 0 < C := by rw [hC]; linarith
  have hCa : 2 / ε ^ 2 ≤ C := by rw [hC]; linarith
  have hCb : 2 ≤ C := by rw [hC]; linarith
  have hCg' : ε ^ 2 * K * CG ≤ C := by
    have : ε ^ 2 * K * CG ≤ ε ^ 2 * K * (CG + C1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hC]; linarith
  have hCw : ε ^ 2 * K * C1 ≤ C := by
    have : ε ^ 2 * K * C1 ≤ ε ^ 2 * K * (CG + C1) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [hC]; linarith
  have hChC : K * CH ≤ C := by rw [hC]; linarith
  refine ⟨C, fun y hy => ?_⟩
  obtain ⟨i, z0, hz0, hcy⟩ := hcov y hy
  have hmem : ∀ v ∈ ball (0 : E4) 2, z0 + ε • v ∈ closedBall (0 : E4) (3 * δ i) := by
    intro v hv
    rw [mem_closedBall_zero_iff]
    have h1 := norm_add_le z0 (ε • v)
    rw [norm_smul, Real.norm_of_nonneg hε0.le] at h1
    have hv' : ‖v‖ < 2 := by simpa using hv
    have h2 : ε * ‖v‖ ≤ ε * 2 := mul_le_mul_of_nonneg_left hv'.le hε0.le
    have := hδ i
    linarith
  have hdiff : ∀ v ∈ ball (0 : E4) 2, MDifferentiableAt 𝓘₄ 𝓘₄ (cptF AH (yc i) (A i)) (z0 + ε • v) :=
    fun v hv => ((hsm i).contMDiffAt ((hUo i).mem_nhds (hsub i (hmem v hv)))).mdifferentiableAt (by simp)
  have hb1 : ∀ w ∈ ball (0 : E4) 1, w ∈ ball (0 : E4) 2 := fun w hw =>
    ball_subset_ball (by norm_num) hw
  have hmet : ∀ w ∈ ball (0 : E4) 1, ∀ u : E4,
      ε ^ 2 / 2 * ‖u‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ (fun v => cptF AH (yc i) (A i) (z0 + ε • v)) w u‖ ^ 2 ∧
      ‖mfderiv 𝓘₄ 𝓘₄ (fun v => cptF AH (yc i) (A i) (z0 + ε • v)) w u‖ ^ 2 ≤ 2 * ε ^ 2 * ‖u‖ ^ 2 := by
    intro w hw u
    rw [mfderiv_aff AH _ z0 ε w (hdiff w (hb1 w hw)) u, norm_smul, Real.norm_of_nonneg hε0.le, mul_pow]
    obtain ⟨a, b⟩ := (hgood i _ (hmem w (hb1 w hw))).2.2.1 u
    constructor <;> nlinarith [sq_nonneg ‖u‖]
  refine ⟨fun v => cptF AH (yc i) (A i) (z0 + ε • v), hCpos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hsm i).comp (contDiff_const.add (contDiff_id.const_smul ε)).contMDiff.contMDiffOn
      (fun v hv => hsub i (hmem v hv))
  · simpa using hcy
  · exact isInv_of_lower AH _ (c := ε ^ 2 / 2) (by positivity) (fun u => (hmet 0 (mem_ball_self one_pos) u).1)
  · intro w hw u
    obtain ⟨a, b⟩ := hmet w hw u
    refine ⟨le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) a, b.trans ?_⟩
    · rw [inv_le_comm₀ hCpos (by positivity), inv_div]; exact hCa
    · exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  · intro v hv
    have := hθ i (z0 + ε • v) (hmem v hv) z0 (by
      rw [mem_closedBall_zero_iff]; have := hδpos i; have h5 : ‖z0‖ < δ i := hz0; linarith) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε0.le]
      have hv' : ‖v‖ < 2 := by simpa using hv
      have := hm i
      have h6 : ε * ‖v‖ < ε * 2 := mul_lt_mul_of_pos_left hv' hε0
      linarith)
    rw [← hcy]
    exact this.le
  · intro j hj w hw
    have hR := (gread_contDiffOn AH _ (hUo i) (hsm i)).of_le h3
    have hJ := jb_comp_aff (greadG AH (cptF AH (yc i) (A i))) (hUo i) hR z0 ε
      (fun w hw => hsub i (hmem w (hb1 w hw))) (hCg0 i)
      (fun w hw j hj => hCg i _ (hmem w (hb1 w hw)) j hj)
    have hJ2 := (hJ.smul_const isOpen_ball (ε ^ 2)).congr isOpen_ball
      (g := greadG AH (fun v => cptF AH (yc i) (A i) (z0 + ε • v)))
      (fun w hw => (gread_aff AH _ z0 ε w (hdiff w (hb1 w hw))).symm)
    refine (hJ2.2 j hj w hw).trans ?_
    have hn : ‖ε • ContinuousLinearMap.id ℝ E4‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_of_le_one_right hε0.le ContinuousLinearMap.norm_id_le
    have hz : ‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖ ≤ D + ε := by
      have : ‖z0‖ < δ i := hz0
      linarith [hDi i]
    have hmx : (max (‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3 ≤ (max (D + ε) 1) ^ 3 := by
      gcongr
    rw [abs_of_nonneg hε2.le]
    calc ε ^ 2 * ((Nat.factorial 3 : ℝ) * Cg i * (max (‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3)
        ≤ ε ^ 2 * ((Nat.factorial 3 : ℝ) * CG * (max (D + ε) 1) ^ 3) := by
          gcongr; exact hCGi i
      _ = ε ^ 2 * K * CG := by rw [hK]; ring
      _ ≤ C := hCg'
  · intro l j hj w hw
    have hR := (acpt_wread_contDiffOn AH _ (hUo i) (hsm i) l).of_le h3
    have hJ := jb_comp_aff (cptWReadG AH (cptF AH (yc i) (A i)) l) (hUo i) hR z0 ε
      (fun w hw => hsub i (hmem w (hb1 w hw))) hC10
      (fun w hw j hj => (hgood i _ (hmem w (hb1 w hw))).2.2.2 l j hj)
    have hJ2 := (hJ.smul_const isOpen_ball (ε ^ 2)).congr isOpen_ball
      (g := cptWReadG AH (fun v => cptF AH (yc i) (A i) (z0 + ε • v)) l)
      (fun w hw => (wread_aff AH _ z0 ε w l (hdiff w (hb1 w hw))).symm)
    refine (hJ2.2 j hj w hw).trans ?_
    have hn : ‖ε • ContinuousLinearMap.id ℝ E4‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_of_le_one_right hε0.le ContinuousLinearMap.norm_id_le
    have hz : ‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖ ≤ D + ε := by
      have : ‖z0‖ < δ i := hz0
      linarith [hDi i]
    have hmx : (max (‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3 ≤ (max (D + ε) 1) ^ 3 := by
      gcongr
    rw [abs_of_nonneg hε2.le]
    calc ε ^ 2 * ((Nat.factorial 3 : ℝ) * C1 * (max (‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3)
        ≤ ε ^ 2 * ((Nat.factorial 3 : ℝ) * C1 * (max (D + ε) 1) ^ 3) := by gcongr
      _ = ε ^ 2 * K * C1 := by rw [hK]; ring
      _ ≤ C := hCw
  · intro j hj1 hj3 w hw
    have hR := (cy_hr_contDiffOn AH _ (hsm i)).of_le h3
    have hJ := jb_comp_aff (fun z => hHat AH (AH.r (cptF AH (yc i) (A i) z))) (hUo i) hR z0 ε
      (fun w hw => hsub i (hmem w (hb1 w hw))) (hCh0 i)
      (fun w hw j hj => hCh i _ (hmem w (hb1 w hw)) j hj)
    refine (hJ.2 j hj3 w hw).trans ?_
    have hn : ‖ε • ContinuousLinearMap.id ℝ E4‖ ≤ ε := by
      rw [norm_smul, Real.norm_of_nonneg hε0.le]
      exact mul_le_of_le_one_right hε0.le ContinuousLinearMap.norm_id_le
    have hz : ‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖ ≤ D + ε := by
      have : ‖z0‖ < δ i := hz0
      linarith [hDi i]
    have hmx : (max (‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3 ≤ (max (D + ε) 1) ^ 3 := by
      gcongr
    calc (Nat.factorial 3 : ℝ) * Ch i * (max (‖z0‖ + ‖ε • ContinuousLinearMap.id ℝ E4‖) 1) ^ 3
        ≤ (Nat.factorial 3 : ℝ) * CH * (max (D + ε) 1) ^ 3 := by
          gcongr; exact hCHi i
      _ = K * CH := by rw [hK]; ring
      _ ≤ C := hChC

end CoreChartY
end Approx
end EinsteinSmallDiameter
