import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5a
import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux3

/-!
# `arrN_theta`, part b: rescaling the array chart to a unit ball

The array chart `traPhi v y = bulkChartUp(c_v, s, afVec F y)` on `B(0, 13/10 rad)` is the chart
`bulkChartUp(c_v, ρ, ·)` with `ρ = 13/10 · s · rad` on the unit ball, precomposed with `y ↦ c'·afVec F y`,
`c' = (13/10 rad)⁻¹` (`bulkChartUp` only sees `s • y`). Hence (`n5_traErr_eq`)
`traErr(y) = A^*(E(c'·A y))`, `E(z) = ρ⁻¹ Φ_ρ^*θ̃(z) − dx⁰`, `A = afVec F` (an isometry fixing `dx⁰`), and
(`n5_traErr_jets`) `‖Dʲ traErr(y)‖ ≤ c'ʲ ‖DʲE(c'·A y)‖`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `bulkChartUp` only depends on `s • y`. -/
theorem n5_chartUp_smul (I : ConstructionInput) (c : BulkCover I.D) (s a : ℝ) (y : E7) :
    bulkChartUp I c s (a • y) = bulkChartUp I c (s * a) y := by
  unfold bulkChartUp
  have h16 : v16 (a • y) = a • v16 y := by ext i; simp [v16]
  rw [h16, smul_smul, map_smul, smul_eq_mul, ← mul_assoc]

/-- Chain rule for a linear precomposition. -/
theorem n5_reading_lin {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ} (Φ : E7 → M)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (L : E7 →L[ℝ] E7) (q : E7) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (L q)) :
    chartReading (fun x => Φ (L x)) u q = pullAlt L (chartReading Φ u (L q)) := by
  have hgm : MDifferentiableAt 𝓘₇ 𝓘₇ (fun x : E7 => L x) q :=
    mdifferentiableAt_iff_differentiableAt.2 L.differentiableAt
  have hc := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) q hΦ hgm
  have hd : mfderiv 𝓘₇ 𝓘₇ (fun x : E7 => L x) q = L := by
    rw [mfderiv_eq_fderiv]; exact L.fderiv
  have e : mfderiv 𝓘₇ 𝓘₇ (fun x => Φ (L x)) q = (mfderiv 𝓘₇ 𝓘₇ Φ (L q)).comp L := by
    have : (fun x => Φ (L x)) = Φ ∘ (fun x : E7 => L x) := rfl
    rw [this, hc, hd]; rfl
  unfold chartReading
  rw [e]
  ext w
  simp only [pullAlt, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl

/-- `A^* dx⁰ = dx⁰` for `A = afVec F`. -/
theorem n5_pull_dx0 (F : Fam) : pullAlt (arrAfL F) (abxJ (E7.coord 0)) = abxJ (E7.coord 0) := by
  ext v
  have hv : v = ![v 0] := by funext j; fin_cases j; rfl
  rw [hv]
  simp only [pullAlt_apply, abxJ_apply]
  show E7.coord 0 (arrAfL F (v 0)) = E7.coord 0 (v 0)
  rw [arrS_afL_apply, tra_afVec_coord0]

/-- The rescaled reading error `E(z) = ρ⁻¹ Φ_ρ^*θ̃(z) − dx⁰` of the chart `bulkChartUp I c ρ`. -/
noncomputable def n5E (I : ConstructionInput) (c : BulkCover I.D) (ρ : ℝ) : E7 → Alt 1 :=
  fun z => ρ⁻¹ • chartReading (bulkChartUp I c ρ) (thetaCover I.D).val z - abxJ (E7.coord 0)

/-- **The array-chart reading error through the rescaled chart.** For `‖y‖ < 13/10·r` (`r > 0`, `s > 0`),
`ρ = 13/10·s·r`, `c' = (13/10·r)⁻¹`, if `bulkChartUp c ρ` is smooth on the unit ball then near `y`
`traErr(y') = A^*(E(c'·A y'))`. -/
theorem n5_traErr_eq (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) (v : E7)
    (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I (arrCentre I p₀ fr s v) (13 / 10 * s * r)) (ball 0 1))
    {y : E7} (hy : y ∈ ball (0 : E7) (13 / 10 * r)) :
    traErr I (traPhi I p₀ fr s v) s =ᶠ[𝓝 y] fun y' => arrF_pullL (arrAfL fr.F)
      (n5E I (arrCentre I p₀ fr s v) (13 / 10 * s * r) ((13 / 10 * r)⁻¹ • arrF_afEq fr.F y')) := by
  set c := arrCentre I p₀ fr s v with hc
  set ρ := 13 / 10 * s * r with hρ
  set c' := (13 / 10 * r)⁻¹ with hc'
  have hc'0 : 0 < c' := by positivity
  set Lc : E7 →L[ℝ] E7 := c' • arrAfL fr.F with hLc
  have hLc_apply : ∀ y', Lc y' = c' • arrF_afEq fr.F y' := fun y' => rfl
  have hρc : ρ * c' = s := by rw [hρ, hc']; field_simp
  have hphi : traPhi I p₀ fr s v = fun y' => bulkChartUp I c ρ (Lc y') := by
    funext y'
    unfold traPhi
    rw [hLc_apply, n5_chartUp_smul, hρc, arrF_afEq_apply]
  filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
  have hLy : Lc y' ∈ ball (0 : E7) 1 := by
    rw [mem_ball_zero_iff, hLc_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc'0,
      LinearIsometryEquiv.norm_map]
    have := mem_ball_zero_iff.1 hy'
    rw [hc']
    rw [inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hmd : MDifferentiableAt 𝓘₇ 𝓘₇ (bulkChartUp I c ρ) (Lc y') :=
    ((hΦ _ hLy).contMDiffAt (isOpen_ball.mem_nhds hLy)).mdifferentiableAt (by simp)
  have hread := n5_reading_lin (bulkChartUp I c ρ) (thetaCover I.D).val Lc y' hmd
  have hLc' : Lc = (arrAfL fr.F).comp (c' • ContinuousLinearMap.id ℝ E7) := by
    ext w i; simp [hLc]
  unfold traErr
  rw [hphi, hread, hLc', ArrNear.pullAlt_comp_smul, ← hLc', pow_one, arrF_pullL_apply]
  unfold n5E
  rw [← hLc_apply, ArrNear.pullAlt_sub_right, ArrNear.pullAlt_smul_right, n5_pull_dx0, smul_smul]
  congr 2
  rw [hρ, hc']
  field_simp

/-- Jets under `y ↦ L(h(A y))`, `A` a linear isometry, `‖L‖ ≤ 1` (degree-`1` copy of `arrF_jets_transfer`). -/
theorem n5_jets_transfer (Aeq : E7 ≃ₗᵢ[ℝ] E7) (L : Alt 1 →L[ℝ] Alt 1) (hL : ‖L‖ ≤ 1) (h : E7 → Alt 1) (p : E7)
    {j : ℕ} (hh : ContDiffAt ℝ j h (Aeq p)) :
    ‖iteratedFDeriv ℝ j (fun q => L (h (Aeq q))) p‖ ≤ ‖iteratedFDeriv ℝ j h (Aeq p)‖ := by
  have hG : ContDiffAt ℝ j (fun q => h (Aeq q)) p :=
    hh.comp p Aeq.toContinuousLinearEquiv.contDiff.contDiffAt
  have h1 := L.norm_iteratedFDeriv_comp_left (f := fun q => h (Aeq q)) (x := p) (n := j) hG
    (by exact_mod_cast le_rfl)
  have e2 : ‖iteratedFDeriv ℝ j (h ∘ Aeq) p‖ = ‖iteratedFDeriv ℝ j h (Aeq p)‖ :=
    Aeq.norm_iteratedFDeriv_comp_right h p j
  have e3 : (L ∘ fun q => h (Aeq q)) = fun q => L (h (Aeq q)) := rfl
  rw [e3] at h1
  calc _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j (fun q => h (Aeq q)) p‖ := h1
    _ ≤ 1 * ‖iteratedFDeriv ℝ j (fun q => h (Aeq q)) p‖ := by gcongr
    _ = _ := by rw [one_mul]; exact e2

/-- **Jets of the array-chart reading error** through the rescaling: `‖Dʲ traErr(y)‖ ≤ c'ʲ ‖DʲE(c'·A y)‖`, and
`traErr` is `Cⁿ` on `B(0, 13/10 r)` when `E` is `Cⁿ` on the unit ball. -/
theorem n5_traErr_jets (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) {s r : ℝ} (hs : 0 < s)
    (hr : 0 < r) (v : E7)
    (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I (arrCentre I p₀ fr s v) (13 / 10 * s * r)) (ball 0 1)) (n : ℕ)
    (hE : ContDiffOn ℝ n (n5E I (arrCentre I p₀ fr s v) (13 / 10 * s * r)) (ball 0 1)) :
    ContDiffOn ℝ n (traErr I (traPhi I p₀ fr s v) s) (ball 0 (13 / 10 * r)) ∧
    ∀ y ∈ ball (0 : E7) (13 / 10 * r), ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (traErr I (traPhi I p₀ fr s v) s) y‖ ≤
        ‖iteratedFDeriv ℝ j (n5E I (arrCentre I p₀ fr s v) (13 / 10 * s * r))
          ((13 / 10 * r)⁻¹ • arrF_afEq fr.F y)‖ * ((13 / 10 * r)⁻¹) ^ j := by
  set E := n5E I (arrCentre I p₀ fr s v) (13 / 10 * s * r) with hEdef
  set c' := (13 / 10 * r)⁻¹ with hc'
  have hc'0 : 0 < c' := by positivity
  have hmap : ∀ y ∈ ball (0 : E7) (13 / 10 * r), c' • arrF_afEq fr.F y ∈ ball (0 : E7) 1 := by
    intro y hy
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc'0, LinearIsometryEquiv.norm_map]
    have := mem_ball_zero_iff.1 hy
    rw [hc', inv_mul_lt_iff₀ (by positivity)]
    linarith
  have hEat : ∀ y ∈ ball (0 : E7) (13 / 10 * r), ContDiffAt ℝ n E (c' • arrF_afEq fr.F y) := fun y hy =>
    hE.contDiffAt (isOpen_ball.mem_nhds (hmap y hy))
  have hhat : ∀ y ∈ ball (0 : E7) (13 / 10 * r), ContDiffAt ℝ n (fun z => E (c' • z)) (arrF_afEq fr.F y) :=
    fun y hy => (hEat y hy).comp _ (contDiff_const_smul c').contDiffAt
  set L : Alt 1 →L[ℝ] Alt 1 := arrF_pullL (arrAfL fr.F) with hL
  have hL1 : ‖L‖ ≤ 1 := arrF_pullL_norm_le _ (arrF_afL_norm_le fr.F)
  have hfull : ∀ y ∈ ball (0 : E7) (13 / 10 * r),
      ContDiffAt ℝ n (fun y' => L ((fun z => E (c' • z)) (arrF_afEq fr.F y'))) y := fun y hy =>
    L.contDiff.contDiffAt.comp y ((hhat y hy).comp y (arrF_afEq fr.F).toContinuousLinearEquiv.contDiff.contDiffAt)
  refine ⟨fun y hy => ?_, fun y hy j hj => ?_⟩
  · exact ((hfull y hy).congr_of_eventuallyEq (n5_traErr_eq I p₀ fr hs hr v hΦ hy)).contDiffWithinAt
  · rw [((n5_traErr_eq I p₀ fr hs hr v hΦ hy).iteratedFDeriv ℝ j).self_of_nhds]
    have h1 := n5_jets_transfer (arrF_afEq fr.F) L hL1 (fun z => E (c' • z)) y
      (j := j) ((hhat y hy).of_le (by exact_mod_cast hj))
    have h2 := ArrNear.iter_affine E 0 hc'0.ne' j (arrF_afEq fr.F y)
    simp only [zero_add] at h2
    rw [abs_of_pos hc'0] at h2
    exact h1.trans h2

end ArrNearN5
end Approx
end EinsteinSmallDiameter
