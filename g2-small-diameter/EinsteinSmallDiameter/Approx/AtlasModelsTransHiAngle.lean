import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg

/-!
# Transitions of the bulkHigh model charts, part 2: `C²` bound of the angle difference

The circle component of a transition is `f = (g_s/s)·α` with `α` the smooth angle of `bsa_angle_deck`:
`g_s dα = w(h)·θ̃(dB') − θ̃(dA)`. Dividing by `s` and writing the readings as `s⁻¹ Φ^*θ̃ = dx⁰ + e` (the error `e`
is small with its derivatives, `hiB_theta_close`), and using that the transition `ℓ` has constant
derivative `T` with `(Tξ)⁰ = w(h) ξ⁰`, the `dx⁰` terms cancel and
`df(x) = w(h)·e_v(x − v) − e_w(ℓ x − w) ∘ T`.
`trh_angle_jets` turns this identity into `‖D^j f‖ ≤ (1 + ‖T‖)² δ` for `j = 1, 2` when `‖D^i e‖ ≤ δ`, `i ≤ 1`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- `Alt 1 → (ℝ⁷)*`, `a ↦ (ξ ↦ a ![ξ])` (inverse of `abxJ`, an isometry). -/
noncomputable def trhJ : Alt 1 →L[ℝ] (E7 →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap

theorem trh_J_norm : ‖trhJ‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _

theorem trh_J_apply (a : Alt 1) (ξ : E7) : trhJ a ξ = a ![ξ] := by
  have : (![ξ] : Fin 1 → E7) = fun _ => ξ := by ext i; fin_cases i; rfl
  rw [this]
  rfl

/-- `φ ↦ φ ∘ T` on covectors, norm `≤ ‖T‖`. -/
noncomputable def trhPre (T : E7 →L[ℝ] E7) : (E7 →L[ℝ] ℝ) →L[ℝ] (E7 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E7 E7 ℝ).flip T

theorem trh_pre_apply (T : E7 →L[ℝ] E7) (φ : E7 →L[ℝ] ℝ) : trhPre T φ = φ.comp T := rfl

theorem trh_pre_norm (T : E7 →L[ℝ] E7) : ‖trhPre T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ => ?_
  rw [trh_pre_apply, mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
/-- **`C²` bound of the angle difference from the smallness of the `θ̃`-readings** (errors as covectors; use
`trhJ ∘ e` for `Alt 1`-valued errors, `trh_J_jets`). If `f` has derivative `c·e_v(x) − e_w(ℓ x) ∘ T` on the open set
`U` (`|c| ≤ 1`, `ℓ` with constant derivative `T`, mapping `U` into the open set `V`), and the errors `e_v` on `U`,
`e_w` on `V` are `C¹` with `‖e‖, ‖De‖ ≤ δ`, then `‖D f‖, ‖D² f‖ ≤ (1 + ‖T‖)² δ` on `U`. -/
theorem trh_angle_jets {U V : Set E7} (hU : IsOpen U) (hV : IsOpen V) {f : E7 → ℝ}
    {ev ew : E7 → (E7 →L[ℝ] ℝ)}
    {ℓ : E7 → E7} {T : E7 →L[ℝ] E7} (hℓ : ∀ x, HasFDerivAt ℓ T x) (hℓU : ∀ x ∈ U, ℓ x ∈ V)
    {c δ : ℝ} (hc : |c| ≤ 1) (hδ : 0 ≤ δ)
    (hev : ContDiffOn ℝ 1 ev U) (hew : ContDiffOn ℝ 1 ew V)
    (hevb : ∀ x ∈ U, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j ev x‖ ≤ δ)
    (hewb : ∀ y ∈ V, ∀ j ≤ 1, ‖iteratedFDeriv ℝ j ew y‖ ≤ δ)
    (hf : ∀ x ∈ U, HasFDerivAt f (c • ev x - (ew (ℓ x)).comp T) x) :
    ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j f x‖ ≤ (1 + ‖T‖) ^ 2 * δ := by
  have hT := norm_nonneg T
  have e0 : ∀ x ∈ U, ‖ev x‖ ≤ δ := fun x hx => by simpa using hevb x hx 0 (by norm_num)
  have w0 : ∀ y ∈ V, ‖ew y‖ ≤ δ := fun y hy => by simpa using hewb y hy 0 (by norm_num)
  have e1 : ∀ x ∈ U, ‖fderiv ℝ ev x‖ ≤ δ := fun x hx => by
    simpa [norm_iteratedFDeriv_one] using hevb x hx 1 le_rfl
  have w1 : ∀ y ∈ V, ‖fderiv ℝ ew y‖ ≤ δ := fun y hy => by
    simpa [norm_iteratedFDeriv_one] using hewb y hy 1 le_rfl
  have hevd : ∀ x ∈ U, DifferentiableAt ℝ ev x := fun x hx =>
    (hev.differentiableOn one_ne_zero x hx).differentiableAt (hU.mem_nhds hx)
  have hewd : ∀ y ∈ V, DifferentiableAt ℝ ew y := fun y hy =>
    (hew.differentiableOn one_ne_zero y hy).differentiableAt (hV.mem_nhds hy)
  have hc0 := abs_nonneg c
  intro x hx j hj1 hj2
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [norm_iteratedFDeriv_one, (hf x hx).fderiv]
    have a1 : ‖c • ev x‖ ≤ |c| * δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (e0 x hx) hc0
    have a2 : ‖(ew (ℓ x)).comp T‖ ≤ δ * ‖T‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (w0 _ (hℓU x hx)) hT)
    calc _ ≤ ‖c • ev x‖ + ‖(ew (ℓ x)).comp T‖ := norm_sub_le _ _
      _ ≤ |c| * δ + δ * ‖T‖ := add_le_add a1 a2
      _ ≤ (1 + ‖T‖) ^ 2 * δ := by
          nlinarith [mul_le_mul_of_nonneg_right hc hδ, mul_nonneg hT hδ, mul_nonneg (mul_nonneg hT hT) hδ]
  · set G : E7 → (E7 →L[ℝ] ℝ) := fun y => c • ev y - trhPre T (ew (ℓ y)) with hG
    have hfG : fderiv ℝ f =ᶠ[𝓝 x] G := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [(hf y hy).fderiv]
      rfl
    set A1 : E7 →L[ℝ] (E7 →L[ℝ] ℝ) := c • fderiv ℝ ev x with hA1
    set A2 : E7 →L[ℝ] (E7 →L[ℝ] ℝ) := (trhPre T).comp ((fderiv ℝ ew (ℓ x)).comp T) with hA2
    have hGd : HasFDerivAt G (A1 - A2) x := by
      have h1 : HasFDerivAt (fun y => c • ev y) A1 x := (hevd x hx).hasFDerivAt.const_smul c
      have h2 : HasFDerivAt (fun y => trhPre T (ew (ℓ y))) A2 x :=
        (trhPre T).hasFDerivAt.comp x ((hewd (ℓ x) (hℓU x hx)).hasFDerivAt.comp x (hℓ x))
      exact h1.sub h2
    have hfd : fderiv ℝ (fderiv ℝ f) x = A1 - A2 := by
      rw [hfG.fderiv_eq]
      exact hGd.fderiv
    have hnorm : ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
      rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    rw [hnorm, hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    rw [ContinuousLinearMap.sub_apply]
    have b1 : ‖A1 u‖ ≤ |c| * δ * ‖u‖ := by
      rw [hA1, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (e1 x hx) (norm_nonneg _))) hc0
    have b2 : ‖A2 u‖ ≤ ‖T‖ * (δ * ‖T‖) * ‖u‖ := by
      rw [hA2, ContinuousLinearMap.comp_apply, trh_pre_apply]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have h1 : ‖(fderiv ℝ ew (ℓ x)).comp T u‖ ≤ δ * (‖T‖ * ‖u‖) := by
        rw [ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (w1 _ (hℓU x hx))
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _) hδ)
      calc _ ≤ δ * (‖T‖ * ‖u‖) * ‖T‖ := mul_le_mul_of_nonneg_right h1 hT
        _ = ‖T‖ * (δ * ‖T‖) * ‖u‖ := by ring
    have hu := norm_nonneg u
    calc ‖A1 u - A2 u‖ ≤ ‖A1 u‖ + ‖A2 u‖ := norm_sub_le _ _
      _ ≤ |c| * δ * ‖u‖ + ‖T‖ * (δ * ‖T‖) * ‖u‖ := add_le_add b1 b2
      _ ≤ (1 + ‖T‖) ^ 2 * δ * ‖u‖ := by
          have : |c| * δ + ‖T‖ * (δ * ‖T‖) ≤ (1 + ‖T‖) ^ 2 * δ := by
            nlinarith [mul_le_mul_of_nonneg_right hc hδ, mul_nonneg hT hδ, mul_nonneg (mul_nonneg hT hT) hδ]
          nlinarith [mul_le_mul_of_nonneg_right this hu]

/-- Jets of `trhJ ∘ e` are those of `e` (linear isometry): `‖D^j (trhJ ∘ e)‖ = ‖D^j e‖` where `e` is `C^j`. -/
theorem trh_J_jets {U : Set E7} (hU : IsOpen U) {e : E7 → Alt 1} {n : ℕ} (he : ContDiffOn ℝ n e U) {x : E7}
    (hx : x ∈ U) {j : ℕ} (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (fun y => trhJ (e y)) x‖ = ‖iteratedFDeriv ℝ j e x‖ := by
  have hcd : ContDiffAt ℝ n e x := he.contDiffAt (hU.mem_nhds hx)
  exact (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.norm_iteratedFDeriv_comp_left hcd (by exact_mod_cast hj)

end Approx
end EinsteinSmallDiameter
