import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK2a

/-!
# K2 (`trh_coinc_gen`): analytic bookkeeping

`k2_jets`: from the jets of `τ − ℓ` (`ℓ` affine with derivative `T`, `ℓ p = τ p = q`) to the mean-value bound for `τ`
and the jets of `τ − g`, `g x = A x + (q − A p)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem k2_jets (U : Set E7) (hUo : IsOpen U) (hUc : Convex ℝ U) (τ ℓ : E7 → E7) (T A : E7 →L[ℝ] E7)
    (hℓ : ∀ x, HasFDerivAt ℓ T x) (hτ : ContDiffOn ℝ 2 τ U) (p q : E7) (hp : p ∈ U)
    (hτp : τ p = q) (hℓp : ℓ p = q) (r C e : ℝ) (hr : ∀ x ∈ U, ‖x - p‖ ≤ r) (hr1 : r ≤ 1) (hr0 : 0 ≤ r)
    (hC : 0 ≤ C)
    (hb : ∀ x ∈ U, ∀ j, 1 ≤ j → j ≤ 2 → ‖iteratedFDeriv ℝ j (fun x => τ x - ℓ x) x‖ ≤ C)
    (he : ‖T - A‖ ≤ e) :
    (∀ x ∈ U, ‖τ x - q‖ ≤ (‖T‖ + C) * r) ∧
    ∀ i ≤ 2, ∀ x ∈ U, ‖iteratedFDeriv ℝ i (fun x => τ x - (A x + (q - A p))) x‖ ≤ C + e := by
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hℓd : Differentiable ℝ ℓ := fun x => (hℓ x).differentiableAt
  have hd : Differentiable ℝ (fun x => ℓ x - T x) := hℓd.sub T.differentiable
  have h0 : ∀ x, fderiv ℝ (fun x => ℓ x - T x) x = 0 := fun x => by
      have := ((hℓ x).sub T.hasFDerivAt).fderiv
      rw [sub_self] at this
      exact this
  have hℓaff : ∀ x, ℓ x = q + T (x - p) := by
    intro x
    have h2 : ℓ x - T x = ℓ p - T p := is_const_of_fderiv_eq_zero hd h0 x p
    have h3 : ℓ x = (ℓ p - T p) + T x := by rw [← h2]; abel
    rw [map_sub, h3, hℓp]
    abel
  have hℓc : ContDiff ℝ 2 ℓ := by
    have : ℓ = fun x => q + T (x - p) := funext hℓaff
    rw [this]
    exact contDiff_const.add (T.contDiff.comp (contDiff_id.sub contDiff_const))
  have hGd : ∀ x ∈ U, ContDiffAt ℝ 2 (fun x => τ x - ℓ x) x := fun x hx =>
    (hτ.contDiffAt (hUo.mem_nhds hx)).sub hℓc.contDiffAt
  -- first-order bound of the difference
  have hf1 : ∀ x ∈ U, ‖fderiv ℝ (fun x => τ x - ℓ x) x‖ ≤ C := fun x hx => by
    have h1 := hb x hx 1 le_rfl (by norm_num)
    have h2 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun x => τ x - ℓ x) (n := 0) (x := x)
    rw [norm_iteratedFDeriv_zero] at h2
    rw [h2]
    exact h1
  have hτd : ∀ x ∈ U, DifferentiableAt ℝ τ x := fun x hx =>
    ((hτ.contDiffAt (hUo.mem_nhds hx)).differentiableAt (by norm_num))
  have hfd : ∀ x ∈ U, fderiv ℝ τ x = fderiv ℝ (fun x => τ x - ℓ x) x + T := fun x hx => by
    have hd := (hGd x hx).differentiableAt (by norm_num)
    have : τ = (fun x => τ x - ℓ x) + ℓ := by funext y; simp
    conv_lhs => rw [this]
    rw [fderiv_add hd (hℓ x).differentiableAt, (hℓ x).fderiv]
  have hτb : ∀ x ∈ U, ‖fderiv ℝ τ x‖ ≤ ‖T‖ + C := fun x hx => by
    rw [hfd x hx]
    exact (norm_add_le _ _).trans (by linarith [hf1 x hx])
  have hmv : ∀ x ∈ U, ‖τ x - q‖ ≤ (‖T‖ + C) * r := fun x hx => by
    have := hUc.norm_image_sub_le_of_norm_fderiv_le hτd hτb hp hx
    rw [hτp] at this
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_left (hr x hx) (by linarith [norm_nonneg T])
  -- the difference f₁ = τ − ℓ vanishes at p
  have hmv1 : ∀ x ∈ U, ‖τ x - ℓ x‖ ≤ C * r := fun x hx => by
    have := hUc.norm_image_sub_le_of_norm_fderiv_le (f := fun x => τ x - ℓ x)
      (fun y hy => (hGd y hy).differentiableAt (by norm_num)) hf1 hp hx
    simp only [hτp, hℓp, sub_self, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (hr x hx) hC)
  refine ⟨hmv, fun i hi x hx => ?_⟩
  -- τ − g = (τ − ℓ) + L(· − p)
  set L : E7 →L[ℝ] E7 := T - A with hL
  have hfun : (fun x => τ x - (A x + (q - A p))) = (fun x => τ x - ℓ x) + fun x => L (x - p) := by
    funext y
    simp only [Pi.add_apply, hℓaff, hL, ContinuousLinearMap.sub_apply, map_sub]
    abel
  set G : E7 → E7 := fun x => L (x - p) with hG
  have hGc : ContDiff ℝ 2 G := L.contDiff.comp (contDiff_id.sub contDiff_const)
  have hGf : fderiv ℝ G = fun _ => L := by
    funext y
    have : HasFDerivAt G L y := by
      exact (L.hasFDerivAt (x := y - p)).comp y ((hasFDerivAt_id y).sub_const p) |>.congr_fderiv
        (by simp)
    exact this.fderiv
  have hadd : ∀ i : ℕ, i ≤ 2 → iteratedFDeriv ℝ i ((fun x => τ x - ℓ x) + G) x =
      iteratedFDeriv ℝ i (fun x => τ x - ℓ x) x + iteratedFDeriv ℝ i G x := fun i hi =>
    iteratedFDeriv_add_apply ((hGd x hx).of_le (by exact_mod_cast hi)) (hGc.contDiffAt.of_le (by exact_mod_cast hi))
  rw [hfun]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
  · rw [norm_iteratedFDeriv_zero, Pi.add_apply]
    have h1 := hmv1 x hx
    have h2 : ‖G x‖ ≤ e * r := by
      refine (L.le_opNorm _).trans ?_
      exact mul_le_mul he (hr x hx) (norm_nonneg _) he0
    refine (norm_add_le _ _).trans ?_
    nlinarith
  · rw [hadd 1 (by norm_num)]
    refine (norm_add_le _ _).trans ?_
    have h1 := hb x hx 1 le_rfl (by norm_num)
    have h2 : ‖iteratedFDeriv ℝ 1 G x‖ ≤ e := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := G) (n := 0) (x := x)
      rw [norm_iteratedFDeriv_zero, hGf] at this
      rw [← this]
      exact he
    linarith
  · rw [hadd 2 le_rfl]
    refine (norm_add_le _ _).trans ?_
    have h1 := hb x hx 2 (by norm_num) le_rfl
    have h2 : ‖iteratedFDeriv ℝ 2 G x‖ = 0 := by
      have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := G) (n := 1) (x := x)
      rw [hGf, iteratedFDeriv_const_of_ne (by norm_num)] at this
      rw [← this]
      simp
    linarith

end Approx
end EinsteinSmallDiameter
