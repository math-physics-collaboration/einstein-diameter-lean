import EinsteinSmallDiameter.Existence.ChartSystemSymbol
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux1

/-!
# Aux 1 for `ChartSystemFactor.lean`: the inverse metric `G_w` (quadratic form, bounds, orthogonal invariance)

Pure linear algebra on `E7`: `∑ᵢⱼ (∑ₗ bᵢₗ bⱼₗ) ξᵢ ξⱼ = ∑ₗ (∑ᵢ ξᵢ bᵢₗ)²`; the quadratic form of
`B Bᵀ` is comparable to `|ξ|²` when `B`, `B⁻¹` are bounded; `∑ₗ p(D eₗ) q(D eₗ)` is invariant under isometries `D`.
-/

open scoped RealInnerProductSpace ContDiff
namespace EinsteinSmallDiameter
namespace Existence
open E7

theorem fac_quad (b : Fin 7 → Fin 7 → ℝ) (ξ : Fin 7 → ℝ) :
    ∑ i, ∑ j, (∑ l, b i l * b j l) * ξ i * ξ j = ∑ l, (∑ i, ξ i * b i l) ^ 2 := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  ring

theorem fac_bounds (B : E7 ≃L[ℝ] E7) (C : ℝ) (hC : 0 < C)
    (hup : ∀ u : E7, ‖B u‖ ^ 2 ≤ C * ‖u‖ ^ 2) (hlo : ∀ x : E7, ‖B.symm x‖ ^ 2 ≤ C * ‖x‖ ^ 2)
    (ξ : Fin 7 → ℝ) :
    C⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ l, (∑ i, ξ i * coord i (B (e l))) ^ 2 ∧
      ∑ l, (∑ i, ξ i * coord i (B (e l))) ^ 2 ≤ C * ∑ i, ξ i ^ 2 := by
  set xi : E7 := ofFun ξ with hxi
  set y : E7 := ofFun (fun l => ∑ i, ξ i * coord i (B (e l))) with hy
  have hxin : ‖xi‖ ^ 2 = ∑ i, ξ i ^ 2 := by
    rw [norm_sq_eq]; simp [hxi, sq]
  have hyn : ‖y‖ ^ 2 = ∑ l, (∑ i, ξ i * coord i (B (e l))) ^ 2 := by
    rw [norm_sq_eq]; simp [hy, sq]
  have hBu : ∀ u : E7, ⟪xi, B u⟫ = ⟪u, y⟫ := by
    intro u
    rw [inner_eq, inner_eq]
    have : B u = ∑ l, coord l u • B (e l) := by
      conv_lhs => rw [eq_sum_e u]
      simp [map_sum, map_smul]
    rw [this]
    simp only [map_sum, coord_smul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hl : coord l y = ∑ i, ξ i * coord i (B (e l)) := by simp [hy]
    rw [hl, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [hxi]; ring
  rw [← hxin, ← hyn]
  have hcs1 : ‖y‖ ^ 2 ≤ ‖xi‖ * ‖B y‖ := by
    have := hBu y
    rw [real_inner_self_eq_norm_sq] at this
    rw [← this]; exact real_inner_le_norm _ _
  have hcs2 : ‖xi‖ ^ 2 ≤ ‖B.symm xi‖ * ‖y‖ := by
    have := hBu (B.symm xi)
    simp only [ContinuousLinearEquiv.apply_symm_apply, real_inner_self_eq_norm_sq] at this
    rw [this]; exact real_inner_le_norm _ _
  have h1 := hup y
  have h2 := hlo xi
  have s0 := norm_nonneg xi
  have a0 := norm_nonneg y
  have t0 := norm_nonneg (B y)
  have u0 := norm_nonneg (B.symm xi)
  constructor
  · rw [inv_mul_le_iff₀ hC]
    by_cases hs : ‖xi‖ = 0
    · rw [hs]; nlinarith
    have : ‖xi‖ ^ 2 * ‖xi‖ ^ 2 ≤ ‖B.symm xi‖ ^ 2 * ‖y‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hcs2 2
      rw [mul_pow] at this; nlinarith
    have hs2 : 0 < ‖xi‖ ^ 2 := by positivity
    have : ‖xi‖ ^ 2 * ‖xi‖ ^ 2 ≤ C * ‖xi‖ ^ 2 * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
    nlinarith
  · by_cases ha : ‖y‖ = 0
    · rw [ha]; nlinarith
    have : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖xi‖ ^ 2 * ‖B y‖ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hcs1 2
      rw [mul_pow] at this; nlinarith
    have ha2 : 0 < ‖y‖ ^ 2 := by positivity
    have : ‖y‖ ^ 2 * ‖y‖ ^ 2 ≤ ‖xi‖ ^ 2 * (C * ‖y‖ ^ 2) := by nlinarith [sq_nonneg ‖xi‖]
    nlinarith

theorem fac_orth_sum (D : E7 ≃L[ℝ] E7) (hD : ∀ v, ‖D v‖ = ‖v‖) (p q : E7 →L[ℝ] ℝ) :
    ∑ l, p (D (e l)) * q (D (e l)) = ∑ l, p (e l) * q (e l) := by
  let L : E7 ≃ₗᵢ[ℝ] E7 := { D.toLinearEquiv with norm_map' := hD }
  have hL : ∀ v, L v = D v := fun v => rfl
  set P : E7 := ofFun (fun i => p (e i))
  set Q : E7 := ofFun (fun i => q (e i))
  have hp : ∀ v, p v = ⟪P, v⟫ := by
    intro v
    conv_lhs => rw [eq_sum_e v]
    simp [inner_eq, P, map_sum, mul_comm]
  have hq : ∀ v, q v = ⟪Q, v⟫ := by
    intro v
    conv_lhs => rw [eq_sum_e v]
    simp [inner_eq, Q, map_sum, mul_comm]
  have e1 : ∀ l, p (D (e l)) = coord l (L.symm P) := by
    intro l
    rw [hp, ← hL, real_inner_comm, L.inner_map_eq_flip, inner_e_left]
  have e2 : ∀ l, q (D (e l)) = coord l (L.symm Q) := by
    intro l
    rw [hq, ← hL, real_inner_comm, L.inner_map_eq_flip, inner_e_left]
  simp only [e1, e2]
  rw [← inner_eq, L.symm.inner_map_map]
  rw [inner_eq]
  simp [P, Q]

end Existence
end EinsteinSmallDiameter
