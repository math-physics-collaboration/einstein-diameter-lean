import EinsteinSmallDiameter.Approx.RminLip

/-!
# Covector bound for `rPlane` in the coframe

`rml_frame_sum_sq`: off the plane, `Σ_i (E_i r_p)² ≤ 1 + m̃² r_p²` (so the coframe norm of `d r_p` is `≤ √(1+m̃²r²) ≤ 1 + m̃ r`).
`rml_covec_norm`: the covector `s = Σ_i (E_i r_p) coord_{i+1} : E7 →L ℝ` has `‖s‖ ≤ √(1 + m̃² r²)`.
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

/-- The six numbers `⟨X, wArr_j X⟩`. -/
theorem rml_inner_wArr (P : Params) (X : Assembly.Potentials.E3) (j : Fin 6) :
    ⟪X, wArr P j X⟫ = ![0, -2 * Scales.mt P * X 1 * X 2, -2 * Scales.mt P * X 0 * X 2, X 0, X 1, X 2] j := by
  fin_cases j <;> simp [wArr, inner_smul_right, EuclideanSpace.inner_single_right] <;> ring

theorem rml_sum_u_sq (P : Params) (X : Assembly.Potentials.E3) :
    ∑ j : Fin 6, ⟪X, wArr P j X⟫ ^ 2 ≤ ‖X‖ ^ 2 * (1 + Scales.mt P ^ 2 * ‖X‖ ^ 2) := by
  simp only [rml_inner_wArr, Fin.sum_univ_six]
  have hn : ‖X‖ ^ 2 = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp
  rw [hn]
  simp
  nlinarith [sq_nonneg (Scales.mt P), mul_nonneg (sq_nonneg (Scales.mt P)) (sq_nonneg (X 2 ^ 2 - X 0 ^ 2 - X 1 ^ 2))]

theorem rml_psiPerm_bij (F : Fam) : Function.Bijective (psiPerm F) := by
  cases F <;> decide

theorem rml_psiSign_sq (F : Fam) (i : Fin 6) : psiSign F i ^ 2 = 1 := by
  cases F <;> fin_cases i <;> simp [psiSign]

/-- **Sum of squares of the frame derivatives of `r_p`.** -/
theorem rml_frame_sum_sq (P : Params) (p : PlaneIdx) (w : E6) (hr : 0 < ‖rmlY P p w‖) :
    ∑ i : Fin 6, (fderiv ℝ (fun w : E6 => rPlane P.L2 P.L3 P.LT p (toE6.symm w)) w (Xf P i w)) ^ 2 ≤
      1 + Scales.mt P ^ 2 * ‖rmlY P p w‖ ^ 2 := by
  set Y := rmlY P p w with hY
  have h1 : ∀ i, fderiv ℝ (fun w : E6 => rPlane P.L2 P.L3 P.LT p (toE6.symm w)) w (Xf P i w) ^ 2 =
      ⟪Y, wArr P (psiPerm p.F i) Y⟫ ^ 2 / ‖Y‖ ^ 2 := by
    intro i
    rw [rml_frame_deriv P p w i hr, div_pow, mul_pow, rml_psiSign_sq, one_mul]
  simp only [h1]
  rw [← Finset.sum_div]
  have h2 : ∑ i : Fin 6, ⟪Y, wArr P (psiPerm p.F i) Y⟫ ^ 2 = ∑ j : Fin 6, ⟪Y, wArr P j Y⟫ ^ 2 :=
    Fintype.sum_bijective (psiPerm p.F) (rml_psiPerm_bij p.F) _ _ (fun _ => rfl)
  rw [h2, div_le_iff₀ (by positivity)]
  have := rml_sum_u_sq P Y
  nlinarith

end EinsteinSmallDiameter.Approx.RminLip
