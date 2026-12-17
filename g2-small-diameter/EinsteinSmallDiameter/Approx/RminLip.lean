import EinsteinSmallDiameter.Approx.CFBoundAux2
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux4
import EinsteinSmallDiameter.Approx.BulkTorsionDiff2

/-!
# Frame derivatives of the plane-distance functions `rPlane`

For a plane `p` the radius `r_p = rPlane p` is, in the chart `toE6`, `√(nu2P P p)`, `nu2P = ‖Y‖²`,
`Y = Xarr ∘ Φ_F⁻¹ − s_p` (`rmlY`).  By `fderiv_Xarr_frame` and `fderiv_psi_Xf`, `D Y (E_i) = ± wArr_{π i}(Y)`, hence
off the plane the frame derivatives of `r_p` are `c_i = ± ⟨Y, wArr_{π i} Y⟩ / |Y|` and
`Σ_i c_i² = Σ_j ⟨Y, wArr_j Y⟩²/r² = 1 + 4 m̃² Y₃²(Y₁²+Y₂²)/r² ≤ 1 + m̃² r²` (`rml_frame_sum_sq`).
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Filter
namespace EinsteinSmallDiameter.Approx.RminLip
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM BulkTorsion

/-- The array coordinates of the plane `p` at the chart point `w`: `Y = Xarr(2m,2n)(Φ_F⁻¹ y) − s_p`. -/
noncomputable def rmlY (P : Params) (p : PlaneIdx) (w : E6) : Assembly.Potentials.E3 :=
  Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p

theorem rml_wArr_shift (P : Params) (p : PlaneIdx) (j : Fin 6) (X : Assembly.Potentials.E3) :
    wArr P j (X - shiftP P p) = wArr P j X := by
  obtain ⟨s0, s1, -⟩ := shiftP_apply P p
  fin_cases j <;> simp [wArr, s0, s1]

theorem rml_contDiff_Y (P : Params) (p : PlaneIdx) : ContDiff ℝ ∞ (rmlY P p) := by
  have h1 : ContDiff ℝ ∞ (fun z : E6 => Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm z) - shiftP P p) :=
    (contDiff_Xarr P _ _).sub contDiff_const
  exact h1.comp (contDiff_psiE p.F)

theorem rml_Y_frame (P : Params) (p : PlaneIdx) (w : E6) (i : Fin 6) :
    fderiv ℝ (rmlY P p) w (Xf P i w) = psiSign p.F i • wArr P (psiPerm p.F i) (rmlY P p w) := by
  have hd1 : DifferentiableAt ℝ
      (fun z : E6 => Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm z) - shiftP P p) (psiE p.F w) :=
    (((contDiff_Xarr P _ _).sub contDiff_const).differentiable (by simp)) _
  have hd2 : DifferentiableAt ℝ (psiE p.F) w := ((contDiff_psiE p.F).differentiable (by simp)) w
  have e : rmlY P p = (fun z : E6 => Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm z) - shiftP P p) ∘
      psiE p.F := rfl
  rw [e, fderiv_comp w hd1 hd2]
  simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_psi_Xf, map_smul, fderiv_sub_const, fderiv_Xarr_frame, ← rml_wArr_shift P p]
  rfl

theorem rml_nu2P_eq (P : Params) (p : PlaneIdx) (w : E6) : nu2P P p w = ‖rmlY P p w‖ ^ 2 := by
  have h0 : 0 ≤ nu2P P p w := by unfold nu2P; positivity
  rw [rmlY, norm_Y_eq, Real.sq_sqrt h0]

theorem rml_r_eq (P : Params) (p : PlaneIdx) (w : E6) :
    rPlane P.L2 P.L3 P.LT p (toE6.symm w) = ‖rmlY P p w‖ := by
  rw [rPlane_eqP, rmlY, norm_Y_eq]

/-- Frame derivative of `r_p` in the chart, off the plane. -/
theorem rml_frame_deriv (P : Params) (p : PlaneIdx) (w : E6) (i : Fin 6) (hr : 0 < ‖rmlY P p w‖) :
    fderiv ℝ (fun w : E6 => rPlane P.L2 P.L3 P.LT p (toE6.symm w)) w (Xf P i w) =
      psiSign p.F i * ⟪rmlY P p w, wArr P (psiPerm p.F i) (rmlY P p w)⟫ / ‖rmlY P p w‖ := by
  have hY : HasFDerivAt (rmlY P p) (fderiv ℝ (rmlY P p) w) w :=
    (((rml_contDiff_Y P p).differentiable (by simp)) w).hasFDerivAt
  have h2 := hY.norm_sq
  have hfun : (fun w : E6 => rPlane P.L2 P.L3 P.LT p (toE6.symm w)) = fun w => Real.sqrt (‖rmlY P p w‖ ^ 2) := by
    funext w'; rw [rml_r_eq, Real.sqrt_sq (norm_nonneg _)]
  rw [hfun]
  have h3 := h2.sqrt (by positivity)
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, rml_Y_frame, Real.sqrt_sq hr.le]
  simp only [inner_smul_right, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  field_simp

end EinsteinSmallDiameter.Approx.RminLip
