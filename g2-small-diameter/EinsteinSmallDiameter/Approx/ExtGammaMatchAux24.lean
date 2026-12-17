import EinsteinSmallDiameter.Approx.ExtGammaMatchAux23

/-!
# `ExtGammaMatchAux24`: `d W_j^TN = 0` on `ℂ² \ {|z|² ≤ 2}` (frame triples)
-/

open scoped ContDiff ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
namespace ExtGammaMatch
open Construction Nil AHEndModel EndDefs AHEndAux

theorem differentiableAt_W2 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) : DifferentiableAt ℝ (fun y => W2 j y) z := by
  have h0 : sqNorm z ≠ 0 := by linarith
  unfold W2
  exact (differentiableAt_wC (hd_thL z h0) (hd_dxL j z)).sub
    ((hd_V z h0).smul (differentiableAt_wC (hd_dxL (j + 1) z) (hd_dxL (j + 2) z)))

set_option maxHeartbeats 800000 in
theorem dW2_012 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun y => W2 j y) z ![Fv 0 z, Fv 1 z, Fv 2 z] = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  rw [dform2_apply _ z (differentiableAt_W2 j z hz)]
  simp only [W2_apply]
  have hrel := xh_sq z
  fin_cases j <;>
  · simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
      [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fd_th, fd_dx, fd_V]
    all_goals simp [frame_dx _ _ z h0, frame_th _ z h0, drr_frame _ z h0, Nth_zF, Nth_FF _ _ z h0, nF, xq, dx_FF _ _ _ z h0,
      hF, eF, Rf, Rm, Fin.sum_univ_three]
    all_goals simp only [Vfun_c]
    all_goals generalize xh z 0 = x0 at *
    all_goals generalize xh z 1 = x1 at *
    all_goals generalize xh z 2 = x2 at *
    all_goals generalize sqNorm z = S at *
    all_goals (have e2 := pow_x2 x0 x1 x2 S hrel
               field_simp
               ring_nf
               try (simp only [e2]; try ring))

set_option maxHeartbeats 800000 in
theorem dW2_013 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun y => W2 j y) z ![Fv 0 z, Fv 1 z, Fv 3 z] = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  rw [dform2_apply _ z (differentiableAt_W2 j z hz)]
  simp only [W2_apply]
  have hrel := xh_sq z
  fin_cases j <;>
  · simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
      [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fd_th, fd_dx, fd_V]
    all_goals simp [frame_dx _ _ z h0, frame_th _ z h0, drr_frame _ z h0, Nth_zF, Nth_FF _ _ z h0, nF, xq, dx_FF _ _ _ z h0,
      hF, eF, Rf, Rm, Fin.sum_univ_three]
    all_goals simp only [Vfun_c]
    all_goals generalize xh z 0 = x0 at *
    all_goals generalize xh z 1 = x1 at *
    all_goals generalize xh z 2 = x2 at *
    all_goals generalize sqNorm z = S at *
    all_goals (have e2 := pow_x2 x0 x1 x2 S hrel
               field_simp
               ring_nf
               try (simp only [e2]; try ring))

set_option maxHeartbeats 800000 in
theorem dW2_023 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun y => W2 j y) z ![Fv 0 z, Fv 2 z, Fv 3 z] = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  rw [dform2_apply _ z (differentiableAt_W2 j z hz)]
  simp only [W2_apply]
  have hrel := xh_sq z
  fin_cases j <;>
  · simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
      [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fd_th, fd_dx, fd_V]
    all_goals simp [frame_dx _ _ z h0, frame_th _ z h0, drr_frame _ z h0, Nth_zF, Nth_FF _ _ z h0, nF, xq, dx_FF _ _ _ z h0,
      hF, eF, Rf, Rm, Fin.sum_univ_three]
    all_goals simp only [Vfun_c]
    all_goals generalize xh z 0 = x0 at *
    all_goals generalize xh z 1 = x1 at *
    all_goals generalize xh z 2 = x2 at *
    all_goals generalize sqNorm z = S at *
    all_goals (have e2 := pow_x2 x0 x1 x2 S hrel
               field_simp
               ring_nf
               try (simp only [e2]; try ring))

set_option maxHeartbeats 800000 in
theorem dW2_123 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun y => W2 j y) z ![Fv 1 z, Fv 2 z, Fv 3 z] = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  rw [dform2_apply _ z (differentiableAt_W2 j z hz)]
  simp only [W2_apply]
  have hrel := xh_sq z
  fin_cases j <;>
  · simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
      [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, fd_th, fd_dx, fd_V]
    all_goals simp [frame_dx _ _ z h0, frame_th _ z h0, drr_frame _ z h0, Nth_zF, Nth_FF _ _ z h0, nF, xq, dx_FF _ _ _ z h0,
      hF, eF, Rf, Rm, Fin.sum_univ_three]
    all_goals simp only [Vfun_c]
    all_goals generalize xh z 0 = x0 at *
    all_goals generalize xh z 1 = x1 at *
    all_goals generalize xh z 2 = x2 at *
    all_goals generalize sqNorm z = S at *
    all_goals (have e2 := pow_x2 x0 x1 x2 S hrel
               field_simp
               ring_nf
               try (simp only [e2]; try ring))

end ExtGammaMatch
end Approx
end EinsteinSmallDiameter
