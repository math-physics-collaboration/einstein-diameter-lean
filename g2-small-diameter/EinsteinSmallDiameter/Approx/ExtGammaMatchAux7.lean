import EinsteinSmallDiameter.Approx.ExtGammaMatchAux3

/-!
# `ExtGammaMatchAux7`: `d β_j = a_j - a_{j+1}` on sorted frame triples
The frame-triple identities `trip_j_pqs`: `(d b2_j - (aC_j - aC_{j+1}))(F_p, F_q, F_s) = 0`.  Proof: Leibniz in the explicit
covector fields (`dXi`, `dIW`), atoms at the frame in closed form (`ExtGammaMatchAux3`), then an identity of rational
functions of `x = x(z)` and `S = |z|²` modulo `x₀² + x₁² + x₂² = S²` (elimination of the powers of `x₂`).
-/

open scoped ContDiff ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
namespace ExtGammaMatch
open Construction Nil AHEndModel EndDefs AHEndAux

set_option maxHeartbeats 800000 in
theorem trip_1_023 (z : C2) (hz : 2 < sqNorm z) :
    (extDeriv (fun y => b2 1 y) z - (aC 1 z - aC 2 z)) ![Fv 0 z, Fv 2 z, Fv 3 z] = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply, dform2_apply _ z (differentiableAt_b2 1 z hz)]
  simp only [b2_apply, aC_apply]
  simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
    [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, dXi _ z _ _ hz, dIW _ _ z _ _ hz]
  simp only [xiL_apply, iwL_apply, Rd, Rf, kap, tau, Fin.sum_univ_three]
  simp [frame_dx _ _ z h0, frame_th _ z h0, Rm, drr_frame _ z h0, Nth_zF, Nth_FF _ _ z h0, nF, xq, dx_FF _ _ _ z h0, hF, eF, Rf, Fin.sum_univ_three]
  have hrel := xh_sq z
  have hr2 : sqNorm z - 2 ≠ 0 := by linarith
  simp only [Vfun_c]
  generalize xh z 0 = x0 at *
  generalize xh z 1 = x1 at *
  generalize xh z 2 = x2 at *
  generalize sqNorm z = S at *
  have e2 := pow_x2 x0 x1 x2 S hrel
  have e3 : x2 ^ 3 = x2 * (S ^ 2 - x0 ^ 2 - x1 ^ 2) := by rw [pow_succ, e2]; ring
  have e4 : x2 ^ 4 = (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 2 := by rw [show x2 ^ 4 = (x2 ^ 2) ^ 2 by ring, e2]
  have e5 : x2 ^ 5 = x2 * (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 2 := by rw [show x2 ^ 5 = x2 * (x2 ^ 2) ^ 2 by ring, e2]
  have e6 : x2 ^ 6 = (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 3 := by rw [show x2 ^ 6 = (x2 ^ 2) ^ 3 by ring, e2]
  have e7 : x2 ^ 7 = x2 * (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 3 := by rw [show x2 ^ 7 = x2 * (x2 ^ 2) ^ 3 by ring, e2]
  have e8 : x2 ^ 8 = (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 4 := by rw [show x2 ^ 8 = (x2 ^ 2) ^ 4 by ring, e2]
  field_simp
  ring_nf
  try (simp only [e2, e3, e4, e5, e6, e7, e8]; try ring)

set_option maxHeartbeats 800000 in
theorem trip_1_123 (z : C2) (hz : 2 < sqNorm z) :
    (extDeriv (fun y => b2 1 y) z - (aC 1 z - aC 2 z)) ![Fv 1 z, Fv 2 z, Fv 3 z] = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.sub_apply, dform2_apply _ z (differentiableAt_b2 1 z hz)]
  simp only [b2_apply, aC_apply]
  simp (disch := first | assumption | fun_prop (disch := assumption) | (beta_reduce; assumption))
    [fderiv_fun_mul, fderiv_fun_add, fderiv_fun_sub, dXi _ z _ _ hz, dIW _ _ z _ _ hz]
  simp only [xiL_apply, iwL_apply, Rd, Rf, kap, tau, Fin.sum_univ_three]
  simp [frame_dx _ _ z h0, frame_th _ z h0, Rm, drr_frame _ z h0, Nth_zF, Nth_FF _ _ z h0, nF, xq, dx_FF _ _ _ z h0, hF, eF, Rf, Fin.sum_univ_three]
  have hrel := xh_sq z
  have hr2 : sqNorm z - 2 ≠ 0 := by linarith
  simp only [Vfun_c]
  generalize xh z 0 = x0 at *
  generalize xh z 1 = x1 at *
  generalize xh z 2 = x2 at *
  generalize sqNorm z = S at *
  have e2 := pow_x2 x0 x1 x2 S hrel
  have e3 : x2 ^ 3 = x2 * (S ^ 2 - x0 ^ 2 - x1 ^ 2) := by rw [pow_succ, e2]; ring
  have e4 : x2 ^ 4 = (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 2 := by rw [show x2 ^ 4 = (x2 ^ 2) ^ 2 by ring, e2]
  have e5 : x2 ^ 5 = x2 * (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 2 := by rw [show x2 ^ 5 = x2 * (x2 ^ 2) ^ 2 by ring, e2]
  have e6 : x2 ^ 6 = (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 3 := by rw [show x2 ^ 6 = (x2 ^ 2) ^ 3 by ring, e2]
  have e7 : x2 ^ 7 = x2 * (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 3 := by rw [show x2 ^ 7 = x2 * (x2 ^ 2) ^ 3 by ring, e2]
  have e8 : x2 ^ 8 = (S ^ 2 - x0 ^ 2 - x1 ^ 2) ^ 4 := by rw [show x2 ^ 8 = (x2 ^ 2) ^ 4 by ring, e2]
  field_simp
  ring_nf
  try (simp only [e2, e3, e4, e5, e6, e7, e8]; try ring)

end ExtGammaMatch
end Approx
end EinsteinSmallDiameter
