import EinsteinSmallDiameter.AHClassical.Defs
import EinsteinSmallDiameter.AHClassical.EllipticBridge

/-!
# Lemma C2: derivatives of the coefficient functions (the Atiyah–Hitchin ODE system)

Six quotient-rule computations from the Atiyah–Hitchin ODE system (`ellBridge_hasDerivAt_qOf_Eof`).
-/

namespace EinsteinSmallDiameter.AHClassical.CoeffC2Aux

open EinsteinSmallDiameter.AHClassical

section
variable {t : ℝ} (ht : Real.pi < t)
include ht

private theorem facts :
    HasDerivAt qOf (-(1 - qOf t) * qOf t / (Eof t - qOf t * t / 2)) t ∧
      HasDerivAt Eof (qOf t * (Eof t - t / 2) / (2 * (Eof t - qOf t * t / 2))) t ∧
      0 < qOf t ∧ 0 < Eof t ∧ 0 < t - 2 * Eof t ∧ 0 < 2 * Eof t - qOf t * t ∧ 0 < t := by
  obtain ⟨h1, h2⟩ := ellBridge_hasDerivAt_qOf_Eof ht
  obtain ⟨a, _, c, d, e⟩ := ellBridge_coeff_ineq ht
  exact ⟨h1, h2, a, c, d, e, by linarith [Real.pi_pos]⟩

theorem d_aSq :
    HasDerivAt aSqT (-(abT t / (t * bcT t)) * (bSqT t - 2 * bcT t + cSqT t - aSqT t)) t := by
  obtain ⟨hq, hE, q0, E0, d0, e0, t0⟩ := facts ht
  have h := (((hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub (hE.const_mul 2))).mul
    ((hE.const_mul 2).sub (hq.mul (hasDerivAt_id' t)))).div (hE.const_mul 2) (by positivity)
  try simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at h
  refine h.congr_deriv ?_
  have h3 : Eof t * 2 - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h4 : Eof t * 2 - qOf t * t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h5 : t - Eof t * 2 ≠ 0 := by intro h; apply d0.ne'; linarith
  have h6 : 2 * Eof t - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h7 : t - 2 * Eof t ≠ 0 := d0.ne'
  have h8 : 2 * Eof t - qOf t * t ≠ 0 := e0.ne'
  have h9 : t ≠ 0 := t0.ne'
  have h10 : Eof t ≠ 0 := E0.ne'
  have hD : Eof t - qOf t * t / 2 ≠ 0 := by intro h; apply e0.ne'; linarith
  have hca : caT t = -(t * (2 * Eof t - qOf t * t)) := by simp only [caT]; ring
  simp only [aSqT, bSqT, cSqT, abT, bcT, aSq, bSq, cSq]
  field_simp
  ring

theorem d_bSq :
    HasDerivAt bSqT (-(bSqT t / (t * caT t)) * (cSqT t - 2 * caT t + aSqT t - bSqT t)) t := by
  obtain ⟨hq, hE, q0, E0, d0, e0, t0⟩ := facts ht
  have h := ((((hE.const_mul 2).mul (hasDerivAt_id' t))).mul
    ((hasDerivAt_id' t).sub (hE.const_mul 2))).div
    ((hE.const_mul 2).sub (hq.mul (hasDerivAt_id' t))) e0.ne'
  try simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at h
  refine h.congr_deriv ?_
  have h3 : Eof t * 2 - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h4 : Eof t * 2 - qOf t * t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h5 : t - Eof t * 2 ≠ 0 := by intro h; apply d0.ne'; linarith
  have h6 : 2 * Eof t - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h7 : t - 2 * Eof t ≠ 0 := d0.ne'
  have h8 : 2 * Eof t - qOf t * t ≠ 0 := e0.ne'
  have h9 : t ≠ 0 := t0.ne'
  have h10 : Eof t ≠ 0 := E0.ne'
  have hD : Eof t - qOf t * t / 2 ≠ 0 := by intro h; apply e0.ne'; linarith
  have hca : caT t = -(t * (2 * Eof t - qOf t * t)) := by simp only [caT]; ring
  rw [hca]
  simp only [aSqT, bSqT, cSqT, abT, bcT, aSq, bSq, cSq]
  field_simp
  ring

theorem d_cSq :
    HasDerivAt cSqT (-(bcT t / (t * abT t)) * (aSqT t - 2 * abT t + bSqT t - cSqT t)) t := by
  obtain ⟨hq, hE, q0, E0, d0, e0, t0⟩ := facts ht
  have h := ((((hE.const_mul 2).mul (hasDerivAt_id' t))).mul
    ((hE.const_mul 2).sub (hq.mul (hasDerivAt_id' t)))).div
    ((hasDerivAt_id' t).sub (hE.const_mul 2)) d0.ne'
  try simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at h
  refine h.congr_deriv ?_
  have h3 : Eof t * 2 - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h4 : Eof t * 2 - qOf t * t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h5 : t - Eof t * 2 ≠ 0 := by intro h; apply d0.ne'; linarith
  have h6 : 2 * Eof t - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h7 : t - 2 * Eof t ≠ 0 := d0.ne'
  have h8 : 2 * Eof t - qOf t * t ≠ 0 := e0.ne'
  have h9 : t ≠ 0 := t0.ne'
  have h10 : Eof t ≠ 0 := E0.ne'
  have hD : Eof t - qOf t * t / 2 ≠ 0 := by intro h; apply e0.ne'; linarith
  have hca : caT t = -(t * (2 * Eof t - qOf t * t)) := by simp only [caT]; ring
  simp only [aSqT, bSqT, cSqT, abT, bcT, aSq, bSq, cSq]
  field_simp
  ring

theorem d_ab :
    HasDerivAt abT (-(bcT t - abT t - bSqT t) / t) t := by
  obtain ⟨hq, hE, q0, E0, d0, e0, t0⟩ := facts ht
  have h := (hasDerivAt_id' t).mul ((hasDerivAt_id' t).sub (hE.const_mul 2))
  try simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at h
  refine h.congr_deriv ?_
  have h3 : Eof t * 2 - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h4 : Eof t * 2 - qOf t * t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h5 : t - Eof t * 2 ≠ 0 := by intro h; apply d0.ne'; linarith
  have h6 : 2 * Eof t - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h7 : t - 2 * Eof t ≠ 0 := d0.ne'
  have h8 : 2 * Eof t - qOf t * t ≠ 0 := e0.ne'
  have h9 : t ≠ 0 := t0.ne'
  have h10 : Eof t ≠ 0 := E0.ne'
  have hD : Eof t - qOf t * t / 2 ≠ 0 := by intro h; apply e0.ne'; linarith
  have hca : caT t = -(t * (2 * Eof t - qOf t * t)) := by simp only [caT]; ring
  simp only [aSqT, bSqT, cSqT, abT, bcT, aSq, bSq, cSq]
  field_simp
  ring

theorem d_bc :
    HasDerivAt bcT (-(abT t - bSqT t - bcT t) / t) t := by
  obtain ⟨hq, hE, q0, E0, d0, e0, t0⟩ := facts ht
  have h := ((hasDerivAt_id' t).const_mul (-2)).mul hE
  try simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at h
  refine h.congr_deriv ?_
  have h3 : Eof t * 2 - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h4 : Eof t * 2 - qOf t * t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h5 : t - Eof t * 2 ≠ 0 := by intro h; apply d0.ne'; linarith
  have h6 : 2 * Eof t - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h7 : t - 2 * Eof t ≠ 0 := d0.ne'
  have h8 : 2 * Eof t - qOf t * t ≠ 0 := e0.ne'
  have h9 : t ≠ 0 := t0.ne'
  have h10 : Eof t ≠ 0 := E0.ne'
  have hD : Eof t - qOf t * t / 2 ≠ 0 := by intro h; apply e0.ne'; linarith
  have hca : caT t = -(t * (2 * Eof t - qOf t * t)) := by simp only [caT]; ring
  simp only [aSqT, bSqT, cSqT, abT, bcT, aSq, bSq, cSq]
  field_simp
  ring

theorem d_ca :
    HasDerivAt caT (-(bSqT t - bcT t - abT t) / t) t := by
  obtain ⟨hq, hE, q0, E0, d0, e0, t0⟩ := facts ht
  have h := (((hasDerivAt_id' t).const_mul (-2)).mul hE).add
    (((hasDerivAt_id' t).pow 2).mul hq)
  try simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply] at h
  refine h.congr_deriv ?_
  have h3 : Eof t * 2 - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h4 : Eof t * 2 - qOf t * t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h5 : t - Eof t * 2 ≠ 0 := by intro h; apply d0.ne'; linarith
  have h6 : 2 * Eof t - t * qOf t ≠ 0 := by intro h; apply e0.ne'; linarith
  have h7 : t - 2 * Eof t ≠ 0 := d0.ne'
  have h8 : 2 * Eof t - qOf t * t ≠ 0 := e0.ne'
  have h9 : t ≠ 0 := t0.ne'
  have h10 : Eof t ≠ 0 := E0.ne'
  have hD : Eof t - qOf t * t / 2 ≠ 0 := by intro h; apply e0.ne'; linarith
  have hca : caT t = -(t * (2 * Eof t - qOf t * t)) := by simp only [caT]; ring
  simp only [aSqT, bSqT, cSqT, abT, bcT, aSq, bSq, cSq]
  field_simp
  ring

theorem hasDerivAt_coeffs' :
    HasDerivAt aSqT (-(abT t / (t * bcT t)) * (bSqT t - 2 * bcT t + cSqT t - aSqT t)) t ∧
    HasDerivAt bSqT (-(bSqT t / (t * caT t)) * (cSqT t - 2 * caT t + aSqT t - bSqT t)) t ∧
    HasDerivAt cSqT (-(bcT t / (t * abT t)) * (aSqT t - 2 * abT t + bSqT t - cSqT t)) t ∧
    HasDerivAt abT (-(bcT t - abT t - bSqT t) / t) t ∧
    HasDerivAt bcT (-(abT t - bSqT t - bcT t) / t) t ∧
    HasDerivAt caT (-(bSqT t - bcT t - abT t) / t) t :=
  ⟨d_aSq ht, d_bSq ht, d_cSq ht, d_ab ht, d_bc ht, d_ca ht⟩

end
end EinsteinSmallDiameter.AHClassical.CoeffC2Aux
