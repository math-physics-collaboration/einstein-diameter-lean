import EinsteinSmallDiameter.AHL2.Defs
import EinsteinSmallDiameter.AHClassical.CoeffC4Aux1

/-!
# Proofs of the model inequalities GE5 (`gT_Xgen_le`) and GE6 (`dtF_sq_le`)
-/

namespace EinsteinSmallDiameter.AHL2.GeomLeavesE2Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- The elementary bounds on `t ≥ 4`: `E ≤ π/2`, `t − 2E ≥ 1/2`, `2E − qt ≥ 1/2`, and the positivity facts. -/
theorem basic {t : ℝ} (ht : 4 ≤ t) :
    0 < Eof t ∧ Eof t ≤ Real.pi / 2 ∧ 1 / 2 ≤ t - 2 * Eof t ∧ 0 < qOf t ∧ 1 / 2 ≤ 2 * Eof t - qOf t * t := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hq, -, hE, -, -⟩ := CoeffLeaves.coeff_ineq hp
  have h1 := coeffC4_Eof_le t
  have h2 := ET_sub_qT_ge_quarter (t := t) ht
  change 1 / 4 ≤ Eof t - qOf t * t / 2 at h2
  refine ⟨hE, h1, ?_, hq, by linarith⟩
  linarith [Real.pi_lt_d2]

theorem bSq_lower {t : ℝ} (ht : 4 ≤ t) : (1 - Real.pi / 4) * t ^ 2 ≤ bSqT t := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hE, hE2, h3, hq, h5⟩ := basic ht
  obtain ⟨-, -, -, -, h6⟩ := CoeffLeaves.coeff_ineq hp
  have h6' : 0 < 2 * Eof t - qOf t * t := by linarith
  have hqt : 0 < qOf t * t := by positivity
  unfold bSqT bSq
  rw [le_div_iff₀ h6']
  have h7 : 0 < t - 2 * Eof t := by linarith
  have : (1 - Real.pi / 4) * t ^ 2 ≤ t * (t - 2 * Eof t) := by
    have e1 : t * (t - Real.pi) ≤ t * (t - 2 * Eof t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 0 ≤ Real.pi * t * (t - 4) := by
      have := Real.pi_pos
      exact mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc (1 - Real.pi / 4) * t ^ 2 * (2 * Eof t - qOf t * t)
      ≤ t * (t - 2 * Eof t) * (2 * Eof t) := by
        apply mul_le_mul this (by linarith) h6'.le (by positivity)
    _ = _ := by ring

theorem bSq_upper {t : ℝ} (ht : 4 ≤ t) : bSqT t ≤ 2 * Real.pi * t ^ 2 := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hE, hE2, h3, hq, h5⟩ := basic ht
  have h6' : 0 < 2 * Eof t - qOf t * t := by linarith
  unfold bSqT bSq
  rw [div_le_iff₀ h6']
  have h7 : t - 2 * Eof t ≤ t := by linarith
  have h8 : 0 < t - 2 * Eof t := by linarith
  have : 2 * Eof t * t * (t - 2 * Eof t) ≤ Real.pi * t * t := by
    have := mul_le_mul (mul_le_mul (by linarith : 2 * Eof t ≤ Real.pi) le_rfl (by linarith) (by positivity))
      h7 h8.le (by positivity)
    nlinarith
  have h12 : Real.pi * t ^ 2 ≤ 2 * Real.pi * t ^ 2 * (2 * Eof t - qOf t * t) := by
    have := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2 * Real.pi * t ^ 2)
    nlinarith
  nlinarith

theorem aSq_upper {t : ℝ} (ht : 4 ≤ t) : aSqT t ≤ t ^ 2 := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hE, hE2, h3, hq, h5⟩ := basic ht
  unfold aSqT aSq
  rw [div_le_iff₀ (by linarith)]
  have h8 : 0 < t - 2 * Eof t := by linarith
  have h6' : 0 < 2 * Eof t - qOf t * t := by linarith
  have : t * (t - 2 * Eof t) * (2 * Eof t - qOf t * t) ≤ t * t * (2 * Eof t) := by
    apply mul_le_mul (by nlinarith) (by nlinarith [mul_pos hq (by linarith : (0:ℝ) < t)]) h6'.le (by positivity)
  nlinarith

theorem cSq_upper {t : ℝ} (ht : 4 ≤ t) : cSqT t ≤ 2 * Real.pi ^ 2 * t ^ 2 := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hE, hE2, h3, hq, h5⟩ := basic ht
  have h8 : 0 < t - 2 * Eof t := by linarith
  have h6' : 0 < 2 * Eof t - qOf t * t := by linarith
  unfold cSqT cSq
  rw [div_le_iff₀ h8]
  have h9 : 2 * Eof t - qOf t * t ≤ Real.pi := by
    nlinarith [mul_pos hq (by linarith : (0:ℝ) < t)]
  have h10 : 2 * Eof t * t * (2 * Eof t - qOf t * t) ≤ Real.pi * t * Real.pi := by
    apply mul_le_mul (mul_le_mul (by linarith) le_rfl (by linarith) (by positivity)) h9 h6'.le (by positivity)
  have h11 : Real.pi ^ 2 * t ≤ Real.pi ^ 2 * t ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg Real.pi)
  have h12 : Real.pi ^ 2 * t ^ 2 ≤ 2 * Real.pi ^ 2 * t ^ 2 * (t - 2 * Eof t) := by
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * Real.pi ^ 2 * t ^ 2)
    nlinarith
  nlinarith

theorem Rz_sq_le {z : C2} (hz : 0 < sqNorm z) (j l : Fin 3) : Rz z j l ^ 2 ≤ 1 := by
  have h := ModelLeaves.Rz_mem hz
  have h0 := (Matrix.mem_orthogonalGroup_iff _ _).1 (Matrix.mem_specialOrthogonalGroup_iff.1 h).1
  have h1 := congrFun (congrFun h0 j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
  simp only [Matrix.transpose_apply, Fin.sum_univ_three] at h1
  have h2 : ∑ m, Rz z j m ^ 2 = 1 := by
    simp only [Fin.sum_univ_three]; nlinarith
  rw [← h2]
  exact Finset.single_le_sum (f := fun m => Rz z j m ^ 2) (fun m _ => sq_nonneg _) (Finset.mem_univ l)

theorem gT_Xgen_le : ∃ C : ℝ, ∀ (j : Fin 3) (z : C2), 4 ≤ sqNorm z →
    gT z (Xgen j z) (Xgen j z) ≤ C * sqNorm z ^ 2 := by
  refine ⟨1 + 2 * Real.pi + 2 * Real.pi ^ 2, fun j z hz => ?_⟩
  have hz0 : 0 < sqNorm z := by linarith
  obtain ⟨h1, h2, h3, h4⟩ := ModelLeaves.coframe_Xgen hz0 j
  have ha := aSq_upper hz
  have hb := bSq_upper hz
  have hc := cSq_upper hz
  have hp : Real.pi < sqNorm z := by linarith [Real.pi_lt_d2]
  obtain ⟨-, hb0, hc0, -⟩ := CoeffLeaves.coeff_products hp
  obtain ⟨ha0, -⟩ := CoeffLeaves.coeff_products hp
  have r0 := Rz_sq_le hz0 j 0
  have r1 := Rz_sq_le hz0 j 1
  have r2 := Rz_sq_le hz0 j 2
  have : gT z (Xgen j z) (Xgen j z) = bSqT (sqNorm z) / sqNorm z ^ 2 * 0 +
      aSqT (sqNorm z) * (Rz z j 0 ^ 2) + bSqT (sqNorm z) * (Rz z j 1 ^ 2) +
      cSqT (sqNorm z) * (Rz z j 2 ^ 2) := by
    simp only [gT, classicalMetric, h1, h2, h3, h4]
    simp only [aSqT, bSqT, cSqT]; ring
  rw [this]
  have := ha0.le; have := hb0.le; have := hc0.le
  have e0 : aSqT (sqNorm z) * Rz z j 0 ^ 2 ≤ sqNorm z ^ 2 := by nlinarith
  have e1 : bSqT (sqNorm z) * Rz z j 1 ^ 2 ≤ 2 * Real.pi * sqNorm z ^ 2 := by nlinarith
  have e2 : cSqT (sqNorm z) * Rz z j 2 ^ 2 ≤ 2 * Real.pi ^ 2 * sqNorm z ^ 2 := by nlinarith
  nlinarith

theorem dtF_sq_le : ∃ C : ℝ, ∀ z : C2, 4 ≤ sqNorm z → ∀ v : C2, dtF z v ^ 2 ≤ C * gT z v v := by
  have hpi := Real.pi_lt_d2
  have hpos : 0 < 1 - Real.pi / 4 := by linarith
  refine ⟨1 / (1 - Real.pi / 4), fun z hz v => ?_⟩
  have hz0 : 0 < sqNorm z := by linarith
  have hp : Real.pi < sqNorm z := by linarith
  obtain ⟨ha0, hb0, hc0, -⟩ := CoeffLeaves.coeff_products hp
  have hb := bSq_lower hz
  have h : bSqT (sqNorm z) / sqNorm z ^ 2 * (dtF z v * dtF z v) ≤ gT z v v := by
    simp only [gT, classicalMetric]
    change _ ≤ bSqT (sqNorm z) / sqNorm z ^ 2 * (dtF z v * dtF z v) + aSqT (sqNorm z) * (sigma1 z v * sigma1 z v) +
      bSqT (sqNorm z) * (sigma2 z v * sigma2 z v) + cSqT (sqNorm z) * (sigma3 z v * sigma3 z v)
    nlinarith [mul_self_nonneg (sigma1 z v), mul_self_nonneg (sigma2 z v), mul_self_nonneg (sigma3 z v),
      mul_nonneg ha0.le (mul_self_nonneg (sigma1 z v)), mul_nonneg hb0.le (mul_self_nonneg (sigma2 z v)),
      mul_nonneg hc0.le (mul_self_nonneg (sigma3 z v))]
  have h2 : (1 - Real.pi / 4) ≤ bSqT (sqNorm z) / sqNorm z ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact hb
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos]
  nlinarith [mul_self_nonneg (dtF z v), mul_le_mul_of_nonneg_right h2 (mul_self_nonneg (dtF z v))]

end EinsteinSmallDiameter.AHL2.GeomLeavesE2Aux1
