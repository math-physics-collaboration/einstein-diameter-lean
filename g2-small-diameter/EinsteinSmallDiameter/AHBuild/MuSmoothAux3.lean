import EinsteinSmallDiameter.AHBuild.MuSmoothAux1
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Helpers for `MuSmooth.lean`, file 3: `μ ∈ [0, 1)` on the unit sphere of `Sym₀(3)`

If `S` is symmetric, traceless, `tr S² = 1`, and `λ³ − λ/2 = det S`, then `λ` is an eigenvalue of `S`
(`det(λ − S) = λ³ − λ/2 − det S`); with an eigenvector `v` and `n = |v|²`, the symmetric matrix
`T = n S + (λ/2)(n − 3vvᵀ)` satisfies `Σ T_ij² = n²(1 − 3λ²/2)`, so `λ² ≤ 2/3`. Hence `det S ≤ 1/(3√6)` and
`μ = 4/3 − 2λ₁² ≥ 0`. Helpers in the namespace `MuSmoothAux3`.
-/

namespace EinsteinSmallDiameter.AHBuild.MuSmoothAux3

open MuSmoothAux1

/-- Every real root `λ` of `λ³ − λ/2 = det S` has `λ² ≤ 2/3`, for `S` on the unit sphere of `Sym₀(3)`. -/
theorem lam_sq_le {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) {l : ℝ} (hl : l ^ 3 - l / 2 = mdet S) : l ^ 2 ≤ 2 / 3 := by
  have htr' : S 0 0 + S 1 1 + S 2 2 = 0 := by
    unfold mtr at htr; simpa [Fin.sum_univ_three] using htr
  have hn' : S 0 0 ^ 2 + S 1 1 ^ 2 + S 2 2 ^ 2 + 2 * S 0 1 ^ 2 + 2 * S 0 2 ^ 2 + 2 * S 1 2 ^ 2 = 1 := by
    unfold mtr mmul at hn
    simp only [Fin.sum_univ_three] at hn
    rw [hsym 1 0, hsym 2 0, hsym 2 1] at hn
    linear_combination hn
  have hdet := mdet_eq S
  rw [hsym 1 0, hsym 2 0, hsym 2 1] at hdet
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => (if i = j then l else 0) - S i j with hM_def
  have hM : M.det = 0 := by
    rw [Matrix.det_fin_three]
    simp only [hM_def, Matrix.of_apply]
    simp only [Fin.isValue, Fin.reduceEq, if_true, if_false, sub_zero, zero_sub]
    rw [hsym 1 0, hsym 2 0, hsym 2 1]
    linear_combination (-l ^ 2 + l * (S 0 0 + S 1 1 + S 2 2) / 2) * htr' - (l / 2) * hn' + hl + hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hM
  have e : ∀ i, (M.mulVec v) i = 0 := fun i => by rw [hv]; rfl
  have e0 : l * v 0 - (S 0 0 * v 0 + S 0 1 * v 1 + S 0 2 * v 2) = 0 := by
    have := e 0
    simp only [hM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Fin.reduceEq, if_true, if_false] at this
    linarith
  have e1 : l * v 1 - (S 0 1 * v 0 + S 1 1 * v 1 + S 1 2 * v 2) = 0 := by
    have := e 1
    simp only [hM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Fin.reduceEq, if_true, if_false] at this
    rw [hsym 1 0] at this
    linarith
  have e2 : l * v 2 - (S 0 2 * v 0 + S 1 2 * v 1 + S 2 2 * v 2) = 0 := by
    have := e 2
    simp only [hM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Fin.reduceEq, if_true, if_false] at this
    rw [hsym 2 0, hsym 2 1] at this
    linarith
  have hn0 : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
    by_contra h
    apply hv0
    have h0 : v 0 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h1 : v 1 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    have h2 : v 2 ^ 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    funext i
    fin_cases i
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h0
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    · exact pow_eq_zero_iff (two_ne_zero) |>.1 h2
  have key : (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 * (1 - 3 / 2 * l ^ 2) =
      ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * S 0 0 + l / 2 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 3 * v 0 ^ 2)) ^ 2
      + ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * S 1 1 + l / 2 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 3 * v 1 ^ 2)) ^ 2
      + ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * S 2 2 + l / 2 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) - 3 * v 2 ^ 2)) ^ 2
      + 2 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * S 0 1 - l / 2 * (3 * v 0 * v 1)) ^ 2
      + 2 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * S 0 2 - l / 2 * (3 * v 0 * v 2)) ^ 2
      + 2 * ((v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * S 1 2 - l / 2 * (3 * v 1 * v 2)) ^ 2 := by
    linear_combination (-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2) * hn'
      + (-(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 * l) * htr'
      + (-3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * l * v 0) * e0
      + (-3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * l * v 1) * e1
      + (-3 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) * l * v 2) * e2
  have hR : 0 ≤ (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 * (1 - 3 / 2 * l ^ 2) := by
    rw [key]; positivity
  have hpos : 0 < (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) ^ 2 := by positivity
  have := (mul_nonneg_iff_of_pos_left hpos).1 hR
  linarith

/-- On the unit sphere of `Sym₀(3)`, `det S ≤ 1/(3√6)`. -/
theorem mdet_le_of_sphere {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) : mdet S ≤ 1 / (3 * Real.sqrt 6) := by
  have hc := c_pos
  have hc2 := c_sq
  have hb : 1 / (3 * Real.sqrt 6) = (1 / Real.sqrt 6) / 3 := by
    have : Real.sqrt 6 ≠ 0 := by positivity
    field_simp
  rw [hb]
  rcases le_or_gt (mdet S) (-1 / (3 * Real.sqrt 6)) with h | h
  · rw [bnd_eq] at h
    linarith
  · obtain ⟨h1, h2⟩ := spec h
    have hsq := lam_sq_le hsym htr hn h2
    set c := 1 / Real.sqrt 6
    set l := lamTopOfDet (mdet S)
    have hl2c : l ≤ 2 * c := by nlinarith
    have hid : c / 3 - (l ^ 3 - l / 2) = (2 * c - l) * (4 * c ^ 2 + 2 * c * l + l ^ 2 - 1 / 2) := by
      linear_combination (-8 * c) * hc2
    have hf : 0 ≤ (2 * c - l) * (4 * c ^ 2 + 2 * c * l + l ^ 2 - 1 / 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith

/-- `μ ≥ 0` on the unit sphere of `Sym₀(3)`. -/
theorem muOfS_nonneg {S : M3} (hsym : ∀ i j, S i j = S j i) (htr : mtr S = 0)
    (hn : mtr (mmul S S) = 1) : 0 ≤ muOfS S := by
  unfold muOfS
  rcases le_or_gt (mdet S) (-1 / (3 * Real.sqrt 6)) with h | h
  · rw [eq_zero_of_le h]; norm_num
  · have := lam_sq_le hsym htr hn (spec h).2
    linarith

end EinsteinSmallDiameter.AHBuild.MuSmoothAux3
