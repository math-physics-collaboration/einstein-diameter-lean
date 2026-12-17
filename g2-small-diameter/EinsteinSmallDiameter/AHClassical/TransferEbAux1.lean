import EinsteinSmallDiameter.AHClassical.Defs

/-!
# Linear algebra for lemmas E10, E11

For `R ∈ SO(3)` and the matrices `B i = ∑_l R_il S_l` (`Sstd`): the `(2,2)` wedge on the frame is `−2 δ_ij`,
and `B₁ B₀ = −B₂` (matrix product).
-/

namespace EinsteinSmallDiameter.AHClassical.TransferEbAux1

open EinsteinSmallDiameter.AHClassical

/-- The matrix of `W_i` in the frame. -/
def Bm (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) (a b : Fin 4) : ℝ := ∑ l, R i l * Sstd l a b

theorem orth_rows {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i j : Fin 3) : ∑ l, R i l * R j l = if i = j then 1 else 0 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have h2 := Matrix.mem_unitaryGroup_iff.mp h
  have := congrFun (congrFun h2 i) j
  simp [Matrix.mul_apply, Matrix.one_apply] at this
  simpa using this

theorem cross_rows {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    R 2 0 = R 0 1 * R 1 2 - R 0 2 * R 1 1 ∧ R 2 1 = R 0 2 * R 1 0 - R 0 0 * R 1 2 ∧
      R 2 2 = R 0 0 * R 1 1 - R 0 1 * R 1 0 := by
  have hu := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).2
  have h1 : R * star R = 1 := Matrix.mem_unitaryGroup_iff.mp hu
  have hadj : Matrix.adjugate R = star R := by
    have := Matrix.adjugate_mul R
    rw [hd, one_smul] at this
    calc Matrix.adjugate R = Matrix.adjugate R * (R * star R) := by rw [h1, mul_one]
      _ = (Matrix.adjugate R * R) * star R := by rw [mul_assoc]
      _ = star R := by rw [this, one_mul]
  have e := fun i j ↦ congrFun (congrFun hadj i) j
  have e0 := e 0 2
  have e1 := e 1 2
  have e2 := e 2 2
  rw [Matrix.adjugate_fin_three] at e0 e1 e2
  simp at e0 e1 e2
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem wedge_alg {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (i j : Fin 3) :
    Bm R i 0 1 * Bm R j 2 3 + Bm R i 2 3 * Bm R j 0 1 - Bm R i 0 2 * Bm R j 1 3 - Bm R i 1 3 * Bm R j 0 2 +
      Bm R i 0 3 * Bm R j 1 2 + Bm R i 1 2 * Bm R j 0 3 = if i = j then -2 else 0 := by
  have h := orth_rows hR i j
  simp only [Fin.sum_univ_three] at h
  simp only [Bm, Sstd, Fin.sum_univ_three]
  simp [unitAlt]
  split_ifs with hij
  · subst hij; simp at h; linarith
  · simp only [hij, if_false] at h; linarith

theorem quat_alg {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (a c : Fin 4) : ∑ b, Bm R 1 a b * Bm R 0 b c = - Bm R 2 a c := by
  obtain ⟨c0, c1, c2⟩ := cross_rows hR
  have h := orth_rows hR 0 1
  simp only [Fin.sum_univ_three] at h
  simp at h
  simp only [Bm, Sstd, Fin.sum_univ_three, Fin.sum_univ_four]
  fin_cases a <;> fin_cases c <;> simp [unitAlt] <;> linarith

end EinsteinSmallDiameter.AHClassical.TransferEbAux1
