import EinsteinSmallDiameter.AHClassical.CoeffLeaves

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelDaAux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- Entries of `Rz` in real coordinates `z = (x1 + i y1, x2 + i y2)`. -/
lemma Rz_apply (z : C2) (i j : Fin 3) : Rz z i j = (sqNorm z)⁻¹ * (!![(z.1 ^ 2 - z.2 ^ 2).re, (z.1 ^ 2 - z.2 ^ 2).im, 2 * (z.1 * conj z.2).re;
    -(z.1 ^ 2 + z.2 ^ 2).im, (z.1 ^ 2 + z.2 ^ 2).re, -2 * (z.1 * conj z.2).im;
    -2 * (z.1 * z.2).re, -2 * (z.1 * z.2).im, Complex.normSq z.1 - Complex.normSq z.2] i j) := by
  simp [Rz]

lemma Rz_re (x1 y1 x2 y2 : ℝ) :
    Rz (⟨x1, y1⟩, ⟨x2, y2⟩) = (x1^2+y1^2+x2^2+y2^2)⁻¹ • !![x1^2 - y1^2 - x2^2 + y2^2, 2*x1*y1 - 2*x2*y2, 2*(x1*x2 + y1*y2);
      -(2*x1*y1 + 2*x2*y2), x1^2 - y1^2 + x2^2 - y2^2, -2*(y1*x2 - x1*y2);
      -2*(x1*x2 - y1*y2), -2*(x1*y2 + y1*x2), x1^2+y1^2-x2^2-y2^2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rz, sqNorm, Complex.normSq_apply, pow_two] <;> first | ring1 | (left; ring1)

/-- The integer matrix `M` of `Rz`. -/
def Mm (x1 y1 x2 y2 : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![x1^2 - y1^2 - x2^2 + y2^2, 2*x1*y1 - 2*x2*y2, 2*(x1*x2 + y1*y2);
      -(2*x1*y1 + 2*x2*y2), x1^2 - y1^2 + x2^2 - y2^2, -2*(y1*x2 - x1*y2);
      -2*(x1*x2 - y1*y2), -2*(x1*y2 + y1*x2), x1^2+y1^2-x2^2-y2^2]

lemma Mm_mul (x1 y1 x2 y2 : ℝ) :
    Mm x1 y1 x2 y2 * (Mm x1 y1 x2 y2).transpose = (x1^2+y1^2+x2^2+y2^2)^2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Mm, Matrix.mul_apply, Fin.sum_univ_three] <;> ring1

lemma Mm_det (x1 y1 x2 y2 : ℝ) :
    (Mm x1 y1 x2 y2).det = (x1^2+y1^2+x2^2+y2^2)^3 := by
  simp [Mm, Matrix.det_fin_three]
  ring1

lemma mem_real (x1 y1 x2 y2 : ℝ) (hn : 0 < x1^2+y1^2+x2^2+y2^2) :
    ((x1^2+y1^2+x2^2+y2^2)⁻¹ • Mm x1 y1 x2 y2) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  set n := x1^2+y1^2+x2^2+y2^2 with hnn
  have hn0 : n ≠ 0 := hn.ne'
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Mm_mul, smul_smul, smul_smul]
    rw [← hnn, show n⁻¹ * n⁻¹ * n ^ 2 = 1 by field_simp, one_smul]
  · rw [Matrix.det_smul, Mm_det]
    simp only [Fintype.card_fin]
    rw [← hnn]
    field_simp

/-- D1. -/
theorem Rz_mem' {z : C2} (hz : 0 < sqNorm z) : Rz z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  have h : (x1^2+y1^2+x2^2+y2^2) = sqNorm ((⟨x1, y1⟩, ⟨x2, y2⟩) : C2) := by
    simp [sqNorm, Complex.normSq_apply, pow_two]; ring
  rw [Rz_re]
  exact mem_real x1 y1 x2 y2 (h ▸ hz)
end EinsteinSmallDiameter.AHClassical.ModelDaAux1
