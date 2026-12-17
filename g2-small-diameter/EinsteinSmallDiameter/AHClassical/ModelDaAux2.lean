import EinsteinSmallDiameter.AHClassical.ModelDaAux1

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelDaAux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

lemma sq_eq (x1 y1 x2 y2 : ℝ) :
    sqNorm ((⟨x1, y1⟩, ⟨x2, y2⟩) : C2) = x1^2+y1^2+x2^2+y2^2 := by
  simp [sqNorm, Complex.normSq_apply, pow_two]; ring

lemma coframe_real (x1 y1 x2 y2 : ℝ) (hn : 0 < x1^2+y1^2+x2^2+y2^2) (j : Fin 3) :
    sigma1 (⟨x1, y1⟩, ⟨x2, y2⟩) (Xgen j (⟨x1, y1⟩, ⟨x2, y2⟩)) = -Rz (⟨x1, y1⟩, ⟨x2, y2⟩) j 0 ∧
    sigma2 (⟨x1, y1⟩, ⟨x2, y2⟩) (Xgen j (⟨x1, y1⟩, ⟨x2, y2⟩)) = -Rz (⟨x1, y1⟩, ⟨x2, y2⟩) j 1 ∧
    sigma3 (⟨x1, y1⟩, ⟨x2, y2⟩) (Xgen j (⟨x1, y1⟩, ⟨x2, y2⟩)) = -Rz (⟨x1, y1⟩, ⟨x2, y2⟩) j 2 ∧
    dtF (⟨x1, y1⟩, ⟨x2, y2⟩) (Xgen j (⟨x1, y1⟩, ⟨x2, y2⟩)) = 0 := by
  have hn0 : x1^2+y1^2+x2^2+y2^2 ≠ 0 := hn.ne'
  rw [ModelDaAux1.Rz_re]
  fin_cases j <;>
  · refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [Xgen, sigma1, sigma2, sigma3, dtF, sq_eq, Complex.normSq_apply, pow_two] <;>
    field_simp <;> ring

/-- D2. -/
theorem coframe_Xgen' {z : C2} (hz : 0 < sqNorm z) (j : Fin 3) :
    sigma1 z (Xgen j z) = -Rz z j 0 ∧ sigma2 z (Xgen j z) = -Rz z j 1 ∧
      sigma3 z (Xgen j z) = -Rz z j 2 ∧ dtF z (Xgen j z) = 0 := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  exact coframe_real x1 y1 x2 y2 (by rw [sq_eq] at hz; exact hz) j

end EinsteinSmallDiameter.AHClassical.ModelDaAux2
