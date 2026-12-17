import EinsteinSmallDiameter.AHL2.Defs

/-! Proofs of lemmas GR1, GR2, GR4. -/

namespace EinsteinSmallDiameter.AHL2.GroupLeavesGR1Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

theorem rotSO3_add (j : Fin 3) (a b : ℝ) : rotSO3 j (a + b) = rotSO3 j a * rotSO3 j b := by
  apply Subtype.ext
  show rotAxis j (a + b) = rotAxis j a * rotAxis j b
  ext p q
  fin_cases j <;> fin_cases p <;> fin_cases q <;>
    simp [rotAxis, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring

theorem Ls_neg (j : Fin 3) (s : ℝ) (z : C2) : Ls j s (Ls j (-s) z) = z := by
  have H := Complex.cos_sq_add_sin_sq ((s : ℂ) * (1 / 2))
  obtain ⟨z1, z2⟩ := z
  fin_cases j <;> refine Prod.ext ?_ ?_ <;>
    simp [Ls, Xgen, neg_div, Real.sin_neg, Real.cos_neg] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring_nf <;>
    first | linear_combination z1 * H | linear_combination z2 * H

theorem slice_relations (t : ℝ) (v : C2) :
    Ls 2 Real.pi (zSlice t) = Complex.I • zSlice t ∧
      Ls 1 Real.pi (zSlice t) = Complex.I ^ 2 • Jq (zSlice t) ∧
      Complex.I • T1 v = Ls 2 Real.pi v ∧ Complex.I ^ 2 • Jq (T2 v) = Ls 1 Real.pi v := by
  obtain ⟨v1, v2⟩ := v
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;>
    simp [Ls, Xgen, zSlice, Jq, EndModel.J, T1, T2] <;> ring

end EinsteinSmallDiameter.AHL2.GroupLeavesGR1Aux1
