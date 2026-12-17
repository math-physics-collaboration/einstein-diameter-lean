import EinsteinSmallDiameter.AHClassical.ModelDbAux1

/-!
# Part 2: lemmas D3 `frame_orthonormal` and D4 `frame_WT` from D1, D2, C1
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelDbAux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelDbAux1

/-- Statement of D1 as a hypothesis. -/
def D1Stmt : Prop := ∀ {z : C2}, 0 < sqNorm z → Rz z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- Statement of D2 as a hypothesis. -/
def D2Stmt : Prop := ∀ {z : C2}, 0 < sqNorm z → ∀ (j : Fin 3),
    sigma1 z (Xgen j z) = -Rz z j 0 ∧ sigma2 z (Xgen j z) = -Rz z j 1 ∧
      sigma3 z (Xgen j z) = -Rz z j 2 ∧ dtF z (Xgen j z) = 0

lemma frame_table (hD1 : D1Stmt) (hD2 : D2Stmt) {z : C2} (hz : 0 < sqNorm z) :
    dtF z (fT 0 z) = -(sqNorm z) / bT (sqNorm z) ∧ dtF z (fT 1 z) = 0 ∧ dtF z (fT 2 z) = 0 ∧
    dtF z (fT 3 z) = 0 ∧
    sigma1 z (fT 0 z) = 0 ∧ sigma1 z (fT 1 z) = (aT (sqNorm z))⁻¹ ∧ sigma1 z (fT 2 z) = 0 ∧
    sigma1 z (fT 3 z) = 0 ∧
    sigma2 z (fT 0 z) = 0 ∧ sigma2 z (fT 1 z) = 0 ∧ sigma2 z (fT 2 z) = (bT (sqNorm z))⁻¹ ∧
    sigma2 z (fT 3 z) = 0 ∧
    sigma3 z (fT 0 z) = 0 ∧ sigma3 z (fT 1 z) = 0 ∧ sigma3 z (fT 2 z) = 0 ∧
    sigma3 z (fT 3 z) = (cT (sqNorm z))⁻¹ := by
  have hR := hD1 hz
  have hX := hD2 hz
  refine ⟨dtF_f0 z, ?_, ?_, ?_, sigma1_f0 z, ?_, ?_, ?_, sigma2_f0 z, ?_, ?_, ?_, sigma3_f0 z, ?_, ?_, ?_⟩
  · rw [fT_1, dtF_smul, dtF_eT hR hX]; simp
  · rw [fT_2, dtF_smul, dtF_eT hR hX]; simp
  · rw [fT_3, dtF_smul, dtF_eT hR hX]; simp
  · rw [fT_1, sigma1_smul, sigma1_eT hR hX]; simp
  · rw [fT_2, sigma1_smul, sigma1_eT hR hX]; simp
  · rw [fT_3, sigma1_smul, sigma1_eT hR hX]; simp
  · rw [fT_1, sigma2_smul, sigma2_eT hR hX]; simp
  · rw [fT_2, sigma2_smul, sigma2_eT hR hX]; simp
  · rw [fT_3, sigma2_smul, sigma2_eT hR hX]; simp
  · rw [fT_1, sigma3_smul, sigma3_eT hR hX]; simp
  · rw [fT_2, sigma3_smul, sigma3_eT hR hX]; simp
  · rw [fT_3, sigma3_smul, sigma3_eT hR hX]; simp

theorem frame_orthonormal_of (hD1 : D1Stmt) (hD2 : D2Stmt) {z : C2} (hz : Real.pi < sqNorm z)
    (a b : Fin 4) : gT z (fT a z) (fT b z) = if a = b then 1 else 0 := by
  have hpos : 0 < sqNorm z := lt_trans Real.pi_pos hz
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    frame_table hD1 hD2 hpos
  obtain ⟨_, _, _, ha, hb, hc, _, _, _, ha2, hb2, hc2⟩ := CoeffLeaves.coeff_products hz
  have key : gT z (fT a z) (fT b z) =
      bSqT (sqNorm z) / sqNorm z ^ 2 * (dtF z (fT a z) * dtF z (fT b z)) +
      aSqT (sqNorm z) * (sigma1 z (fT a z) * sigma1 z (fT b z)) +
      bSqT (sqNorm z) * (sigma2 z (fT a z) * sigma2 z (fT b z)) +
      cSqT (sqNorm z) * (sigma3 z (fT a z) * sigma3 z (fT b z)) := rfl
  rw [key, ← ha2, ← hb2, ← hc2]
  have ht : sqNorm z ≠ 0 := hpos.ne'
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15] <;> simp <;> field_simp

end EinsteinSmallDiameter.AHClassical.ModelDbAux2
