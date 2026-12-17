import EinsteinSmallDiameter.AHClassical.ModelDbAux2

/-!
# Part 3: lemma D4 `frame_WT`
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelDbAux3

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelDbAux1
  EinsteinSmallDiameter.AHClassical.ModelDbAux2

lemma omega_frame (hD1 : D1Stmt) (hD2 : D2Stmt) {z : C2} (hz : Real.pi < sqNorm z)
    (l : Fin 3) (a b : Fin 4) : omegaT l z (fT a z) (fT b z) = Sstd l a b := by
  have hpos : 0 < sqNorm z := lt_trans Real.pi_pos hz
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ :=
    frame_table hD1 hD2 hpos
  obtain ⟨_, _, _, ha, hb, hc, hab, hbc, hca, ha2, hb2, hc2⟩ := CoeffLeaves.coeff_products hz
  have ht : sqNorm z ≠ 0 := hpos.ne'
  have ha' := ha.ne'
  have hb' := hb.ne'
  have hc' := hc.ne
  have key : ∀ (l : Fin 3), omegaT l z (fT a z) (fT b z) =
      ![-(abT (sqNorm z) / sqNorm z) * wedge11 (dtF z) (sigma1 z) (fT a z) (fT b z) -
          bcT (sqNorm z) * wedge11 (sigma2 z) (sigma3 z) (fT a z) (fT b z),
        -(bSqT (sqNorm z) / sqNorm z) * wedge11 (dtF z) (sigma2 z) (fT a z) (fT b z) -
          caT (sqNorm z) * wedge11 (sigma3 z) (sigma1 z) (fT a z) (fT b z),
        -(bcT (sqNorm z) / sqNorm z) * wedge11 (dtF z) (sigma3 z) (fT a z) (fT b z) -
          abT (sqNorm z) * wedge11 (sigma1 z) (sigma2 z) (fT a z) (fT b z)] l := fun l => rfl
  rw [key, ← hab, ← hbc, ← hca, ← hb2]
  simp only [wedge11]
  fin_cases l <;> fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Fin.reduceFinMk, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15] <;> simp [Sstd, unitAlt] <;> field_simp

theorem frame_WT_of (hD1 : D1Stmt) (hD2 : D2Stmt) {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3)
    (a b : Fin 4) : WT j z (fT a z) (fT b z) = ∑ l, Rz z j l * Sstd l a b := by
  unfold WT
  exact Finset.sum_congr rfl fun l _ => by rw [omega_frame hD1 hD2 hz]

end EinsteinSmallDiameter.AHClassical.ModelDbAux3
