import EinsteinSmallDiameter.AHClassical.ModelD6Aux2

/-!
# Part 3: the cancellation `dW̃_j = 0` (lemma D6)

`DW j z u v w − DW j z v u w + DW j z w u v = 0`: substitute the structure equations
(`tau_struct`, `Pm_struct*`, `dtF_comm`), the derivatives of the coefficients (lemma C2, in `cfd`) and the
product relations of lemma C1, then clear denominators.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD6Aux3

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelD6Aux1
  EinsteinSmallDiameter.AHClassical.ModelD6Aux2

lemma tau_div0 {z : C2} (ht : sqNorm z ≠ 0) (x y : C2) : tau 0 x y =
    (dtF z x * tau 0 z y - dtF z y * tau 0 z x - (tau 1 z x * tau 2 z y - tau 1 z y * tau 2 z x)) /
      (2 * sqNorm z) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero ht)]
  have h := tau_struct 0 z x y
  simp only [Fin.reduceAdd] at h
  linarith

lemma tau_div1 {z : C2} (ht : sqNorm z ≠ 0) (x y : C2) : tau 1 x y =
    (dtF z x * tau 1 z y - dtF z y * tau 1 z x - (tau 2 z x * tau 0 z y - tau 2 z y * tau 0 z x)) /
      (2 * sqNorm z) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero ht)]
  have h := tau_struct 1 z x y
  simp only [Fin.reduceAdd] at h
  linarith

lemma tau_div2 {z : C2} (ht : sqNorm z ≠ 0) (x y : C2) : tau 2 x y =
    (dtF z x * tau 2 z y - dtF z y * tau 2 z x - (tau 0 z x * tau 1 z y - tau 0 z y * tau 1 z x)) /
      (2 * sqNorm z) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero ht)]
  have h := tau_struct 2 z x y
  simp only [Fin.reduceAdd] at h
  linarith

lemma DPm_div0 {z : C2} (ht : sqNorm z ≠ 0) (x : C2) (j : Fin 3) : DPm z x j 0 =
    (dtF z x * Pm z j 0 + Pm z j 1 * tau 2 z x - Pm z j 2 * tau 1 z x) / sqNorm z := by
  rw [eq_div_iff ht, mul_comm]; exact Pm_struct0 z x j

lemma DPm_div1 {z : C2} (ht : sqNorm z ≠ 0) (x : C2) (j : Fin 3) : DPm z x j 1 =
    (dtF z x * Pm z j 1 - Pm z j 0 * tau 2 z x + Pm z j 2 * tau 0 z x) / sqNorm z := by
  rw [eq_div_iff ht, mul_comm]; exact Pm_struct1 z x j

lemma DPm_div2 {z : C2} (ht : sqNorm z ≠ 0) (x : C2) (j : Fin 3) : DPm z x j 2 =
    (dtF z x * Pm z j 2 + Pm z j 0 * tau 1 z x - Pm z j 1 * tau 0 z x) / sqNorm z := by
  rw [eq_div_iff ht, mul_comm]; exact Pm_struct2 z x j

set_option maxHeartbeats 2000000 in
/-- The cancellation: `dW̃_j = 0`, as an identity between line derivatives. -/
theorem DW_alt {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (u v w : C2) :
    DW j z u v w - DW j z v u w + DW j z w u v = 0 := by
  have ht : sqNorm z ≠ 0 := (lt_trans Real.pi_pos hz).ne'
  obtain ⟨-, -, -, ha, hb, hc, hab, hbc, hca, hA, hB, hC⟩ := CoeffLeaves.coeff_products hz
  have hab0 : abT (sqNorm z) ≠ 0 := by rw [← hab]; exact (mul_pos ha hb).ne'
  have hbc0 : bcT (sqNorm z) ≠ 0 := by rw [← hbc]; exact (mul_neg_of_pos_of_neg hb hc).ne
  have hbb0 : bSqT (sqNorm z) ≠ 0 := by rw [← hB]; exact (pow_pos hb 2).ne'
  have eca : caT (sqNorm z) = abT (sqNorm z) * bcT (sqNorm z) / bSqT (sqNorm z) := by
    rw [eq_div_iff hbb0, ← hab, ← hbc, ← hca, ← hB]; ring
  have eaa : aSqT (sqNorm z) = abT (sqNorm z) ^ 2 / bSqT (sqNorm z) := by
    rw [eq_div_iff hbb0, ← hab, ← hA, ← hB]; ring
  have ecc : cSqT (sqNorm z) = bcT (sqNorm z) ^ 2 / bSqT (sqNorm z) := by
    rw [eq_div_iff hbb0, ← hbc, ← hC, ← hB]; ring
  simp only [DW, Fin.sum_univ_three, Fin.sum_univ_two, G, Gd, cf, cfd, wq, Dwq, Fin.zero_eta,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Fin.reduceAdd]
  simp only [DPm_div0 ht, DPm_div1 ht, DPm_div2 ht,
    tau_div0 ht u v, tau_div0 ht u w, tau_div0 ht v u, tau_div0 ht v w, tau_div0 ht w u,
    tau_div0 ht w v, tau_div1 ht u v, tau_div1 ht u w, tau_div1 ht v u, tau_div1 ht v w,
    tau_div1 ht w u, tau_div1 ht w v, tau_div2 ht u v, tau_div2 ht u w, tau_div2 ht v u,
    tau_div2 ht v w, tau_div2 ht w u, tau_div2 ht w v]
  rw [dtF_comm v u, dtF_comm w u, dtF_comm w v, eca, eaa, ecc]
  field_simp
  ring

/-- **Lemma D6** (`ModelLeaves.dWT_zero`): the coordinate exterior derivative of the explicit triple vanishes on
`{|z|² > π}`. -/
theorem dWT_zero_of {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (u v w : C2) :
    fderiv ℝ (fun z' ↦ WT j z' v w) z u - fderiv ℝ (fun z' ↦ WT j z' u w) z v +
      fderiv ℝ (fun z' ↦ WT j z' u v) z w = 0 := by
  rw [dWT_eq_DW hz j u v w]
  exact DW_alt hz j u v w

end EinsteinSmallDiameter.AHClassical.ModelD6Aux3
