import EinsteinSmallDiameter.AHClassical.ModelD5Aux1
import EinsteinSmallDiameter.AHClassical.ModelD6Aux3
import EinsteinSmallDiameter.AHClassical.ModelDbAux2

/-!
# Part D5-2: `dξ̃_j^♭` in the coframe, and on the frame `fT` (lemma D5)

`dξ̃_j^♭ = ∑_l R_jl (−(a_l²)' dt∧σ_l + (a_l² − a_m² − a_n²) σ_m∧σ_n)` (`dxi_formula`: structure equations only),
and on the orthonormal frame (values of the coframe from `ModelDbAux2.frame_table`, i.e. lemmas D1, D2):
`dξ̃_j^♭(f_a, f_b) = ∑_l R_jl (M_l)_ab` (`frame_dxiT_of`, lemma C2 for `(a_l²)'`, lemma C1 for the products).
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD5Aux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelD6Aux1
  EinsteinSmallDiameter.AHClassical.ModelD5Aux1 EinsteinSmallDiameter.AHClassical.ModelD6Aux3

/-- The left-invariant forms `σ_l` indexed by `l`. -/
noncomputable def sig (l : Fin 3) : C2 → C2 → ℝ := ![sigma1, sigma2, sigma3] l

lemma sig_eq (l : Fin 3) (z w : C2) : sig l z w = tau l z w / sqNorm z := by
  fin_cases l <;> rfl

/-- `dξ̃_j^♭(v, w) = ∑_l R_jl (−(a_l²)' (dt∧σ_l)(v, w) + (a_l² − a_m² − a_n²) (σ_m∧σ_n)(v, w))`. -/
lemma dxi_formula {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (v w : C2) :
    Dxi j z v w - Dxi j z w v = ∑ l, Rz z j l *
      (-asqd l (sqNorm z) * (dtF z v * sig l z w - dtF z w * sig l z v) +
        (asq l (sqNorm z) - asq (l + 1) (sqNorm z) - asq (l + 2) (sqNorm z)) *
          (sig (l + 1) z v * sig (l + 2) z w - sig (l + 1) z w * sig (l + 2) z v)) := by
  have ht : sqNorm z ≠ 0 := (lt_trans Real.pi_pos hz).ne'
  simp only [Dxi, Fin.sum_univ_three, H, Hd, sig_eq, Rz_apply, Fin.reduceAdd]
  simp only [DPm_div0 ht, DPm_div1 ht, DPm_div2 ht, tau_div0 ht v w, tau_div0 ht w v,
    tau_div1 ht v w, tau_div1 ht w v, tau_div2 ht v w, tau_div2 ht w v]
  field_simp
  ring

/-- **Lemma D5**, with D1 and D2 as hypotheses: `dξ̃_j^♭(f_a, f_b) = ∑_l R_jl (M_l)_ab`. -/
theorem frame_dxiT_of (hD1 : ModelDbAux2.D1Stmt) (hD2 : ModelDbAux2.D2Stmt) {z : C2}
    (hz : Real.pi < sqNorm z) (j : Fin 3) (a b : Fin 4) :
    dxiT j z (fT a z) (fT b z) = ∑ l, Rz z j l * Mstd l (sqNorm z) a b := by
  have hpos : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have ht : sqNorm z ≠ 0 := hpos.ne'
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩ :=
    ModelDbAux2.frame_table hD1 hD2 hpos
  obtain ⟨-, -, -, ha, hb, hc, hab, hbc, hca, hA, hB, hC⟩ := CoeffLeaves.coeff_products hz
  have ha0 : aT (sqNorm z) ≠ 0 := ha.ne'
  have hb0 : bT (sqNorm z) ≠ 0 := hb.ne'
  have hc0 : cT (sqNorm z) ≠ 0 := hc.ne
  rw [dxiT_eq_Dxi hz, dxi_formula hz]
  simp only [Fin.sum_univ_three, sig, asq, asqd, muT, Mstd, Fin.reduceAdd, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  simp only [← hA, ← hB, ← hC, ← hab, ← hbc, ← hca]
  fin_cases a <;> fin_cases b <;>
  simp [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, unitAlt, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
  field_simp <;>
  ring

end EinsteinSmallDiameter.AHClassical.ModelD5Aux2
