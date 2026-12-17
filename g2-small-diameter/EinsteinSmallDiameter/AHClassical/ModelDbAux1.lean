import EinsteinSmallDiameter.AHClassical.CoeffLeaves

/-!
# Part 1: values of the coframe on the frame `fT` (support for lemmas D3, D4)
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelDbAux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-! ### linearity of the forms -/

lemma dtF_add (z v w : C2) : dtF z (v + w) = dtF z v + dtF z w := by
  simp only [dtF, Prod.fst_add, Prod.snd_add]
  rw [mul_add, mul_add, ← add_add_add_comm, Complex.add_re]; ring
lemma dtF_smul (z : C2) (r : ℝ) (v : C2) : dtF z (r • v) = r * dtF z v := by
  simp only [dtF, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  have : conj z.1 * (↑r * v.1) + conj z.2 * (↑r * v.2) = (r : ℂ) * (conj z.1 * v.1 + conj z.2 * v.2) := by ring
  rw [this, Complex.re_ofReal_mul]; ring
lemma dtF_neg (z v : C2) : dtF z (-v) = - dtF z v := by
  have := dtF_smul z (-1) v
  simpa using this

lemma sigma1_add (z v w : C2) : sigma1 z (v + w) = sigma1 z v + sigma1 z w := by
  simp only [sigma1, Prod.fst_add, Prod.snd_add]
  have : z.1 * (v.2 + w.2) - z.2 * (v.1 + w.1) = (z.1 * v.2 - z.2 * v.1) + (z.1 * w.2 - z.2 * w.1) := by ring
  rw [this, Complex.add_im]; ring
lemma sigma1_smul (z : C2) (r : ℝ) (v : C2) : sigma1 z (r • v) = r * sigma1 z v := by
  simp only [sigma1, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  have : z.1 * (↑r * v.2) - z.2 * (↑r * v.1) = (r : ℂ) * (z.1 * v.2 - z.2 * v.1) := by ring
  rw [this, Complex.im_ofReal_mul]; ring
lemma sigma1_neg (z v : C2) : sigma1 z (-v) = - sigma1 z v := by
  simpa using sigma1_smul z (-1) v

lemma sigma2_add (z v w : C2) : sigma2 z (v + w) = sigma2 z v + sigma2 z w := by
  simp only [sigma2, Prod.fst_add, Prod.snd_add]
  have : z.1 * (v.2 + w.2) - z.2 * (v.1 + w.1) = (z.1 * v.2 - z.2 * v.1) + (z.1 * w.2 - z.2 * w.1) := by ring
  rw [this, Complex.add_re]; ring
lemma sigma2_smul (z : C2) (r : ℝ) (v : C2) : sigma2 z (r • v) = r * sigma2 z v := by
  simp only [sigma2, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  have : z.1 * (↑r * v.2) - z.2 * (↑r * v.1) = (r : ℂ) * (z.1 * v.2 - z.2 * v.1) := by ring
  rw [this, Complex.re_ofReal_mul]; ring
lemma sigma2_neg (z v : C2) : sigma2 z (-v) = - sigma2 z v := by
  simpa using sigma2_smul z (-1) v

lemma sigma3_add (z v w : C2) : sigma3 z (v + w) = sigma3 z v + sigma3 z w := by
  simp only [sigma3, Prod.fst_add, Prod.snd_add]
  have : conj z.1 * (v.1 + w.1) + conj z.2 * (v.2 + w.2) =
      (conj z.1 * v.1 + conj z.2 * v.2) + (conj z.1 * w.1 + conj z.2 * w.2) := by ring
  rw [this, Complex.add_im]; ring
lemma sigma3_smul (z : C2) (r : ℝ) (v : C2) : sigma3 z (r • v) = r * sigma3 z v := by
  simp only [sigma3, Prod.smul_fst, Prod.smul_snd, Complex.real_smul]
  have : conj z.1 * (↑r * v.1) + conj z.2 * (↑r * v.2) = (r : ℂ) * (conj z.1 * v.1 + conj z.2 * v.2) := by ring
  rw [this, Complex.im_ofReal_mul]; ring
lemma sigma3_neg (z v : C2) : sigma3 z (-v) = - sigma3 z v := by
  simpa using sigma3_smul z (-1) v

/-! ### values on `z` -/

lemma dtF_self (z : C2) : dtF z z = 2 * sqNorm z := by
  simp only [dtF, sqNorm]
  have h1 : conj z.1 * z.1 = (Complex.normSq z.1 : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  have h2 : conj z.2 * z.2 = (Complex.normSq z.2 : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [h1, h2, ← Complex.ofReal_add, Complex.ofReal_re]
lemma sigma1_self (z : C2) : sigma1 z z = 0 := by
  simp only [sigma1]; have : z.1 * z.2 - z.2 * z.1 = 0 := by ring
  rw [this]; simp
lemma sigma2_self (z : C2) : sigma2 z z = 0 := by
  simp only [sigma2]; have : z.1 * z.2 - z.2 * z.1 = 0 := by ring
  rw [this]; simp
lemma sigma3_self (z : C2) : sigma3 z z = 0 := by
  simp only [sigma3]
  have h1 : conj z.1 * z.1 = (Complex.normSq z.1 : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  have h2 : conj z.2 * z.2 = (Complex.normSq z.2 : ℂ) := Complex.normSq_eq_conj_mul_self.symm
  rw [h1, h2, ← Complex.ofReal_add, Complex.ofReal_im]; simp

/-! ### orthogonality of `R` and values on `eT` -/

lemma Rz_orth {z : C2} (hR : Rz z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (l m : Fin 3) :
    ∑ j, Rz z j l * Rz z j m = if l = m then 1 else 0 := by
  have h := (Matrix.mem_specialOrthogonalGroup_iff.mp hR).1
  rw [Matrix.mem_unitaryGroup_iff'] at h
  have := congrFun (congrFun h l) m
  simp only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] at this
  exact this

lemma eT_expand (l : Fin 3) (z : C2) :
    eT l z = -(Rz z 0 l • Xgen 0 z + Rz z 1 l • Xgen 1 z + Rz z 2 l • Xgen 2 z) := by
  simp [eT, Fin.sum_univ_three]

section
variable {z : C2}
  (hR : Rz z ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
  (hX : ∀ j : Fin 3, sigma1 z (Xgen j z) = -Rz z j 0 ∧ sigma2 z (Xgen j z) = -Rz z j 1 ∧
      sigma3 z (Xgen j z) = -Rz z j 2 ∧ dtF z (Xgen j z) = 0)

include hR hX

lemma dtF_eT (l : Fin 3) : dtF z (eT l z) = 0 := by
  rw [eT_expand, dtF_neg, dtF_add, dtF_add, dtF_smul, dtF_smul, dtF_smul,
    (hX 0).2.2.2, (hX 1).2.2.2, (hX 2).2.2.2]; ring

lemma sigma1_eT (l : Fin 3) : sigma1 z (eT l z) = if l = 0 then 1 else 0 := by
  rw [eT_expand, sigma1_neg, sigma1_add, sigma1_add, sigma1_smul, sigma1_smul, sigma1_smul,
    (hX 0).1, (hX 1).1, (hX 2).1]
  have := Rz_orth hR l 0
  simp only [Fin.sum_univ_three] at this
  linarith
lemma sigma2_eT (l : Fin 3) : sigma2 z (eT l z) = if l = 1 then 1 else 0 := by
  rw [eT_expand, sigma2_neg, sigma2_add, sigma2_add, sigma2_smul, sigma2_smul, sigma2_smul,
    (hX 0).2.1, (hX 1).2.1, (hX 2).2.1]
  have := Rz_orth hR l 1
  simp only [Fin.sum_univ_three] at this
  linarith
lemma sigma3_eT (l : Fin 3) : sigma3 z (eT l z) = if l = 2 then 1 else 0 := by
  rw [eT_expand, sigma3_neg, sigma3_add, sigma3_add, sigma3_smul, sigma3_smul, sigma3_smul,
    (hX 0).2.2.1, (hX 1).2.2.1, (hX 2).2.2.1]
  have := Rz_orth hR l 2
  simp only [Fin.sum_univ_three] at this
  linarith

end

/-! ### values on `fT` -/

lemma dtF_f0 (z : C2) : dtF z (fT 0 z) = -(sqNorm z) / bT (sqNorm z) := by
  have : fT 0 z = (-(2 * bT (sqNorm z))⁻¹) • z := by simp [fT]
  rw [this, dtF_smul, dtF_self]
  by_cases h : bT (sqNorm z) = 0
  · simp [h]
  · field_simp

lemma sigma1_f0 (z : C2) : sigma1 z (fT 0 z) = 0 := by
  have : fT 0 z = (-(2 * bT (sqNorm z))⁻¹) • z := by simp [fT]
  rw [this, sigma1_smul, sigma1_self]; simp
lemma sigma2_f0 (z : C2) : sigma2 z (fT 0 z) = 0 := by
  have : fT 0 z = (-(2 * bT (sqNorm z))⁻¹) • z := by simp [fT]
  rw [this, sigma2_smul, sigma2_self]; simp
lemma sigma3_f0 (z : C2) : sigma3 z (fT 0 z) = 0 := by
  have : fT 0 z = (-(2 * bT (sqNorm z))⁻¹) • z := by simp [fT]
  rw [this, sigma3_smul, sigma3_self]; simp

lemma fT_1 (z : C2) : fT 1 z = (aT (sqNorm z))⁻¹ • eT 0 z := by simp [fT]
lemma fT_2 (z : C2) : fT 2 z = (bT (sqNorm z))⁻¹ • eT 1 z := by simp [fT]
lemma fT_3 (z : C2) : fT 3 z = (cT (sqNorm z))⁻¹ • eT 2 z := by simp [fT]

end EinsteinSmallDiameter.AHClassical.ModelDbAux1
