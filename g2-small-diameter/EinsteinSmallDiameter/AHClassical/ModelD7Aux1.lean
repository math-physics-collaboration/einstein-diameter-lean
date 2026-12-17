import EinsteinSmallDiameter.AHClassical.CoeffLeaves

/-!
# Lemma D7 (`su2_equivariant`): `SU(2)`-equivariance of the explicit metric and triple

Route. No normal form of `L`
is needed:
* the four one-forms are `dt = 2B(z, ·)`, `σ₃ = −2B(iz, ·)/t`, `σ₂ = 2B(Jz, ·)/t`, `σ₁ = −2B(iJz, ·)/t` with
  `B(z, w) = Re⟨z, w⟩`, and `B` is `L`-invariant by polarization (`L` is real-linear and preserves `|·|²`);
  with `L i = i L`, `L J = J L` all four forms are `L`-invariant, hence so are `g` and the `ω̃_l`;
* the columns of `t R(z)` are `xh(z + Jz)/2`, `xh(z + iJz)/2`, `xh z`; the maps `z ↦ z + Jz`, `z ↦ z + iJz`
  commute with `L`, so the hypothesis on `xh` gives `R(Lz) = A R(z)` column by column.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD7Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- The real inner product `B(z, w) = Re(z̄₁w₁ + z̄₂w₂)`. -/
noncomputable def ip (z w : C2) : ℝ := (conj z.1 * w.1 + conj z.2 * w.2).re

lemma ip_polar (z w : C2) : ip z w = (sqNorm (z + w) - sqNorm z - sqNorm w) / 2 := by
  simp only [ip, sqNorm, Complex.normSq_apply, Prod.fst_add, Prod.snd_add, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

lemma ip_L (L : C2 →L[ℝ] C2) (hL : ∀ z, sqNorm (L z) = sqNorm z) (z w : C2) :
    ip (L z) (L w) = ip z w := by
  rw [ip_polar, ip_polar, ← map_add, hL, hL, hL]

lemma dtF_eq (z w : C2) : dtF z w = 2 * ip z w := rfl

lemma sigma3_eq (z w : C2) : sigma3 z w = -2 * ip (Complex.I • z) w / sqNorm z := by
  simp only [sigma3, ip, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

lemma sigma2_eq (z w : C2) : sigma2 z w = 2 * ip (Jq z) w / sqNorm z := by
  simp only [sigma2, ip, Jq, EndModel.J, Complex.add_re, Complex.sub_re, Complex.neg_re,
    Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_im, neg_neg]
  ring

lemma sigma1_eq (z w : C2) : sigma1 z w = -2 * ip (Complex.I • Jq z) w / sqNorm z := by
  simp only [sigma1, ip, Jq, EndModel.J, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.add_re,
    Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.I_re, Complex.I_im, neg_neg]
  ring

section Invariance

variable (L : C2 →L[ℝ] C2) (hL : ∀ z, sqNorm (L z) = sqNorm z)
  (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))

include hL in
lemma dtF_L (z w : C2) : dtF (L z) (L w) = dtF z w := by
  rw [dtF_eq, dtF_eq, ip_L L hL]

include hL hi in
lemma sigma3_L (z w : C2) : sigma3 (L z) (L w) = sigma3 z w := by
  rw [sigma3_eq, sigma3_eq, ← hi, ip_L L hL, hL]

include hL hJ in
lemma sigma2_L (z w : C2) : sigma2 (L z) (L w) = sigma2 z w := by
  rw [sigma2_eq, sigma2_eq, ← hJ, ip_L L hL, hL]

include hL hi hJ in
lemma sigma1_L (z w : C2) : sigma1 (L z) (L w) = sigma1 z w := by
  rw [sigma1_eq, sigma1_eq, ← hJ, ← hi, ip_L L hL, hL]

include hL hi hJ in
lemma gT_L (z v w : C2) : gT (L z) (L v) (L w) = gT z v w := by
  simp only [gT, classicalMetric, hL z, dtF_L L hL, sigma1_L L hL hi hJ, sigma2_L L hL hJ,
    sigma3_L L hL hi]

include hL hi hJ in
lemma omegaT_L (l : Fin 3) (z v w : C2) : omegaT l (L z) (L v) (L w) = omegaT l z v w := by
  simp only [omegaT, wedge11, hL z, dtF_L L hL, sigma1_L L hL hi hJ, sigma2_L L hL hJ,
    sigma3_L L hL hi]

end Invariance

/-! ### The columns of `R(z)` -/

/-- The unnormalised matrix `t R(z)` (`Rz z = (sqNorm z)⁻¹ • Mz z` by definition). -/
noncomputable def Mz (z : C2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(z.1 ^ 2 - z.2 ^ 2).re, (z.1 ^ 2 - z.2 ^ 2).im, 2 * (z.1 * conj z.2).re;
    -(z.1 ^ 2 + z.2 ^ 2).im, (z.1 ^ 2 + z.2 ^ 2).re, -2 * (z.1 * conj z.2).im;
    -2 * (z.1 * z.2).re, -2 * (z.1 * z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

lemma Rz_eq (z : C2) : Rz z = (sqNorm z)⁻¹ • Mz z := rfl

/-- The maps whose `xh` gives the columns: `z + Jz`, `z + iJz`, `z`. -/
noncomputable def rho (l : Fin 3) (z : C2) : C2 := ![z + Jq z, z + Complex.I • Jq z, z] l

/-- `xh(ρ_l z) = c_l (t R(z)) e_l` with `c = (2, 2, 1)`. -/
def cst (l : Fin 3) : ℝ := ![2, 2, 1] l

lemma cst_ne (l : Fin 3) : cst l ≠ 0 := by
  fin_cases l <;> norm_num [cst]

lemma xh_rho (z : C2) (k l : Fin 3) : xh (rho l z) k = cst l * Mz z k l := by
  rcases z with ⟨⟨x1, y1⟩, ⟨x2, y2⟩⟩
  fin_cases l <;> fin_cases k <;>
    simp [rho, cst, Mz, xh, Jq, EndModel.J, Complex.normSq_apply, pow_two] <;> ring

lemma rho_L (L : C2 →L[ℝ] C2) (hi : ∀ z, L (Complex.I • z) = Complex.I • L z)
    (hJ : ∀ z, L (Jq z) = Jq (L z)) (l : Fin 3) (z : C2) : rho l (L z) = L (rho l z) := by
  fin_cases l <;> simp [rho, map_add, hJ, hi]

/-- `R(Lz) = A R(z)`. -/
lemma Rz_L (L : C2 →L[ℝ] C2) (A : SO3) (hL : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))
    (hA : ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) (z : C2) (k l : Fin 3) :
    Rz (L z) k l = ∑ m, (A : Matrix (Fin 3) (Fin 3) ℝ) k m * Rz z m l := by
  have hM : Mz (L z) k l = ∑ m, (A : Matrix (Fin 3) (Fin 3) ℝ) k m * Mz z m l := by
    have h1 : cst l * Mz (L z) k l = cst l * ∑ m, (A : Matrix (Fin 3) (Fin 3) ℝ) k m * Mz z m l := by
      rw [← xh_rho, rho_L L hi hJ, hA, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, xh_rho]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    exact mul_left_cancel₀ (cst_ne l) h1
  simp only [Rz_eq, Matrix.smul_apply, smul_eq_mul, hL z, hM, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Lemma D7**, without the (unused) hypothesis `π < |z|²`. -/
theorem su2_equivariant_aux (L : C2 →L[ℝ] C2) (A : SO3) (hL : ∀ z, sqNorm (L z) = sqNorm z)
    (hi : ∀ z, L (Complex.I • z) = Complex.I • L z) (hJ : ∀ z, L (Jq z) = Jq (L z))
    (hA : ∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) (z v w : C2) :
    gT (L z) (L v) (L w) = gT z v w ∧
      ∀ k, WT k (L z) (L v) (L w) = ∑ l, (A : Matrix (Fin 3) (Fin 3) ℝ) k l * WT l z v w := by
  refine ⟨gT_L L hL hi hJ z v w, fun k ↦ ?_⟩
  simp only [WT, Rz_L L A hL hi hJ hA, omegaT_L L hL hi hJ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

end EinsteinSmallDiameter.AHClassical.ModelD7Aux1
