import EinsteinSmallDiameter.AHClassical.CoeffLeaves

/-!
# Part 1: building blocks for the exterior derivatives of lemmas D5, D6

Polynomial building blocks on `ℂ²` (real coordinates `x0 … x3`):
* `tau l z w = t·σ_l(z)(w)` (linear in `z` and in `w`), `Pm z = t·R(z)` (quadratic in `z`),
  `DPm z u = ∂_u Pm` (polarization);
* their values along lines `s ↦ z + s u` (`*_line`) and the derivatives at `s = 0`;
* the structure equations, as polynomial identities:
  `dtF u v = dtF v u` (`d(dt) = 0`),
  `2t τ_l(v)(w) = (dt∧τ_l)(v,w) − (τ_m∧τ_n)(v,w)` (`dσ_l = −σ_m∧σ_n`),
  `t ∂_u P = dt(u) P + P [τ(u)]_×` (`dR = R [σ]_×`);
* `fderiv` of a differentiable function equals its derivative along the line (`fderiv_eq_of_line`).
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD6Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- Real coordinate `Re z₁`. -/
def x0 (z : C2) : ℝ := z.1.re
/-- Real coordinate `Im z₁`. -/
def x1 (z : C2) : ℝ := z.1.im
/-- Real coordinate `Re z₂`. -/
def x2 (z : C2) : ℝ := z.2.re
/-- Real coordinate `Im z₂`. -/
def x3 (z : C2) : ℝ := z.2.im

@[fun_prop] lemma differentiable_x0 : Differentiable ℝ x0 :=
  (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).differentiable
@[fun_prop] lemma differentiable_x1 : Differentiable ℝ x1 :=
  (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).differentiable
@[fun_prop] lemma differentiable_x2 : Differentiable ℝ x2 :=
  (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).differentiable
@[fun_prop] lemma differentiable_x3 : Differentiable ℝ x3 :=
  (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).differentiable

lemma x0_eq (z : C2) : z.1.re = x0 z := rfl
lemma x1_eq (z : C2) : z.1.im = x1 z := rfl
lemma x2_eq (z : C2) : z.2.re = x2 z := rfl
lemma x3_eq (z : C2) : z.2.im = x3 z := rfl

/-- `τ_l(z)(w) = t·σ_l(z)(w)`: `τ₁ = −2 Im(z₁w₂ − z₂w₁)`, `τ₂ = 2 Re(z₁w₂ − z₂w₁)`,
`τ₃ = −2 Im(z̄₁w₁ + z̄₂w₂)`. -/
noncomputable def tau (l : Fin 3) (z w : C2) : ℝ :=
  ![-2 * (z.1 * w.2 - z.2 * w.1).im, 2 * (z.1 * w.2 - z.2 * w.1).re,
    -2 * (conj z.1 * w.1 + conj z.2 * w.2).im] l

/-- `t·R(z)`, the polynomial matrix of `Rz`. -/
noncomputable def Pm (z : C2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(z.1 ^ 2 - z.2 ^ 2).re, (z.1 ^ 2 - z.2 ^ 2).im, 2 * (z.1 * conj z.2).re;
    -(z.1 ^ 2 + z.2 ^ 2).im, (z.1 ^ 2 + z.2 ^ 2).re, -2 * (z.1 * conj z.2).im;
    -2 * (z.1 * z.2).re, -2 * (z.1 * z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

/-- The derivative of `Pm` at `z` in the direction `u` (polarization of the quadratic map). -/
noncomputable def DPm (z u : C2) (j l : Fin 3) : ℝ := Pm (z + u) j l - Pm z j l - Pm u j l

lemma Pm_00 (z : C2) : Pm z 0 0 = (z.1 ^ 2 - z.2 ^ 2).re := rfl
lemma Pm_01 (z : C2) : Pm z 0 1 = (z.1 ^ 2 - z.2 ^ 2).im := rfl
lemma Pm_02 (z : C2) : Pm z 0 2 = 2 * (z.1 * conj z.2).re := rfl
lemma Pm_10 (z : C2) : Pm z 1 0 = -(z.1 ^ 2 + z.2 ^ 2).im := rfl
lemma Pm_11 (z : C2) : Pm z 1 1 = (z.1 ^ 2 + z.2 ^ 2).re := rfl
lemma Pm_12 (z : C2) : Pm z 1 2 = -2 * (z.1 * conj z.2).im := rfl
lemma Pm_20 (z : C2) : Pm z 2 0 = -2 * (z.1 * z.2).re := rfl
lemma Pm_21 (z : C2) : Pm z 2 1 = -2 * (z.1 * z.2).im := rfl
lemma Pm_22 (z : C2) : Pm z 2 2 = Complex.normSq z.1 - Complex.normSq z.2 := rfl

lemma Rz_apply (z : C2) (j l : Fin 3) : Rz z j l = (sqNorm z)⁻¹ * Pm z j l := rfl

lemma sigma1_eq (z w : C2) : sigma1 z w = tau 0 z w / sqNorm z := rfl
lemma sigma2_eq (z w : C2) : sigma2 z w = tau 1 z w / sqNorm z := rfl
lemma sigma3_eq (z w : C2) : sigma3 z w = tau 2 z w / sqNorm z := rfl

/-! ### Values along lines -/

lemma sqNorm_line (z u : C2) (s : ℝ) :
    sqNorm (z + s • u) = sqNorm z + s * dtF z u + s ^ 2 * sqNorm u := by
  simp only [sqNorm, dtF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
  ring

lemma dtF_line (z u w : C2) (s : ℝ) : dtF (z + s • u) w = dtF z w + s * dtF u w := by
  simp only [dtF, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, map_add, map_mul,
    Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.conj_ofReal]
  ring

lemma tau_line (l : Fin 3) (z u w : C2) (s : ℝ) :
    tau l (z + s • u) w = tau l z w + s * tau l u w := by
  fin_cases l <;>
  simp only [tau, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    map_add, map_mul, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.conj_ofReal] <;>
  ring

lemma Pm_line (z u : C2) (s : ℝ) (j l : Fin 3) :
    Pm (z + s • u) j l = Pm z j l + s * DPm z u j l + s ^ 2 * Pm u j l := by
  unfold DPm
  fin_cases j <;> fin_cases l <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im,
    map_add, map_mul, Complex.real_smul, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.conj_ofReal] <;>
  ring

/-! ### Structure equations -/

lemma dtF_comm (u v : C2) : dtF u v = dtF v u := by
  simp only [dtF, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- `dσ_l = −σ_m∧σ_n` in polynomial form: `2t τ_l(v)(w) = (dt∧τ_l)(v, w) − (τ_m∧τ_n)(v, w)`. -/
lemma tau_struct (l : Fin 3) (z v w : C2) :
    2 * sqNorm z * tau l v w = dtF z v * tau l z w - dtF z w * tau l z v -
      (tau (l + 1) z v * tau (l + 2) z w - tau (l + 1) z w * tau (l + 2) z v) := by
  fin_cases l <;>
  simp only [tau, sqNorm, dtF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im] <;>
  ring

/-- `dR = R[σ]_×` in polynomial form, column 0: `t ∂_u P_{j0} = dt(u) P_{j0} + P_{j1} τ₃(u) − P_{j2} τ₂(u)`. -/
lemma Pm_struct0 (z u : C2) (j : Fin 3) :
    sqNorm z * DPm z u j 0 = dtF z u * Pm z j 0 + Pm z j 1 * tau 2 z u - Pm z j 2 * tau 1 z u := by
  unfold DPm
  fin_cases j <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, tau, sqNorm, dtF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, 
    Prod.fst_add, Prod.snd_add, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] <;>
  ring

/-- Column 1: `t ∂_u P_{j1} = dt(u) P_{j1} − P_{j0} τ₃(u) + P_{j2} τ₁(u)`. -/
lemma Pm_struct1 (z u : C2) (j : Fin 3) :
    sqNorm z * DPm z u j 1 = dtF z u * Pm z j 1 - Pm z j 0 * tau 2 z u + Pm z j 2 * tau 0 z u := by
  unfold DPm
  fin_cases j <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, tau, sqNorm, dtF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, 
    Prod.fst_add, Prod.snd_add, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] <;>
  ring

/-- Column 2: `t ∂_u P_{j2} = dt(u) P_{j2} + P_{j0} τ₂(u) − P_{j1} τ₁(u)`. -/
lemma Pm_struct2 (z u : C2) (j : Fin 3) :
    sqNorm z * DPm z u j 2 = dtF z u * Pm z j 2 + Pm z j 0 * tau 1 z u - Pm z j 1 * tau 0 z u := by
  unfold DPm
  fin_cases j <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, tau, sqNorm, dtF, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, 
    Prod.fst_add, Prod.snd_add, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] <;>
  ring

/-! ### Derivatives along lines -/

lemma hasDerivAt_quad (a b c : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b + s ^ 2 * c) b 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
  have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 * c) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const c
  convert (h1.const_add a).add h2 using 1 <;> first | (funext s; simp) | simp

lemma hasDerivAt_lin (a b : ℝ) : HasDerivAt (fun s : ℝ ↦ a + s * b) b 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s * b) b 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const b
  exact h1.const_add a

lemma hasDerivAt_sqNorm_line (z u : C2) :
    HasDerivAt (fun s : ℝ ↦ sqNorm (z + s • u)) (dtF z u) 0 := by
  simp only [sqNorm_line]
  exact hasDerivAt_quad _ _ _

lemma hasDerivAt_dtF_line (z u w : C2) :
    HasDerivAt (fun s : ℝ ↦ dtF (z + s • u) w) (dtF u w) 0 := by
  simp only [dtF_line]
  exact hasDerivAt_lin _ _

lemma hasDerivAt_tau_line (l : Fin 3) (z u w : C2) :
    HasDerivAt (fun s : ℝ ↦ tau l (z + s • u) w) (tau l u w) 0 := by
  simp only [tau_line]
  exact hasDerivAt_lin _ _

lemma hasDerivAt_Pm_line (z u : C2) (j l : Fin 3) :
    HasDerivAt (fun s : ℝ ↦ Pm (z + s • u) j l) (DPm z u j l) 0 := by
  simp only [Pm_line]
  exact hasDerivAt_quad _ _ _

/-- A coefficient function of `t` composed with `t = |z|²`, along a line. -/
lemma hasDerivAt_comp_line {G : ℝ → ℝ} {G' : ℝ} (z u : C2) (hG : HasDerivAt G G' (sqNorm z)) :
    HasDerivAt (fun s : ℝ ↦ G (sqNorm (z + s • u))) (G' * dtF z u) 0 := by
  have h0 : sqNorm z = sqNorm (z + (0 : ℝ) • u) := by rw [zero_smul, add_zero]
  exact hG.comp_of_eq 0 (hasDerivAt_sqNorm_line z u) h0

/-- `fderiv` in a direction equals the derivative along the line, for a differentiable function. -/
lemma fderiv_eq_of_line {f : C2 → ℝ} {z u : C2} {d : ℝ} (hf : DifferentiableAt ℝ f z)
    (h : HasDerivAt (fun s : ℝ ↦ f (z + s • u)) d 0) : fderiv ℝ f z u = d := by
  have hl : HasDerivAt (fun s : ℝ ↦ z + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z
  have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • u) := by simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 hl).unique h

/-! ### Differentiability in `z` -/

lemma differentiableAt_sqNorm (z : C2) : DifferentiableAt ℝ sqNorm z := by
  have : sqNorm = fun z ↦ x0 z * x0 z + x1 z * x1 z + (x2 z * x2 z + x3 z * x3 z) := by
    funext z; simp only [sqNorm, Complex.normSq_apply, x0, x1, x2, x3]
  rw [this]; fun_prop

lemma differentiableAt_dtF (z w : C2) : DifferentiableAt ℝ (fun z' ↦ dtF z' w) z := by
  have : (fun z' ↦ dtF z' w) = fun z ↦ 2 * (x0 z * w.1.re + x1 z * w.1.im +
      (x2 z * w.2.re + x3 z * w.2.im)) := by
    funext z; simp only [dtF, x0, x1, x2, x3, Complex.add_re, Complex.mul_re, Complex.conj_re,
      Complex.conj_im]; ring
  rw [this]; fun_prop

lemma differentiableAt_tau (l : Fin 3) (z w : C2) : DifferentiableAt ℝ (fun z' ↦ tau l z' w) z := by
  fin_cases l <;>
  simp only [tau, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, x0_eq, x1_eq, x2_eq, x3_eq] <;>
  fun_prop

lemma differentiableAt_Pm (j l : Fin 3) (z : C2) : DifferentiableAt ℝ (fun z' ↦ Pm z' j l) z := by
  fin_cases j <;> fin_cases l <;>
  simp only [Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Complex.normSq_apply, pow_two,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im,
    x0_eq, x1_eq, x2_eq, x3_eq] <;>
  fun_prop

end EinsteinSmallDiameter.AHClassical.ModelD6Aux1
