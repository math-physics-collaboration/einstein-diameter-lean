import EinsteinSmallDiameter.AHClassical.ModelD6Aux1

/-!
# Part D5-1: the one-form `ξ̃_j^♭` as a sum of products, and its derivative along lines

`ξ̃_j^♭(z)(w) = g(Xgen j z, w) = ∑_l H_l(t) P_{jl}(z) τ_l(z)(w)` with `H_l = −a_l²/t²` (`a_l² = a², b², c²`),
because `τ_l(z)(Xgen j z) = −P_{jl}(z)` and `dt(Xgen j z) = 0` (polynomial identities, the content of lemma D2).
Its derivative along `s ↦ z + s u` is `Dxi` (product rule, lemma C2 for `a², b², c²`).
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD5Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelD6Aux1

/-- `τ_l(z)(Xgen j z) = −P_{jl}(z)` (`σ_l(Xgen j) = −R_jl`, polynomial form). -/
lemma tau_Xgen (l j : Fin 3) (z : C2) : tau l z (Xgen j z) = -Pm z j l := by
  fin_cases j <;> fin_cases l <;>
  simp [tau, Xgen, Pm_00, Pm_01, Pm_02, Pm_10, Pm_11, Pm_12, Pm_20, Pm_21, Pm_22,
    Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
  ring

/-- `dt(Xgen j z) = 0`. -/
lemma dtF_Xgen (j : Fin 3) (z : C2) : dtF z (Xgen j z) = 0 := by
  fin_cases j <;>
  simp [dtF, Xgen, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
  ring

/-- The squares `a², b², c²` as functions of `t`. -/
noncomputable def asq (l : Fin 3) : ℝ → ℝ := ![aSqT, bSqT, cSqT] l

/-- Their derivatives (lemma C2). -/
noncomputable def asqd (l : Fin 3) (t : ℝ) : ℝ :=
  ![-(abT t / (t * bcT t)) * (bSqT t - 2 * bcT t + cSqT t - aSqT t),
    -(bSqT t / (t * caT t)) * (cSqT t - 2 * caT t + aSqT t - bSqT t),
    -(bcT t / (t * abT t)) * (aSqT t - 2 * abT t + bSqT t - cSqT t)] l

/-- `H_l(t) = −a_l²(t)/t²`. -/
noncomputable def H (l : Fin 3) (t : ℝ) : ℝ := -asq l t / t ^ 2

/-- The derivative of `H_l`. -/
noncomputable def Hd (l : Fin 3) (t : ℝ) : ℝ := -asqd l t / t ^ 2 + 2 * asq l t / t ^ 3

/-- The derivative of `ξ̃_j^♭(·)(w)` at `z` in the direction `u`. -/
noncomputable def Dxi (j : Fin 3) (z u w : C2) : ℝ :=
  ∑ l, (Hd l (sqNorm z) * dtF z u * Pm z j l * tau l z w +
    H l (sqNorm z) * DPm z u j l * tau l z w + H l (sqNorm z) * Pm z j l * tau l u w)

lemma hasDerivAt_asq {t : ℝ} (ht : Real.pi < t) (l : Fin 3) : HasDerivAt (asq l) (asqd l t) t := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := CoeffLeaves.hasDerivAt_coeffs ht
  fin_cases l <;>
  simp only [asq, asqd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
  assumption

lemma hasDerivAt_H {t : ℝ} (ht : Real.pi < t) (l : Fin 3) : HasDerivAt (H l) (Hd l t) t := by
  have ht0 : t ≠ 0 := (lt_trans Real.pi_pos ht).ne'
  have h := ((hasDerivAt_asq ht l).neg).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht0)
  refine h.congr_deriv ?_
  unfold Hd; simp only [Pi.neg_apply]
  field_simp
  ring

lemma xiFlatT_repr (j : Fin 3) (z w : C2) :
    xiFlatT j z w = ∑ l, H l (sqNorm z) * Pm z j l * tau l z w := by
  simp only [xiFlatT, gT, classicalMetric, sigma1_eq, sigma2_eq, sigma3_eq, dtF_Xgen]
  rw [tau_Xgen 0, tau_Xgen 1, tau_Xgen 2]
  simp only [Fin.sum_univ_three, H, asq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, aSqT, bSqT, cSqT]
  ring

lemma hasDerivAt_xi_line {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (u w : C2) :
    HasDerivAt (fun s : ℝ ↦ xiFlatT j (z + s • u) w) (Dxi j z u w) 0 := by
  have hf : (fun s : ℝ ↦ xiFlatT j (z + s • u) w) = fun s ↦
      ∑ l, H l (sqNorm (z + s • u)) * Pm (z + s • u) j l * tau l (z + s • u) w := by
    funext s; exact xiFlatT_repr j _ w
  rw [hf]
  unfold Dxi
  apply HasDerivAt.fun_sum; intro l _
  have h := ((hasDerivAt_comp_line z u (hasDerivAt_H hz l)).mul
    (hasDerivAt_Pm_line z u j l)).mul (hasDerivAt_tau_line l z u w)
  simp only [Pi.mul_apply, zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  ring

lemma differentiableAt_xi {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (w : C2) :
    DifferentiableAt ℝ (fun z' ↦ xiFlatT j z' w) z := by
  have hf : (fun z' ↦ xiFlatT j z' w) = fun z' ↦ ∑ l, H l (sqNorm z') * Pm z' j l * tau l z' w := by
    funext z'; exact xiFlatT_repr j z' w
  rw [hf]
  apply DifferentiableAt.fun_sum; intro l _
  have hH : DifferentiableAt ℝ (fun z' ↦ H l (sqNorm z')) z :=
    (hasDerivAt_H hz l).differentiableAt.comp z (differentiableAt_sqNorm z)
  exact (hH.mul (differentiableAt_Pm j l z)).mul (differentiableAt_tau l z w)

/-- `dξ̃_j^♭(v, w)` in terms of the line derivatives. -/
lemma dxiT_eq_Dxi {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (v w : C2) :
    dxiT j z v w = Dxi j z v w - Dxi j z w v := by
  unfold dxiT
  rw [fderiv_eq_of_line (differentiableAt_xi hz j w) (hasDerivAt_xi_line hz j v w),
    fderiv_eq_of_line (differentiableAt_xi hz j v) (hasDerivAt_xi_line hz j w v)]

end EinsteinSmallDiameter.AHClassical.ModelD5Aux1
