import EinsteinSmallDiameter.AHClassical.ModelD6Aux1

/-!
# Part 2: the explicit triple `W̃_j` as a sum of products, and its derivative along lines

`W̃_j(z)(v, w) = ∑_l ∑_i G_{li}(t) P_{jl}(z) q_{li}(z)(v, w)` with `t = |z|²`, `P = t R`,
`G_{l0} = −(coefficient of dt∧σ_l)/t³`, `G_{l1} = −(coefficient of σ_m∧σ_n)/t³` and the polynomial two-forms
`q_{l0} = dt∧τ_l`, `q_{l1} = τ_m∧τ_n` (`τ = tσ`). Its derivative along `s ↦ z + s u` is `DW` (product rule,
lemma C2 for the coefficients); `W̃_j(·)(v, w)` is differentiable at every `z` with `|z|² > π`.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD6Aux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel EinsteinSmallDiameter.AHClassical.ModelD6Aux1

/-- The coefficient functions of the body forms: `ω̃_l = −(cf l 0/t) dt∧σ_l − cf l 1 σ_m∧σ_n`. -/
noncomputable def cf (l : Fin 3) (i : Fin 2) : ℝ → ℝ := ![![abT, bcT], ![bSqT, caT], ![bcT, abT]] l i

/-- Their derivatives (lemma C2). -/
noncomputable def cfd (l : Fin 3) (i : Fin 2) (t : ℝ) : ℝ :=
  ![![-(bcT t - abT t - bSqT t) / t, -(abT t - bSqT t - bcT t) / t],
    ![-(bSqT t / (t * caT t)) * (cSqT t - 2 * caT t + aSqT t - bSqT t), -(bSqT t - bcT t - abT t) / t],
    ![-(abT t - bSqT t - bcT t) / t, -(bcT t - abT t - bSqT t) / t]] l i

/-- `G_{li}(t) = −cf_{li}(t)/t³`. -/
noncomputable def G (l : Fin 3) (i : Fin 2) (t : ℝ) : ℝ := -cf l i t / t ^ 3

/-- The derivative of `G_{li}`. -/
noncomputable def Gd (l : Fin 3) (i : Fin 2) (t : ℝ) : ℝ := -cfd l i t / t ^ 3 + 3 * cf l i t / t ^ 4

/-- The polynomial two-forms `dt∧τ_l` (`i = 0`) and `τ_m∧τ_n` (`i = 1`). -/
noncomputable def wq (l : Fin 3) (i : Fin 2) (z v w : C2) : ℝ :=
  ![dtF z v * tau l z w - dtF z w * tau l z v,
    tau (l + 1) z v * tau (l + 2) z w - tau (l + 1) z w * tau (l + 2) z v] i

/-- The derivative of `wq` in `z` in the direction `u`. -/
noncomputable def Dwq (l : Fin 3) (i : Fin 2) (z u v w : C2) : ℝ :=
  ![dtF u v * tau l z w + dtF z v * tau l u w - (dtF u w * tau l z v + dtF z w * tau l u v),
    tau (l + 1) u v * tau (l + 2) z w + tau (l + 1) z v * tau (l + 2) u w -
      (tau (l + 1) u w * tau (l + 2) z v + tau (l + 1) z w * tau (l + 2) u v)] i

/-- The derivative of `W̃_j(·)(v, w)` at `z` in the direction `u`. -/
noncomputable def DW (j : Fin 3) (z u v w : C2) : ℝ :=
  ∑ l, ∑ i, (Gd l i (sqNorm z) * dtF z u * Pm z j l * wq l i z v w +
    G l i (sqNorm z) * DPm z u j l * wq l i z v w + G l i (sqNorm z) * Pm z j l * Dwq l i z u v w)

lemma hasDerivAt_cf {t : ℝ} (ht : Real.pi < t) (l : Fin 3) (i : Fin 2) :
    HasDerivAt (cf l i) (cfd l i t) t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := CoeffLeaves.hasDerivAt_coeffs ht
  fin_cases l <;> fin_cases i <;>
  simp only [cf, cfd, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
  assumption

lemma hasDerivAt_G {t : ℝ} (ht : Real.pi < t) (l : Fin 3) (i : Fin 2) :
    HasDerivAt (G l i) (Gd l i t) t := by
  have ht0 : t ≠ 0 := (lt_trans Real.pi_pos ht).ne'
  have h := ((hasDerivAt_cf ht l i).neg).div (hasDerivAt_pow 3 t) (pow_ne_zero 3 ht0)
  refine h.congr_deriv ?_
  unfold Gd; simp only [Pi.neg_apply]
  field_simp
  ring

lemma WT_repr (j : Fin 3) (z v w : C2) :
    WT j z v w = ∑ l, ∑ i, G l i (sqNorm z) * Pm z j l * wq l i z v w := by
  simp only [WT, omegaT, Rz_apply, wedge11, sigma1_eq, sigma2_eq, sigma3_eq, Fin.sum_univ_three,
    Fin.sum_univ_two, G, cf, wq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceAdd]
  ring

lemma hasDerivAt_wq_line (l : Fin 3) (i : Fin 2) (z u v w : C2) :
    HasDerivAt (fun s : ℝ ↦ wq l i (z + s • u) v w) (Dwq l i z u v w) 0 := by
  fin_cases i
  · have h := ((hasDerivAt_dtF_line z u v).mul (hasDerivAt_tau_line l z u w)).sub
      ((hasDerivAt_dtF_line z u w).mul (hasDerivAt_tau_line l z u v))
    simp only [Pi.mul_apply, zero_smul, add_zero] at h
    simp only [wq, Dwq, Fin.zero_eta, Matrix.cons_val_zero]
    refine h.congr_deriv ?_
    ring
  · have h := ((hasDerivAt_tau_line (l + 1) z u v).mul (hasDerivAt_tau_line (l + 2) z u w)).sub
      ((hasDerivAt_tau_line (l + 1) z u w).mul (hasDerivAt_tau_line (l + 2) z u v))
    simp only [Pi.mul_apply, zero_smul, add_zero] at h
    simp only [wq, Dwq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    refine h.congr_deriv ?_
    ring

lemma hasDerivAt_WT_line {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (u v w : C2) :
    HasDerivAt (fun s : ℝ ↦ WT j (z + s • u) v w) (DW j z u v w) 0 := by
  have hf : (fun s : ℝ ↦ WT j (z + s • u) v w) = fun s ↦
      ∑ l, ∑ i, G l i (sqNorm (z + s • u)) * Pm (z + s • u) j l * wq l i (z + s • u) v w := by
    funext s; exact WT_repr j _ v w
  rw [hf]
  unfold DW
  apply HasDerivAt.fun_sum; intro l _
  apply HasDerivAt.fun_sum; intro i _
  have h := ((hasDerivAt_comp_line z u (hasDerivAt_G hz l i)).mul
    (hasDerivAt_Pm_line z u j l)).mul (hasDerivAt_wq_line l i z u v w)
  simp only [Pi.mul_apply, zero_smul, add_zero] at h
  refine h.congr_deriv ?_
  ring

lemma differentiableAt_wq (l : Fin 3) (i : Fin 2) (z v w : C2) :
    DifferentiableAt ℝ (fun z' ↦ wq l i z' v w) z := by
  fin_cases i
  · simp only [wq, Fin.zero_eta, Matrix.cons_val_zero]
    exact ((differentiableAt_dtF z v).mul (differentiableAt_tau l z w)).sub
      ((differentiableAt_dtF z w).mul (differentiableAt_tau l z v))
  · simp only [wq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact ((differentiableAt_tau (l + 1) z v).mul (differentiableAt_tau (l + 2) z w)).sub
      ((differentiableAt_tau (l + 1) z w).mul (differentiableAt_tau (l + 2) z v))

lemma differentiableAt_WT {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (v w : C2) :
    DifferentiableAt ℝ (fun z' ↦ WT j z' v w) z := by
  have hf : (fun z' ↦ WT j z' v w) = fun z' ↦
      ∑ l, ∑ i, G l i (sqNorm z') * Pm z' j l * wq l i z' v w := by
    funext z'; exact WT_repr j z' v w
  rw [hf]
  apply DifferentiableAt.fun_sum; intro l _
  apply DifferentiableAt.fun_sum; intro i _
  have hG : DifferentiableAt ℝ (fun z' ↦ G l i (sqNorm z')) z :=
    (hasDerivAt_G hz l i).differentiableAt.comp z (differentiableAt_sqNorm z)
  exact (hG.mul (differentiableAt_Pm j l z)).mul (differentiableAt_wq l i z v w)

/-- The exterior derivative of `W̃_j` in terms of the line derivatives `DW`. -/
lemma dWT_eq_DW {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) (u v w : C2) :
    fderiv ℝ (fun z' ↦ WT j z' v w) z u - fderiv ℝ (fun z' ↦ WT j z' u w) z v +
      fderiv ℝ (fun z' ↦ WT j z' u v) z w = DW j z u v w - DW j z v u w + DW j z w u v := by
  rw [fderiv_eq_of_line (differentiableAt_WT hz j v w) (hasDerivAt_WT_line hz j u v w),
    fderiv_eq_of_line (differentiableAt_WT hz j u w) (hasDerivAt_WT_line hz j v u w),
    fderiv_eq_of_line (differentiableAt_WT hz j u v) (hasDerivAt_WT_line hz j w u v)]

end EinsteinSmallDiameter.AHClassical.ModelD6Aux2
