import EinsteinSmallDiameter.AHClassical.ModelD10Aux2

/-!
# Lemma D11 (`triple_close`)

* `WTN_eq`: the Taub–NUT triple is the explicit triple with the Taub–NUT coefficients,
  `W_j^TN = ∑_m R_jm ω̃⁰_m`; proved from the two polynomial identities
  `P_id`, `Q_id` (`t·dx_k∧dx_l = ∑_m ρ_jm Y_m`, `−t·N₃∧dx_j = ∑_m ρ_jm Z_m`, `ρ = tR`).
* `WT_sub`: `W̃_j − W_j^TN = ∑ cf_i(t)·(explicit polynomially bounded terms)`, `i ∈ {1, 3, 4, 5}`.
* `triple_close'`: the statement of lemma D11.
-/

open scoped ContDiff ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD11Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel Set ModelD10Aux1 ModelD10Aux2 CoeffLeaves

/-- The body two-forms with arbitrary coefficient values `ab, bc, b², ca` at `t`. -/
noncomputable def omegaGen (ab bc b2 ca t : ℝ) (l : Fin 3) (z v w : C2) : ℝ :=
  ![-(ab / t) * wedge11 (dtF z) (sigma1 z) v w - bc * wedge11 (sigma2 z) (sigma3 z) v w,
    -(b2 / t) * wedge11 (dtF z) (sigma2 z) v w - ca * wedge11 (sigma3 z) (sigma1 z) v w,
    -(bc / t) * wedge11 (dtF z) (sigma3 z) v w - ab * wedge11 (sigma1 z) (sigma2 z) v w] l

/-- Numerators of the `σ_l`: `σ_l = N_l / t`. -/
noncomputable def N1 (z x : C2) : ℝ := -2 * (z.1 * x.2 - z.2 * x.1).im
noncomputable def N2 (z x : C2) : ℝ := 2 * (z.1 * x.2 - z.2 * x.1).re
noncomputable def N3 (z x : C2) : ℝ := -2 * (conj z.1 * x.1 + conj z.2 * x.2).im

/-- `ρ = t R`. -/
noncomputable def rho (z : C2) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(z.1 ^ 2 - z.2 ^ 2).re, (z.1 ^ 2 - z.2 ^ 2).im, 2 * (z.1 * conj z.2).re;
    -(z.1 ^ 2 + z.2 ^ 2).im, (z.1 ^ 2 + z.2 ^ 2).re, -2 * (z.1 * conj z.2).im;
    -2 * (z.1 * z.2).re, -2 * (z.1 * z.2).im, Complex.normSq z.1 - Complex.normSq z.2]

theorem Rz_eq (z : C2) (j m : Fin 3) : Rz z j m = (sqNorm z)⁻¹ * rho z j m := rfl

theorem P_id (z v w : C2) (j : Fin 3) :
    sqNorm z * wedge11 (dx (j + 1) z) (dx (j + 2) z) v w =
      rho z j 0 * wedge11 (dtF z) (N1 z) v w + rho z j 1 * wedge11 (dtF z) (N2 z) v w +
        rho z j 2 * wedge11 (N1 z) (N2 z) v w := by
  fin_cases j <;>
  simp [wedge11, rho, N1, N2, dtF, AHEndAux.dx_zero, AHEndAux.dx_one, AHEndAux.dx_two,
    AHEndAux.sqNorm_eq, sq, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

theorem Q_id (z v w : C2) (j : Fin 3) :
    -sqNorm z * wedge11 (N3 z) (dx j z) v w =
      rho z j 0 * wedge11 (N2 z) (N3 z) v w + rho z j 1 * wedge11 (N3 z) (N1 z) v w +
        rho z j 2 * wedge11 (dtF z) (N3 z) v w := by
  fin_cases j <;>
  simp [wedge11, rho, N1, N2, N3, dtF, AHEndAux.dx_zero, AHEndAux.dx_one, AHEndAux.dx_two,
    AHEndAux.sqNorm_eq, sq, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

theorem L1_id (z v w : C2) (j : Fin 3) (ht : sqNorm z ≠ 0) :
    sqNorm z ^ 2 * WTN j z v w = -2 * sqNorm z * wedge11 (N3 z) (dx j z) v w -
      sqNorm z * (sqNorm z - 2) * wedge11 (dx (j + 1) z) (dx (j + 2) z) v w := by
  have hth : ∀ x, theta z x = -2 * (N3 z x / sqNorm z) := fun x => by
    rw [theta_eq]; rfl
  simp only [WTN, wedge11, hth, Vfun]
  field_simp
  ring

theorem L2_id (z v w : C2) (j : Fin 3) (ht : sqNorm z ≠ 0) :
    sqNorm z ^ 2 * ∑ m, Rz z j m *
        omegaGen (sqNorm z * (sqNorm z - 2)) (-2 * sqNorm z) (sqNorm z * (sqNorm z - 2))
          (-2 * sqNorm z) (sqNorm z) m z v w =
      rho z j 0 * (-(sqNorm z - 2) * wedge11 (dtF z) (N1 z) v w + 2 * wedge11 (N2 z) (N3 z) v w) +
      rho z j 1 * (-(sqNorm z - 2) * wedge11 (dtF z) (N2 z) v w + 2 * wedge11 (N3 z) (N1 z) v w) +
      rho z j 2 * (2 * wedge11 (dtF z) (N3 z) v w - (sqNorm z - 2) * wedge11 (N1 z) (N2 z) v w) := by
  have h1 : ∀ x, sigma1 z x = N1 z x / sqNorm z := fun x => rfl
  have h2 : ∀ x, sigma2 z x = N2 z x / sqNorm z := fun x => rfl
  have h3 : ∀ x, sigma3 z x = N3 z x / sqNorm z := fun x => rfl
  simp only [Fin.sum_univ_three, Rz_eq, omegaGen, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, wedge11, h1, h2, h3]
  field_simp
  ring

/-- **The Taub–NUT triple in the explicit form.** -/
theorem WTN_eq (z v w : C2) (j : Fin 3) (ht : sqNorm z ≠ 0) :
    WTN j z v w = ∑ m, Rz z j m *
        omegaGen (sqNorm z * (sqNorm z - 2)) (-2 * sqNorm z) (sqNorm z * (sqNorm z - 2))
          (-2 * sqNorm z) (sqNorm z) m z v w := by
  refine mul_left_cancel₀ (pow_ne_zero 2 ht) ?_
  linear_combination L1_id z v w j ht - L2_id z v w j ht - (sqNorm z - 2) * P_id z v w j +
    2 * Q_id z v w j

/-- `W̃_j − W_j^TN` as a sum of coefficient differences times explicit terms. -/
theorem WT_sub (z v w : C2) (j : Fin 3) (ht : sqNorm z ≠ 0) :
    WT j z v w - WTN j z v w =
      cf 3 (sqNorm z) * (Rz z j 0 * (-wedge11 (dtF z) (sigma1 z) v w / sqNorm z) +
        Rz z j 2 * (-wedge11 (sigma1 z) (sigma2 z) v w)) +
      cf 4 (sqNorm z) * (Rz z j 0 * (-wedge11 (sigma2 z) (sigma3 z) v w) +
        Rz z j 2 * (-wedge11 (dtF z) (sigma3 z) v w / sqNorm z)) +
      cf 1 (sqNorm z) * (Rz z j 1 * (-wedge11 (dtF z) (sigma2 z) v w / sqNorm z)) +
      cf 5 (sqNorm z) * (Rz z j 1 * (-wedge11 (sigma3 z) (sigma1 z) v w)) := by
  rw [WTN_eq z v w j ht]
  have e3 : cf 3 (sqNorm z) = abT (sqNorm z) - sqNorm z * (sqNorm z - 2) := rfl
  have e4 : cf 4 (sqNorm z) = bcT (sqNorm z) - -2 * sqNorm z := rfl
  have e1 : cf 1 (sqNorm z) = bSqT (sqNorm z) - sqNorm z * (sqNorm z - 2) := rfl
  have e5 : cf 5 (sqNorm z) = caT (sqNorm z) - -2 * sqNorm z := rfl
  rw [e3, e4, e1, e5]
  simp only [WT, omegaT, omegaGen, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

theorem wb_wedge {f g : C2 → C2 → ℝ} (hf : ∀ x, WB (fun _ => 1) (fun z => f z x))
    (hg : ∀ x, WB (fun _ => 1) (fun z => g z x)) (v w : C2) :
    WB (fun _ => 1) (fun z => wedge11 (f z) (g z) v w) :=
  ((hf v).mul1 (hg w)).sub1 ((hf w).mul1 (hg v))

/-- **Lemma D11.** -/
theorem triple_close' (n : ℕ) :
    ∃ C : ℝ, ∀ (j : Fin 3) (z : C2), 4 < sqNorm z →
      ‖iteratedFDeriv ℝ n (fun z ↦ WTmat j z - WTNmat j z) z‖ ≤ C * Real.exp (-(1 / 2) * sqNorm z) := by
  have hj : ∀ j : Fin 3, ∃ C : ℝ, ∀ z : C2, 4 < sqNorm z →
      ‖iteratedFDeriv ℝ n (fun z ↦ WTmat j z - WTNmat j z) z‖ ≤
        C * Real.exp (-(1 / 2) * sqNorm z) := fun j => by
    apply WB.final
    have hsc : ∀ a b : Fin 4, WB (fun t => Real.exp (-t))
        (fun z => WT j z (basis a) (basis b) - WTN j z (basis a) (basis b)) := fun a b => by
      have w1 := wb_wedge (f := dtF) (g := sigma1) wb_dtF wb_s1 (basis a) (basis b)
      have w2 := wb_wedge (f := dtF) (g := sigma2) wb_dtF wb_s2 (basis a) (basis b)
      have w3 := wb_wedge (f := dtF) (g := sigma3) wb_dtF wb_s3 (basis a) (basis b)
      have w12 := wb_wedge (f := sigma1) (g := sigma2) wb_s1 wb_s2 (basis a) (basis b)
      have w23 := wb_wedge (f := sigma2) (g := sigma3) wb_s2 wb_s3 (basis a) (basis b)
      have w31 := wb_wedge (f := sigma3) (g := sigma1) wb_s3 wb_s1 (basis a) (basis b)
      have h := ((((wb_cf 3).mul_poly exp_nonneg'
          (((wb_Rz j 0).mul1 (WB.div1 (WB.neg1 w1))).add1 ((wb_Rz j 2).mul1 (WB.neg1 w12)))).add exp_nonneg'
        ((wb_cf 4).mul_poly exp_nonneg'
          (((wb_Rz j 0).mul1 (WB.neg1 w23)).add1 ((wb_Rz j 2).mul1 (WB.div1 (WB.neg1 w3)))))).add exp_nonneg'
        ((wb_cf 1).mul_poly exp_nonneg' ((wb_Rz j 1).mul1 (WB.div1 (WB.neg1 w2))))).add exp_nonneg'
        ((wb_cf 5).mul_poly exp_nonneg' ((wb_Rz j 1).mul1 (WB.neg1 w31)))
      refine h.congr fun z hz => ?_
      have : 4 < sqNorm z := hz
      exact (WT_sub z (basis a) (basis b) j (by linarith)).symm
    have h := WB.sum exp_nonneg' Finset.univ fun a _ => WB.sum exp_nonneg' Finset.univ fun b _ =>
      (hsc a b).smul_const exp_nonneg' (Pi.single a (Pi.single b (1 : ℝ)) : Fin 4 → Fin 4 → ℝ)
    refine h.congr fun z _ => ?_
    exact (mat_decomp (WTmat j z - WTNmat j z)).symm
  choose C hC using hj
  refine ⟨max (C 0) (max (C 1) (C 2)), fun j z hz => (hC j z hz).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  fin_cases j
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

end EinsteinSmallDiameter.AHClassical.ModelD11Aux1
