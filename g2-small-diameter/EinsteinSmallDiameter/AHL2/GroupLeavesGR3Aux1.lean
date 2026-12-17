import EinsteinSmallDiameter.AHL2.Defs

/-!
# Auxiliary lemmas for lemma GR3 (`euler_point`)
-/

namespace EinsteinSmallDiameter.AHL2.GroupLeavesGR3Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

lemma expI (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma Ls2_eq (s : ℝ) (z : C2) :
    Ls 2 s z = (Complex.exp ((s / 2 : ℝ) * Complex.I) * z.1,
      Complex.exp ((-(s / 2) : ℝ) * Complex.I) * z.2) := by
  rw [expI, expI, Real.cos_neg, Real.sin_neg]
  simp only [Ls, Xgen]
  ext <;> simp <;> push_cast <;> ring

lemma Ls1_eq (s : ℝ) (z : C2) :
    Ls 1 s z = ((Real.cos (s / 2) : ℂ) * z.1 + (Real.sin (s / 2) : ℂ) * z.2,
      (Real.cos (s / 2) : ℂ) * z.2 - (Real.sin (s / 2) : ℂ) * z.1) := by
  simp only [Ls, Xgen]
  ext <;> simp <;> ring

theorem euler {z : C2} (hz : 0 < sqNorm z) :
    ∃ s₁ s₂ s₃ : ℝ, Ls 2 s₁ (Ls 1 s₂ (Ls 2 s₃ (zSlice (sqNorm z)))) = z := by
  set a : ℝ := Real.sqrt (sqNorm z) with ha
  have ha0 : 0 < a := Real.sqrt_pos.mpr hz
  have hsq : a ^ 2 = Complex.normSq z.1 + Complex.normSq z.2 := Real.sq_sqrt hz.le
  have n1 : ‖z.1‖ ^ 2 = Complex.normSq z.1 := by rw [Complex.normSq_eq_norm_sq]
  have n2 : ‖z.2‖ ^ 2 = Complex.normSq z.2 := by rw [Complex.normSq_eq_norm_sq]
  have hx0 : 0 ≤ ‖z.1‖ / a := div_nonneg (norm_nonneg _) ha0.le
  have hx1 : ‖z.1‖ / a ≤ 1 := by
    rw [div_le_one ha0]
    apply le_of_sq_le_sq _ ha0.le
    rw [hsq, n1]; nlinarith [Complex.normSq_nonneg z.2]
  set φ₁ := Complex.arg z.1
  set φ₂ := Complex.arg (-z.2)
  refine ⟨φ₁ - φ₂, 2 * Real.arccos (‖z.1‖ / a), φ₁ + φ₂, ?_⟩
  have hc : Real.cos (2 * Real.arccos (‖z.1‖ / a) / 2) = ‖z.1‖ / a := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.cos_arccos (by linarith) hx1]
  have hs : Real.sin (2 * Real.arccos (‖z.1‖ / a) / 2) = ‖z.2‖ / a := by
    rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sin_arccos]
    rw [Real.sqrt_eq_iff_mul_self_eq (by rw [sub_nonneg]; nlinarith) (div_nonneg (norm_nonneg _) ha0.le)]
    field_simp
    rw [hsq, ← n1, ← n2]; ring
  have e1 := Complex.norm_mul_exp_arg_mul_I z.1
  have e2 := Complex.norm_mul_exp_arg_mul_I (-z.2)
  rw [norm_neg] at e2
  rw [Ls2_eq, Ls1_eq, Ls2_eq, hc, hs]
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hz0 : zSlice (sqNorm z) = ((a : ℂ), 0) := rfl
  rw [hz0]
  have hq1 : ((‖z.1‖ / a : ℝ) : ℂ) * a = ‖z.1‖ := by
    push_cast; exact div_mul_cancel₀ _ ha'
  have hq2 : ((‖z.2‖ / a : ℝ) : ℂ) * a = ‖z.2‖ := by
    push_cast; exact div_mul_cancel₀ _ ha'
  have X1 : Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) * Complex.exp (((φ₁ + φ₂) / 2 : ℝ) * Complex.I)
      = Complex.exp (φ₁ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have X2 : Complex.exp ((-((φ₁ - φ₂) / 2) : ℝ) * Complex.I) * Complex.exp (((φ₁ + φ₂) / 2 : ℝ) * Complex.I)
      = Complex.exp (φ₂ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  ext
  · simp only [mul_zero, add_zero, sub_zero, zero_sub]
    linear_combination (Complex.exp (((φ₁ - φ₂) / 2 : ℝ) * Complex.I) *
      Complex.exp (((φ₁ + φ₂) / 2 : ℝ) * Complex.I)) * hq1 + (‖z.1‖ : ℂ) * X1 + e1
  · simp only [mul_zero, add_zero, sub_zero, zero_sub]
    linear_combination (-(Complex.exp ((-((φ₁ - φ₂) / 2) : ℝ) * Complex.I) *
      Complex.exp (((φ₁ + φ₂) / 2 : ℝ) * Complex.I))) * hq2 - (‖z.2‖ : ℂ) * X2 - e2

end EinsteinSmallDiameter.AHL2.GroupLeavesGR3Aux1
