import EinsteinSmallDiameter.AHClassical.ModelD10Aux1
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel

/-!
# Lemma D10 (`metric_close`), part 2: the building blocks and the decomposition of `g − g_TN`

* `cf i t = clCoeff i t − tnCoeff i t` (the seven coefficient differences of lemma C4); `wb_cf`:
  `z ↦ cf i (|z|²)` is in the class `WB e^{−t}` (from C3 and C4 through `WB.comp1`).
* `wb_dtF`, `wb_s1`, `wb_s2`, `wb_s3`, `wb_Rz`: the coordinate one-forms `dt, σ_l` (on a fixed vector) and
  the entries of `R(z)` are polynomially bounded with all derivatives on `{|z|² > 4}`.
* `gTN_eq`: `g_TN = V dt² + t²V(σ₁² + σ₂²) + 4V⁻¹σ₃²` (`t > 2`), hence `gT_sub`:
  `g − g_TN = cf₆ dt² + cf₀ σ₁² + cf₁ σ₂² + cf₂ σ₃²`.
* `metric_close'`: the statement of lemma D10.
-/

open scoped ContDiff ComplexConjugate

namespace EinsteinSmallDiameter.AHClassical.ModelD10Aux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel Set ModelD10Aux1 CoeffLeaves

/-- The coefficient differences `clCoeff i − tnCoeff i` (lemma C4). -/
noncomputable def cf (i : Fin 7) (t : ℝ) : ℝ := clCoeff i t - tnCoeff i t

theorem contDiffOn_cf (i : Fin 7) : ContDiffOn ℝ ∞ (cf i) (Ioi 4) := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := contDiffOn_coeffs
  have hsub : Ioi (4 : ℝ) ⊆ Ioi Real.pi := Ioi_subset_Ioi Real.pi_lt_four.le
  have hne : ∀ t ∈ Ioi (4 : ℝ), t - 2 ≠ 0 := fun t ht => by
    have : (4 : ℝ) < t := ht
    linarith
  have hne0 : ∀ t ∈ Ioi (4 : ℝ), t ≠ 0 := fun t ht => by
    have : (4 : ℝ) < t := ht
    linarith
  have hne2 : ∀ t ∈ Ioi (4 : ℝ), t ^ 2 ≠ 0 := fun t ht => pow_ne_zero 2 (hne0 t ht)
  have hp : ContDiffOn ℝ ∞ (fun t : ℝ => t * (t - 2)) (Ioi 4) := by fun_prop
  have hq : ContDiffOn ℝ ∞ (fun t : ℝ => -2 * t) (Ioi 4) := by fun_prop
  have hr : ContDiffOn ℝ ∞ (fun t : ℝ => 4 * t / (t - 2)) (Ioi 4) :=
    ContDiffOn.div (by fun_prop) (by fun_prop) hne
  have hs : ContDiffOn ℝ ∞ (fun t : ℝ => (t - 2) / t) (Ioi 4) :=
    ContDiffOn.div (by fun_prop) (by fun_prop) hne0
  have hb : ContDiffOn ℝ ∞ (fun t : ℝ => bSqT t / t ^ 2) (Ioi 4) :=
    ContDiffOn.div (h1.mono hsub) (by fun_prop) hne2
  fin_cases i
  · exact (h0.mono hsub).sub hp
  · exact (h1.mono hsub).sub hp
  · exact (h2.mono hsub).sub hr
  · exact (h3.mono hsub).sub hp
  · exact (h4.mono hsub).sub hq
  · exact (h5.mono hsub).sub hq
  · exact hb.sub hs

theorem exp_nonneg' : ∀ t : ℝ, 0 ≤ Real.exp (-t) := fun t => (Real.exp_pos _).le

/-- `z ↦ cf i (|z|²)` is exponentially small with all derivatives (C3, C4). -/
theorem wb_cf (i : Fin 7) : WB (fun t => Real.exp (-t)) (fun z => cf i (sqNorm z)) := by
  refine WB.comp1 exp_nonneg' (contDiffOn_cf i) fun k => ?_
  obtain ⟨C, N, hC⟩ := decay_coeffs i k
  refine ⟨max C 0 * 2 ^ N, N, fun t ht => ?_⟩
  have ht4 : (4 : ℝ) < t := ht
  have h := hC t ht4.le
  have he := Real.exp_pos (-t)
  have h1 : (1 + t) ^ N ≤ 2 ^ N * t ^ N := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) N
  calc |iteratedDeriv k (cf i) t| ≤ C * (1 + t) ^ N * Real.exp (-t) := h
    _ ≤ max C 0 * (1 + t) ^ N * Real.exp (-t) := by
        apply mul_le_mul_of_nonneg_right _ he.le
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 * (2 ^ N * t ^ N) * Real.exp (-t) := by
        apply mul_le_mul_of_nonneg_right _ he.le
        exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
    _ = _ := by ring

theorem WB.neg1 {g : C2 → ℝ} (h : WB (fun _ => 1) g) : WB (fun _ => 1) (fun z => -g z) := h.neg

theorem WB.div1 {g : C2 → ℝ} (h : WB (fun _ => 1) g) :
    WB (fun _ => 1) (fun z => g z / sqNorm z) :=
  (h.mul1 WB.inv).congr fun z _ => (div_eq_mul_inv _ _).symm

/-- Closure tactic for the class `WB 1`. -/
macro "wb1" : tactic => `(tactic|
  repeat
    first
    | apply WB.add1
    | apply WB.sub1
    | apply WB.mul1
    | apply WB.neg1
    | apply WB.div1
    | apply WB.re1
    | apply WB.im1
    | apply WB.re2
    | apply WB.im2
    | apply WB.inv
    | apply WB.tt
    | apply WB.const1)

theorem wb_dtF (v : C2) : WB (fun _ => 1) (fun z => dtF z v) := by
  simp only [dtF, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  wb1

theorem wb_s1 (v : C2) : WB (fun _ => 1) (fun z => sigma1 z v) := by
  simp only [sigma1, Complex.sub_im, Complex.mul_im]
  wb1

theorem wb_s2 (v : C2) : WB (fun _ => 1) (fun z => sigma2 z v) := by
  simp only [sigma2, Complex.sub_re, Complex.mul_re]
  wb1

theorem wb_s3 (v : C2) : WB (fun _ => 1) (fun z => sigma3 z v) := by
  simp only [sigma3, Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  wb1

theorem wb_Rz (j m : Fin 3) : WB (fun _ => 1) (fun z => Rz z j m) := by
  fin_cases j <;> fin_cases m <;>
    simp [Rz, sq, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> wb1

/-- `Σ_j dx_j ⊗ dx_j = dt² + t²(σ₁² + σ₂²)`, in numerators. -/
theorem dx_sum (z v w : C2) :
    ∑ j : Fin 3, dx j z v * dx j z w = dtF z v * dtF z w +
      (-2 * (z.1 * v.2 - z.2 * v.1).im) * (-2 * (z.1 * w.2 - z.2 * w.1).im) +
      (2 * (z.1 * v.2 - z.2 * v.1).re) * (2 * (z.1 * w.2 - z.2 * w.1).re) := by
  simp only [Fin.sum_univ_three, AHEndAux.dx_zero, AHEndAux.dx_one, AHEndAux.dx_two, dtF,
    Complex.add_re, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  ring

theorem theta_eq (z x : C2) : theta z x = -2 * sigma3 z x := by
  simp only [theta, sigma3]; ring

/-- `g_TN = V dt² + t²V(σ₁² + σ₂²) + 4V⁻¹σ₃²` for `t > 2`. -/
theorem gTN_eq (z v w : C2) (hz : 2 < sqNorm z) :
    gTN z v w = (sqNorm z - 2) / sqNorm z * (dtF z v * dtF z w) +
      sqNorm z * (sqNorm z - 2) * (sigma1 z v * sigma1 z w) +
      sqNorm z * (sqNorm z - 2) * (sigma2 z v * sigma2 z w) +
      4 * sqNorm z / (sqNorm z - 2) * (sigma3 z v * sigma3 z w) := by
  have ht : sqNorm z ≠ 0 := by linarith
  have ht2 : sqNorm z - 2 ≠ 0 := by linarith
  unfold gTN
  rw [dx_sum, theta_eq z v, theta_eq z w]
  simp only [Vfun, sigma1, sigma2]
  field_simp
  ring

/-- `g − g_TN = cf₆ dt² + cf₀ σ₁² + cf₁ σ₂² + cf₂ σ₃²` for `t > 2`. -/
theorem gT_sub (z v w : C2) (hz : 2 < sqNorm z) :
    gT z v w - gTN z v w = cf 6 (sqNorm z) * (dtF z v * dtF z w) +
      cf 0 (sqNorm z) * (sigma1 z v * sigma1 z w) + cf 1 (sqNorm z) * (sigma2 z v * sigma2 z w) +
      cf 2 (sqNorm z) * (sigma3 z v * sigma3 z w) := by
  rw [gTN_eq z v w hz]
  have e6 : cf 6 (sqNorm z) = bSqT (sqNorm z) / sqNorm z ^ 2 - (sqNorm z - 2) / sqNorm z := rfl
  have e0 : cf 0 (sqNorm z) = aSqT (sqNorm z) - sqNorm z * (sqNorm z - 2) := rfl
  have e1 : cf 1 (sqNorm z) = bSqT (sqNorm z) - sqNorm z * (sqNorm z - 2) := rfl
  have e2 : cf 2 (sqNorm z) = cSqT (sqNorm z) - 4 * sqNorm z / (sqNorm z - 2) := rfl
  rw [e6, e0, e1, e2]
  simp only [gT, classicalMetric, aSqT, bSqT, cSqT]
  ring

/-- A matrix as a sum of its entries times the unit matrices. -/
theorem mat_decomp (M : Fin 4 → Fin 4 → ℝ) :
    M = ∑ a, ∑ b, M a b • (Pi.single a (Pi.single b (1 : ℝ)) : Fin 4 → Fin 4 → ℝ) := by
  ext a' b'
  simp [Finset.sum_apply, Pi.single_apply, ite_apply]

/-- **Lemma D10.** -/
theorem metric_close' (n : ℕ) :
    ∃ C : ℝ, ∀ z : C2, 4 < sqNorm z →
      ‖iteratedFDeriv ℝ n (fun z ↦ gTmat z - gTNmat z) z‖ ≤ C * Real.exp (-(1 / 2) * sqNorm z) := by
  apply WB.final
  have hsc : ∀ a b : Fin 4, WB (fun t => Real.exp (-t))
      (fun z => gT z (basis a) (basis b) - gTN z (basis a) (basis b)) := fun a b => by
    have h := ((((wb_cf 6).mul_poly exp_nonneg' ((wb_dtF (basis a)).mul1 (wb_dtF (basis b)))).add exp_nonneg'
      ((wb_cf 0).mul_poly exp_nonneg' ((wb_s1 (basis a)).mul1 (wb_s1 (basis b))))).add exp_nonneg'
      ((wb_cf 1).mul_poly exp_nonneg' ((wb_s2 (basis a)).mul1 (wb_s2 (basis b))))).add exp_nonneg'
      ((wb_cf 2).mul_poly exp_nonneg' ((wb_s3 (basis a)).mul1 (wb_s3 (basis b))))
    refine h.congr fun z hz => ?_
    have : 4 < sqNorm z := hz
    exact (gT_sub z (basis a) (basis b) (by linarith)).symm
  have h := WB.sum exp_nonneg' Finset.univ fun a _ => WB.sum exp_nonneg' Finset.univ fun b _ =>
    (hsc a b).smul_const exp_nonneg' (Pi.single a (Pi.single b (1 : ℝ)) : Fin 4 → Fin 4 → ℝ)
  refine h.congr fun z _ => ?_
  exact (mat_decomp (gTmat z - gTNmat z)).symm

end EinsteinSmallDiameter.AHClassical.ModelD10Aux2
