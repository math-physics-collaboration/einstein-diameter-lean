import EinsteinSmallDiameter.AHClassical.Defs
import EinsteinSmallDiameter.AHClassical.EllipticBridge
import EinsteinSmallDiameter.AHClassical.EllipticDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Lemma C4 (`decay_coeffs`), part 1: closure lemmas and the inputs `q`, `E − 1`, the denominators

Helpers prefixed `coeffC4_`. Notation: `P n f` is `ellDec_B (fun _ ↦ 1) n f` (polynomially bounded
derivatives up to order `n` on `t ≥ 4`, smooth on `(π, ∞)`), `X n f` is
`ellDec_B (fun t ↦ e^{−t}) n f`.

* `coeffC4_all_of_each`: a function smooth on `(π, ∞)` whose `j`-th derivative is bounded by
  `C_j (1 + t)^{N_j} w(t)` for every `j` lies in the class `ellDec_B w n` for every `n`.
* `coeffC4_q_exp`, `coeffC4_e_exp`: `q` and `E − 1` are in class `e^{−t}` for every order (from B4, B5).
* `coeffC4_q_poly`, `coeffC4_E_poly`: `q`, `E` are polynomially bounded with all derivatives.
* The denominators and their lower bounds on `t ≥ 4`: `2E ≥ 2`, `2E − qt ≥ 1/2`, `t − 2E ≥ 4 − π`
  (from `E ≤ π/2`), `t − 2 ≥ 2`, `t ≥ 4`; their inverses are polynomially bounded with all derivatives.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter.AHClassical

open Real Set

/-- If `f` is smooth on `(π, ∞)`, `w ≥ 0`, and for each order `j` the `j`-th derivative is bounded by
`C_j (1 + t)^{N_j} w(t)` on `t ≥ 4`, then `f` lies in `ellDec_B w n` for every `n`. -/
theorem coeffC4_all_of_each {w : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi π))
    (hb : ∀ j : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 4 ≤ t →
      |iteratedDeriv j f t| ≤ C * (1 + t) ^ N * w t) :
    ∀ n, ellDec_B w n f := by
  intro n
  induction n with
  | zero =>
      obtain ⟨C, N, h⟩ := hb 0
      refine ⟨hf, |C|, N, abs_nonneg C, fun j hj t ht => ?_⟩
      have hj0 : j = 0 := by omega
      subst hj0
      refine (h t ht).trans ?_
      apply mul_le_mul_of_nonneg_right _ (hw t)
      exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
  | succ n ih =>
      obtain ⟨_, C1, N1, hC1, h1⟩ := ih
      obtain ⟨C2, N2, h2⟩ := hb (n + 1)
      refine ⟨hf, max C1 |C2|, N1 + N2, le_max_of_le_left hC1, fun j hj t ht => ?_⟩
      have ht0 : 0 ≤ t := by linarith
      rcases Nat.lt_or_ge j (n + 1) with hlt | hge
      · exact (h1 j (by omega) t ht).trans
          (ellDec_bound_le (hw t) ht0 hC1 (le_max_left _ _) (Nat.le_add_right N1 N2))
      · have hj' : j = n + 1 := by omega
        subst hj'
        refine (h2 t ht).trans ?_
        refine le_trans ?_ (ellDec_bound_le (hw t) ht0 (abs_nonneg C2) (le_max_right _ _)
          (Nat.le_add_left N2 N1))
        apply mul_le_mul_of_nonneg_right _ (hw t)
        exact mul_le_mul_of_nonneg_right (le_abs_self C2) (by positivity)

/-- From the class at order `n` to the bound on the `n`-th derivative, in the form of lemma C4. -/
theorem coeffC4_bound_of_class {f : ℝ → ℝ} {n : ℕ} (h : ellDec_B (fun t => Real.exp (-t)) n f) :
    ∃ (C : ℝ) (N : ℕ), ∀ t : ℝ, 4 ≤ t →
      |iteratedDeriv n f t| ≤ C * (1 + t) ^ N * Real.exp (-t) := by
  obtain ⟨_, C, N, _, hb⟩ := h
  exact ⟨C, N, fun s hs => hb n le_rfl s hs⟩

theorem coeffC4_exp_nonneg : ∀ t : ℝ, 0 ≤ (fun t : ℝ => Real.exp (-t)) t :=
  fun _ => (Real.exp_pos _).le

theorem coeffC4_one_nonneg : ∀ t : ℝ, (0 : ℝ) ≤ (fun _ : ℝ => (1 : ℝ)) t := fun _ => zero_le_one

/-- `q` lies in class `e^{−t}` at every order (B4, B5). -/
theorem coeffC4_q_exp (n : ℕ) : ellDec_B (fun t => Real.exp (-t)) n qOf :=
  coeffC4_all_of_each coeffC4_exp_nonneg ellBridge_contDiffOn_qOf_Eof.1 (fun j => by
    obtain ⟨C, N, h⟩ := ellBridge_decay_qOf_Eof j
    exact ⟨C, N, fun t ht => le_trans (le_add_of_nonneg_right (abs_nonneg _)) (h t ht)⟩) n

/-- `E − 1` lies in class `e^{−t}` at every order (B4, B5). -/
theorem coeffC4_e_exp (n : ℕ) : ellDec_B (fun t => Real.exp (-t)) n (fun s => Eof s - 1) :=
  coeffC4_all_of_each coeffC4_exp_nonneg
    (ellBridge_contDiffOn_qOf_Eof.2.sub contDiffOn_const) (fun j => by
    obtain ⟨C, N, h⟩ := ellBridge_decay_qOf_Eof j
    exact ⟨C, N, fun t ht => le_trans (le_add_of_nonneg_left (abs_nonneg _)) (h t ht)⟩) n

/-- `q` is polynomially bounded with all derivatives. -/
theorem coeffC4_q_poly (n : ℕ) : ellDec_B (fun _ => 1) n qOf := (coeffC4_q_exp n).toPoly

/-- `E` is polynomially bounded with all derivatives. -/
theorem coeffC4_E_poly (n : ℕ) : ellDec_B (fun _ => 1) n Eof :=
  (((coeffC4_e_exp n).toPoly).add coeffC4_one_nonneg (ellDec_B.const n 1)).congr
    (fun t _ => by ring)

/-! ### Closure lemmas for the polynomial class -/

/-- Product of two polynomially bounded functions. -/
theorem coeffC4_Pmul {n : ℕ} {f g : ℝ → ℝ} (hf : ellDec_B (fun _ => 1) n f)
    (hg : ellDec_B (fun _ => 1) n g) : ellDec_B (fun _ => 1) n (fun t => f t * g t) :=
  hf.mul coeffC4_one_nonneg hg

/-- Sum of two polynomially bounded functions. -/
theorem coeffC4_Padd {n : ℕ} {f g : ℝ → ℝ} (hf : ellDec_B (fun _ => 1) n f)
    (hg : ellDec_B (fun _ => 1) n g) : ellDec_B (fun _ => 1) n (fun t => f t + g t) :=
  hf.add coeffC4_one_nonneg hg

/-- Difference of two polynomially bounded functions. -/
theorem coeffC4_Psub {n : ℕ} {f g : ℝ → ℝ} (hf : ellDec_B (fun _ => 1) n f)
    (hg : ellDec_B (fun _ => 1) n g) : ellDec_B (fun _ => 1) n (fun t => f t - g t) :=
  (hf.add coeffC4_one_nonneg ((ellDec_B.const n (-1)).mul coeffC4_one_nonneg hg)).congr
    (fun t _ => by ring)

/-- `t ↦ c · f t` for a polynomially bounded `f`. -/
theorem coeffC4_Psmul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : ellDec_B (fun _ => 1) n f) :
    ellDec_B (fun _ => 1) n (fun t => c * f t) :=
  (ellDec_B.const n c).mul coeffC4_one_nonneg hf

/-- (polynomially bounded) × (class `e^{−t}`) + (polynomially bounded) × (class `e^{−t}`). -/
theorem coeffC4_lin {n : ℕ} {A B f g : ℝ → ℝ} (hA : ellDec_B (fun _ => 1) n A)
    (hB : ellDec_B (fun _ => 1) n B) (hf : ellDec_B (fun t => Real.exp (-t)) n f)
    (hg : ellDec_B (fun t => Real.exp (-t)) n g) :
    ellDec_B (fun t => Real.exp (-t)) n (fun t => A t * f t + B t * g t) :=
  (hA.mul coeffC4_exp_nonneg hf).add coeffC4_exp_nonneg (hB.mul coeffC4_exp_nonneg hg)

/-- Inverse of a polynomially bounded function `D` with `D > 0` on `(π, ∞)` and `D ≥ δ > 0` on
`t ≥ 4` (generalises `ellDec_B.inv`, which needs `δ = 1/4`). -/
theorem coeffC4_Pinv {D : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hDpos : ∀ t, π < t → 0 < D t)
    (hD4 : ∀ t, 4 ≤ t → δ ≤ D t) (n : ℕ) (hD : ellDec_B (fun _ => 1) n D) :
    ellDec_B (fun _ => 1) n (fun t => (D t)⁻¹) := by
  have h := ellDec_B.inv (D := fun t => (1 / (4 * δ)) * D t)
    (fun t ht => by have := hDpos t ht; positivity)
    (fun t ht => by
      have := hD4 t ht
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
      nlinarith)
    n (coeffC4_Psmul _ hD)
  refine (coeffC4_Psmul (1 / (4 * δ)) h).congr (fun t ht => ?_)
  have := (hDpos t ht).ne'
  field_simp

/-! ### Lower bounds of the denominators -/

/-- `E(k) ≤ π/2` for every real `k` (the integrand `√(1 − k² sin²θ)` is at most `1`). -/
theorem coeffC4_ellipticE_le (k : ℝ) : ellipticE k ≤ π / 2 := by
  unfold ellipticE
  have hc : Continuous (fun θ : ℝ => Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (a := 0) (b := π / 2) (by positivity)
    (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
    (g := fun _ => (1 : ℝ)) (fun θ _ => by
      exact (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ)])).trans_eq
        Real.sqrt_one)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at h
  exact h

theorem coeffC4_Eof_le (t : ℝ) : Eof t ≤ π / 2 := coeffC4_ellipticE_le _

theorem coeffC4_one_le_Eof {t : ℝ} (ht : π < t) : 1 ≤ Eof t := one_le_ET ht

/-- `2E ≥ 2` on `t ≥ 4`, positive on `(π, ∞)`: inverse polynomially bounded. -/
theorem coeffC4_inv_D1 (n : ℕ) : ellDec_B (fun _ => 1) n (fun t => (2 * Eof t)⁻¹) :=
  coeffC4_Pinv (δ := 2) (by norm_num)
    (fun t ht => by have := (ellBridge_coeff_ineq ht).2.2.1; linarith)
    (fun t ht => by have := coeffC4_one_le_Eof (ellDec_pi_lt ht); linarith) n
    (coeffC4_Psmul 2 (coeffC4_E_poly n))

/-- `2E − qt ≥ 1/2` on `t ≥ 4`, positive on `(π, ∞)`: inverse polynomially bounded. -/
theorem coeffC4_inv_D2 (n : ℕ) :
    ellDec_B (fun _ => 1) n (fun t => (2 * Eof t - qOf t * t)⁻¹) :=
  coeffC4_Pinv (δ := 1 / 2) (by norm_num)
    (fun t ht => (ellBridge_coeff_ineq ht).2.2.2.2)
    (fun t ht => by have := ET_sub_qT_ge_quarter ht; change 1 / 4 ≤ Eof t - qOf t * t / 2 at this; linarith) n
    (coeffC4_Psub (coeffC4_Psmul 2 (coeffC4_E_poly n)) (coeffC4_Pmul (coeffC4_q_poly n) (ellDec_B.id n)))

/-- `t − 2E ≥ 4 − π > 1/2` on `t ≥ 4`, positive on `(π, ∞)`: inverse polynomially bounded. -/
theorem coeffC4_inv_D3 (n : ℕ) : ellDec_B (fun _ => 1) n (fun t => (t - 2 * Eof t)⁻¹) :=
  coeffC4_Pinv (δ := 1 / 2) (by norm_num)
    (fun t ht => (ellBridge_coeff_ineq ht).2.2.2.1)
    (fun t ht => by have := coeffC4_Eof_le t; have := Real.pi_lt_d2; linarith) n
    (coeffC4_Psub (ellDec_B.id n) (coeffC4_Psmul 2 (coeffC4_E_poly n)))

/-- `t − 2 ≥ 2` on `t ≥ 4`, positive on `(π, ∞)`: inverse polynomially bounded. -/
theorem coeffC4_inv_D4 (n : ℕ) : ellDec_B (fun _ => 1) n (fun t => (t - 2)⁻¹) :=
  coeffC4_Pinv (δ := 2) (by norm_num)
    (fun t ht => by have := Real.pi_gt_three; linarith)
    (fun t ht => by linarith) n
    (coeffC4_Psub (ellDec_B.id n) (ellDec_B.const n 2))

/-- `t ≥ 4` on `t ≥ 4`, positive on `(π, ∞)`: `1/t` polynomially bounded. -/
theorem coeffC4_inv_t (n : ℕ) : ellDec_B (fun _ => 1) n (fun t => t⁻¹) :=
  coeffC4_Pinv (δ := 4) (by norm_num)
    (fun t ht => by have := Real.pi_pos; linarith)
    (fun t ht => ht) n (ellDec_B.id n)

end EinsteinSmallDiameter.AHClassical
