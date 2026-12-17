import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proof of lemma L7a (decay of all derivatives from the Atiyah–Hitchin ODE system), and L7b

See `EllipticLeaves7.lean` for the statements. Helper names are prefixed `ellDec_`.

The class `ellDec_B w n f`: `f` is `C^∞` on `(π, ∞)` and there are `C ≥ 0`, `N` with
`|f^{(j)}(t)| ≤ C (1 + t)^N w(t)` for all `j ≤ n` and `t ≥ 4`. Weights used: `w = 1` and `w = e^{−t}`.
-/

namespace EinsteinSmallDiameter.AHClassical

open Real Set Filter Topology
open scoped ContDiff

/-- The class of functions smooth on `(π, ∞)` whose derivatives up to order `n` are bounded by
`C (1 + t)^N w(t)` on `[4, ∞)`. -/
def ellDec_B (w : ℝ → ℝ) (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ f (Ioi π) ∧ ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧
    ∀ j ≤ n, ∀ t, 4 ≤ t → |iteratedDeriv j f t| ≤ C * (1 + t) ^ N * w t

theorem ellDec_pi_lt {t : ℝ} (ht : 4 ≤ t) : π < t := by linarith [Real.pi_lt_four]

theorem ellDec_cda {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi π)) {t : ℝ} (ht : π < t) (j : ℕ) :
    ContDiffAt ℝ j f t :=
  (hf.contDiffAt (isOpen_Ioi.mem_nhds ht)).of_le (mod_cast le_top)

theorem ellDec_pow_le {t : ℝ} (ht : 0 ≤ t) {N M : ℕ} (h : N ≤ M) : (1 + t) ^ N ≤ (1 + t) ^ M :=
  pow_le_pow_right₀ (by linarith) h

/-- Weakening of constants. -/
theorem ellDec_bound_le {w : ℝ → ℝ} {t C C' : ℝ} {N N' : ℕ} (hw : 0 ≤ w t) (ht : 0 ≤ t)
    (hC : 0 ≤ C) (hCC : C ≤ C') (hN : N ≤ N') :
    C * (1 + t) ^ N * w t ≤ C' * (1 + t) ^ N' * w t := by
  apply mul_le_mul_of_nonneg_right _ hw
  exact mul_le_mul hCC (ellDec_pow_le ht hN) (by positivity) (hC.trans hCC)

theorem ellDec_B.mono {w : ℝ → ℝ} {n m : ℕ} {f : ℝ → ℝ} (h : ellDec_B w n f) (hmn : m ≤ n) :
    ellDec_B w m f := by
  obtain ⟨h1, C, N, hC, hb⟩ := h
  exact ⟨h1, C, N, hC, fun j hj => hb j (hj.trans hmn)⟩

/-- Congruence on `(π, ∞)`. -/
theorem ellDec_B.congr {w : ℝ → ℝ} {n : ℕ} {f g : ℝ → ℝ} (h : ellDec_B w n f)
    (hfg : ∀ t, π < t → f t = g t) : ellDec_B w n g := by
  obtain ⟨h1, C, N, hC, hb⟩ := h
  refine ⟨h1.congr (fun t ht => (hfg t ht).symm), C, N, hC, fun j hj t ht => ?_⟩
  have hev : f =ᶠ[𝓝 t] g := by
    filter_upwards [isOpen_Ioi.mem_nhds (ellDec_pi_lt ht)] with s hs using hfg s hs
  rw [← hev.iteratedDeriv_eq]
  exact hb j hj t ht

theorem ellDec_B.add {w : ℝ → ℝ} {n : ℕ} {f g : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hf : ellDec_B w n f) (hg : ellDec_B w n g) : ellDec_B w n (fun t => f t + g t) := by
  obtain ⟨hf1, C1, N1, hC1, hb1⟩ := hf
  obtain ⟨hg1, C2, N2, hC2, hb2⟩ := hg
  refine ⟨hf1.add hg1, C1 + C2, N1 + N2, by positivity, fun j hj t ht => ?_⟩
  have htp := ellDec_pi_lt ht
  have ht0 : 0 ≤ t := by linarith
  rw [iteratedDeriv_fun_add (ellDec_cda hf1 htp j) (ellDec_cda hg1 htp j)]
  have a := (hb1 j hj t ht).trans
    (ellDec_bound_le (hw t) ht0 hC1 (le_refl C1) (Nat.le_add_right N1 N2))
  have b := (hb2 j hj t ht).trans
    (ellDec_bound_le (hw t) ht0 hC2 (le_refl C2) (Nat.le_add_left N2 N1))
  calc |iteratedDeriv j f t + iteratedDeriv j g t|
      ≤ |iteratedDeriv j f t| + |iteratedDeriv j g t| := abs_add_le _ _
    _ ≤ C1 * (1 + t) ^ (N1 + N2) * w t + C2 * (1 + t) ^ (N1 + N2) * w t := add_le_add a b
    _ = (C1 + C2) * (1 + t) ^ (N1 + N2) * w t := by ring

/-- Leibniz: (polynomially bounded) × (class `w`) ⊆ class `w`. -/
theorem ellDec_B.mul {w : ℝ → ℝ} {n : ℕ} {f g : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (hf : ellDec_B (fun _ => 1) n f) (hg : ellDec_B w n g) :
    ellDec_B w n (fun t => f t * g t) := by
  obtain ⟨hf1, C1, N1, hC1, hb1⟩ := hf
  obtain ⟨hg1, C2, N2, hC2, hb2⟩ := hg
  refine ⟨hf1.mul hg1, 2 ^ n * C1 * C2, N1 + N2, by positivity, fun j hj t ht => ?_⟩
  have htp := ellDec_pi_lt ht
  have ht0 : 0 ≤ t := by linarith
  rw [iteratedDeriv_fun_mul (ellDec_cda hf1 htp j) (ellDec_cda hg1 htp j)]
  have hterm : ∀ i ∈ Finset.range (j + 1),
      |(j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j - i) g t|
        ≤ (j.choose i : ℝ) * (C1 * C2 * (1 + t) ^ (N1 + N2) * w t) := by
    intro i hi
    have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have a := hb1 i (hi'.trans hj) t ht
    have b := hb2 (j - i) ((Nat.sub_le j i).trans hj) t ht
    rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc |iteratedDeriv i f t| * |iteratedDeriv (j - i) g t|
        ≤ (C1 * (1 + t) ^ N1 * 1) * (C2 * (1 + t) ^ N2 * w t) :=
          mul_le_mul a b (abs_nonneg _) (by positivity)
      _ = C1 * C2 * (1 + t) ^ (N1 + N2) * w t := by ring
  calc |∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j - i) g t|
      ≤ ∑ i ∈ Finset.range (j + 1),
          |(j.choose i : ℝ) * iteratedDeriv i f t * iteratedDeriv (j - i) g t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C1 * C2 * (1 + t) ^ (N1 + N2) * w t) :=
        Finset.sum_le_sum hterm
    _ = (2 : ℝ) ^ j * (C1 * C2 * (1 + t) ^ (N1 + N2) * w t) := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose j
    _ ≤ (2 : ℝ) ^ n * (C1 * C2 * (1 + t) ^ (N1 + N2) * w t) := by
        apply mul_le_mul_of_nonneg_right _ (by have := hw t; positivity)
        exact pow_le_pow_right₀ (by norm_num) hj
    _ = 2 ^ n * C1 * C2 * (1 + t) ^ (N1 + N2) * w t := by ring

theorem ellDec_B.const (n : ℕ) (c : ℝ) : ellDec_B (fun _ => 1) n (fun _ => c) := by
  refine ⟨contDiffOn_const, |c|, 0, abs_nonneg c, fun j _ t _ => ?_⟩
  rw [iteratedDeriv_const]
  split_ifs <;> simp

theorem ellDec_B.id (n : ℕ) : ellDec_B (fun _ => 1) n (fun t => t) := by
  refine ⟨contDiffOn_id, 1, 1, zero_le_one, fun j _ t ht => ?_⟩
  rw [iteratedDeriv_fun_id]
  split_ifs
  · rw [abs_of_nonneg (by linarith)]
    linarith
  · simp
    linarith
  · simp
    linarith

/-- The exponential weight implies the polynomial one. -/
theorem ellDec_B.toPoly {n : ℕ} {f : ℝ → ℝ} (h : ellDec_B (fun t => Real.exp (-t)) n f) :
    ellDec_B (fun _ => 1) n f := by
  obtain ⟨h1, C, N, hC, hb⟩ := h
  refine ⟨h1, C, N, hC, fun j hj t ht => (hb j hj t ht).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_one_iff]
  linarith

/-- Integration step: if `f' = g` on `(π, ∞)` and `g` is in the class at order `n`, `f` is in the
class at order `n + 1`. -/
theorem ellDec_B.of_deriv {w : ℝ → ℝ} {n : ℕ} {f g : ℝ → ℝ} (hw : ∀ t, 0 ≤ w t)
    (h0 : ellDec_B w 0 f) (hd : ∀ t, π < t → HasDerivAt f (g t) t) (hg : ellDec_B w n g) :
    ellDec_B w (n + 1) f := by
  obtain ⟨h1, C0, N0, hC0, hb0⟩ := h0
  obtain ⟨_, C, N, hC, hb⟩ := hg
  refine ⟨h1, max C0 C, max N0 N, le_max_of_le_left hC0, fun j hj t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  cases j with
  | zero =>
      exact (hb0 0 le_rfl t ht).trans
        (ellDec_bound_le (hw t) ht0 hC0 (le_max_left _ _) (le_max_left _ _))
  | succ i =>
      have hev : deriv f =ᶠ[𝓝 t] g := by
        filter_upwards [isOpen_Ioi.mem_nhds (ellDec_pi_lt ht)] with s hs using (hd s hs).deriv
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq]
      exact (hb i (by omega) t ht).trans
        (ellDec_bound_le (hw t) ht0 hC (le_max_right _ _) (le_max_right _ _))

/-- Differentiation step. -/
theorem ellDec_B.deriv {w : ℝ → ℝ} {n : ℕ} {f : ℝ → ℝ} (h : ellDec_B w (n + 1) f) :
    ellDec_B w n (deriv f) := by
  obtain ⟨h1, C, N, hC, hb⟩ := h
  refine ⟨h1.deriv_of_isOpen isOpen_Ioi (by simp), C, N, hC, fun j hj t ht => ?_⟩
  rw [← iteratedDeriv_succ']
  exact hb (j + 1) (by omega) t ht

/-- Inverse of a function bounded below by `1/4` on `[4, ∞)`. -/
theorem ellDec_B.inv {D : ℝ → ℝ} (hDpos : ∀ t, π < t → 0 < D t)
    (hD4 : ∀ t, 4 ≤ t → 1 / 4 ≤ D t) :
    ∀ n, ellDec_B (fun _ => 1) n D → ellDec_B (fun _ => 1) n (fun t => (D t)⁻¹) := by
  have h0 : ∀ hD : ContDiffOn ℝ ∞ D (Ioi π), ellDec_B (fun _ => 1) 0 (fun t => (D t)⁻¹) := by
    intro hD
    refine ⟨hD.inv (fun t ht => (hDpos t ht).ne'), 4, 0, by norm_num, fun j hj t ht => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    have h4 := hD4 t ht
    have hp : 0 < D t := by linarith
    simp only [iteratedDeriv_zero, pow_zero, mul_one]
    rw [abs_of_pos (inv_pos.2 hp)]
    rw [inv_le_comm₀ hp (by norm_num)]
    linarith
  intro n
  induction n with
  | zero => exact fun hD => h0 hD.1
  | succ n ih =>
      intro hD
      have hinv := ih (hD.mono (Nat.le_succ n))
      have hd := hD.deriv
      have hg : ellDec_B (fun _ => 1) n
          (fun t => (-1 : ℝ) * (_root_.deriv D t * ((D t)⁻¹ * (D t)⁻¹))) :=
        (ellDec_B.const n (-1)).mul (fun _ => zero_le_one)
          (hd.mul (fun _ => zero_le_one) (hinv.mul (fun _ => zero_le_one) hinv))
      refine ellDec_B.of_deriv (fun _ => zero_le_one) (h0 hD.1) (fun t ht => ?_) hg
      have hDt := (hD.1.contDiffAt (isOpen_Ioi.mem_nhds ht)).differentiableAt (by simp)
      have := hDt.hasDerivAt.inv (hDpos t ht).ne'
      convert this using 1
      have hp := (hDpos t ht).ne'
      field_simp

/-- **Lemma L7a**, proof. -/
theorem ellDec_main {q E : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Set.Ioi π)) (hE : ContDiffOn ℝ ∞ E (Set.Ioi π))
    (hD : ∀ t, π < t → 0 < E t - q t * t / 2)
    (hq' : ∀ t, π < t → HasDerivAt q (-(1 - q t) * q t / (E t - q t * t / 2)) t)
    (hE' : ∀ t, π < t → HasDerivAt E (q t * (E t - t / 2) / (2 * (E t - q t * t / 2))) t)
    (hD4 : ∀ t, 4 ≤ t → 1 / 4 ≤ E t - q t * t / 2)
    {C₀ : ℝ} (hq0 : ∀ t, 4 ≤ t → |q t| ≤ C₀ * Real.exp (-t))
    (hE0 : ∀ t, 4 ≤ t → |E t - 1| ≤ C₀ * (1 + t) * Real.exp (-t)) (j : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ t, 4 ≤ t →
      |iteratedDeriv j q t| + |iteratedDeriv j (fun s => E s - 1) t|
        ≤ C * (1 + t) ^ N * Real.exp (-t) := by
  have hC₀ : 0 ≤ C₀ := by
    have h := hq0 4 le_rfl
    have h4 : 0 < Real.exp (-4) := Real.exp_pos _
    by_contra hneg
    push Not at hneg
    have : C₀ * Real.exp (-4) < 0 := mul_neg_of_neg_of_pos hneg h4
    linarith [abs_nonneg (q 4)]
  have he : ∀ t : ℝ, 0 ≤ (fun t : ℝ => Real.exp (-t)) t := fun t => (Real.exp_pos _).le
  have h1 : ∀ t : ℝ, (0 : ℝ) ≤ (fun _ : ℝ => (1 : ℝ)) t := fun _ => zero_le_one
  have q0e : ellDec_B (fun t => Real.exp (-t)) 0 q := ⟨hq, C₀, 0, hC₀, fun j hj t ht => by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hq0 t ht⟩
  have e0e : ellDec_B (fun t => Real.exp (-t)) 0 (fun s => E s - 1) :=
    ⟨hE.sub contDiffOn_const, C₀, 1, hC₀, fun j hj t ht => by
      have hj0 : j = 0 := by omega
      subst hj0
      simpa using hE0 t ht⟩
  have q0 : ellDec_B (fun _ => 1) 0 q := q0e.toPoly
  have E0 : ellDec_B (fun _ => 1) 0 E :=
    (e0e.toPoly.add h1 (ellDec_B.const 0 1)).congr (fun t _ => by ring)
  have hDn : ∀ n, ellDec_B (fun _ => 1) n q → ellDec_B (fun _ => 1) n E →
      ellDec_B (fun _ => 1) n (fun t => (E t - q t * t / 2)⁻¹) := by
    intro n qn En
    have Dn : ellDec_B (fun _ => 1) n (fun t => E t - q t * t / 2) :=
      (En.add h1 ((ellDec_B.const n (-1 / 2)).mul h1 (qn.mul h1 (ellDec_B.id n)))).congr
        (fun t _ => by ring)
    exact ellDec_B.inv hD hD4 n Dn
  have hpoly : ∀ n, ellDec_B (fun _ => 1) n q ∧ ellDec_B (fun _ => 1) n E := by
    intro n
    induction n with
    | zero => exact ⟨q0, E0⟩
    | succ n ih =>
        obtain ⟨qn, En⟩ := ih
        have iDn := hDn n qn En
        have gq : ellDec_B (fun _ => 1) n (fun t => -(1 - q t) * q t / (E t - q t * t / 2)) :=
          ((((ellDec_B.const n (-1)).add h1 qn).mul h1 qn).mul h1 iDn).congr
            (fun t _ => by ring)
        have gE : ellDec_B (fun _ => 1) n
            (fun t => q t * (E t - t / 2) / (2 * (E t - q t * t / 2))) :=
          ((qn.mul h1 (En.add h1 ((ellDec_B.const n (-1 / 2)).mul h1 (ellDec_B.id n)))).mul h1
            ((ellDec_B.const n (1 / 2)).mul h1 iDn)).congr (fun t ht => by
              have hD0 := (hD t ht).ne'
              simp only [div_eq_mul_inv, mul_inv]
              ring)
        exact ⟨ellDec_B.of_deriv h1 q0 hq' gq, ellDec_B.of_deriv h1 E0 hE' gE⟩
  have hqe : ∀ n, ellDec_B (fun t => Real.exp (-t)) n q := by
    intro n
    induction n with
    | zero => exact q0e
    | succ n ih =>
        obtain ⟨qn, En⟩ := hpoly n
        have iDn := hDn n qn En
        have G : ellDec_B (fun _ => 1) n (fun t => (-1 + q t) * (E t - q t * t / 2)⁻¹) :=
          ((ellDec_B.const n (-1)).add h1 qn).mul h1 iDn
        have gq : ellDec_B (fun t => Real.exp (-t)) n
            (fun t => -(1 - q t) * q t / (E t - q t * t / 2)) :=
          (G.mul he ih).congr (fun t _ => by ring)
        exact ellDec_B.of_deriv he q0e hq' gq
  have hee : ∀ n, ellDec_B (fun t => Real.exp (-t)) n (fun s => E s - 1) := by
    intro n
    induction n with
    | zero => exact e0e
    | succ n _ =>
        obtain ⟨qn, En⟩ := hpoly n
        have iDn := hDn n qn En
        have H : ellDec_B (fun _ => 1) n
            (fun t => (E t + (-1 / 2) * t) * ((1 / 2) * (E t - q t * t / 2)⁻¹)) :=
          (En.add h1 ((ellDec_B.const n (-1 / 2)).mul h1 (ellDec_B.id n))).mul h1
            ((ellDec_B.const n (1 / 2)).mul h1 iDn)
        have gE : ellDec_B (fun t => Real.exp (-t)) n
            (fun t => q t * (E t - t / 2) / (2 * (E t - q t * t / 2))) :=
          (H.mul he (hqe n)).congr (fun t ht => by
            have hD0 := (hD t ht).ne'
            simp only [div_eq_mul_inv, mul_inv]
            ring)
        exact ellDec_B.of_deriv he e0e (fun t ht => (hE' t ht).sub_const 1) gE
  obtain ⟨_, C1, N1, hC1, b1⟩ := hqe j
  obtain ⟨_, C2, N2, hC2, b2⟩ := hee j
  refine ⟨C1 + C2, N1 + N2, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := by linarith
  have a := (b1 j le_rfl t ht).trans
    (ellDec_bound_le (w := fun t => Real.exp (-t)) (t := t) (he t) ht0 hC1 (le_refl C1) (Nat.le_add_right N1 N2))
  have b := (b2 j le_rfl t ht).trans
    (ellDec_bound_le (w := fun t => Real.exp (-t)) (t := t) (he t) ht0 hC2 (le_refl C2) (Nat.le_add_left N2 N1))
  calc |iteratedDeriv j q t| + |iteratedDeriv j (fun s => E s - 1) t|
      ≤ C1 * (1 + t) ^ (N1 + N2) * Real.exp (-t) + C2 * (1 + t) ^ (N1 + N2) * Real.exp (-t) :=
        add_le_add a b
    _ = (C1 + C2) * (1 + t) ^ (N1 + N2) * Real.exp (-t) := by ring

/-- **Lemma L7b**, proof. -/
theorem ellDec_half (C : ℝ) (N : ℕ) :
    ∃ C' : ℝ, ∀ t, 0 ≤ t → C * (1 + t) ^ N * Real.exp (-t) ≤ C' * Real.exp (-t / 2) := by
  refine ⟨|C| * (2 ^ N * N.factorial * Real.exp (1 / 2)), fun t ht => ?_⟩
  have hx : 0 ≤ (1 + t) / 2 := by linarith
  have hb := Real.pow_div_factorial_le_exp ((1 + t) / 2) hx N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have hpow : (1 + t) ^ N ≤ 2 ^ N * N.factorial * Real.exp ((1 + t) / 2) := by
    rw [div_pow, div_le_iff₀ hf, div_le_iff₀ (by positivity)] at hb
    nlinarith [hb]
  have hsplit : Real.exp ((1 + t) / 2) * Real.exp (-t) = Real.exp (1 / 2) * Real.exp (-t / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc C * (1 + t) ^ N * Real.exp (-t) ≤ |C| * (1 + t) ^ N * Real.exp (-t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
    _ ≤ |C| * (2 ^ N * N.factorial * Real.exp ((1 + t) / 2)) * Real.exp (-t) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
    _ = |C| * (2 ^ N * N.factorial * Real.exp (1 / 2)) * Real.exp (-t / 2) := by
        rw [mul_assoc, mul_assoc, mul_assoc, hsplit]
        ring

end EinsteinSmallDiameter.AHClassical
