import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLap

/-!
# Polynomial / exponentially small function classes on `ℂ²` (helper file for `coordLap_close`)

`PolyB T φ`: `|φ z| ≤ C (2t)^N` for `t = |z|² > T`. `ExpS c T φ`: `|φ z| ≤ C (2t)^N e^{-c t}`.
`Near c T x y`: `x`, `y` polynomially bounded and `x - y` exponentially small. `DPoly T φ`: differentiable
on `t > T`, with `φ` and the derivatives `∂_i φ` polynomially bounded. All closed under the usual operations.
-/

open scoped ContDiff ComplexConjugate

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- Polynomial bound `|φ| ≤ C (2t)^N` on `t > T`. -/
def PolyB (T : ℝ) (φ : C2 → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ z, T < sqNorm z → |φ z| ≤ C * (2 * sqNorm z) ^ N

/-- Exponentially small bound `|φ| ≤ C (2t)^N e^{-ct}` on `t > T`. -/
def ExpS (c T : ℝ) (φ : C2 → ℝ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), ∀ z, T < sqNorm z → |φ z| ≤ C * (2 * sqNorm z) ^ N * Real.exp (-c * sqNorm z)

/-- `x` and `y` are polynomially bounded and exponentially close. -/
def Near (c T : ℝ) (x y : C2 → ℝ) : Prop :=
  PolyB T x ∧ PolyB T y ∧ ExpS c T (fun z => x z - y z)

theorem sqNorm_nonneg' (z : C2) : 0 ≤ sqNorm z := by
  unfold sqNorm; exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem PolyB.mono {T T' : ℝ} {φ : C2 → ℝ} (h : PolyB T φ) (hT : T ≤ T') : PolyB T' φ := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨C, N, fun z hz => hC z (lt_of_le_of_lt hT hz)⟩

theorem ExpS.mono {c T T' : ℝ} {φ : C2 → ℝ} (h : ExpS c T φ) (hT : T ≤ T') : ExpS c T' φ := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨C, N, fun z hz => hC z (lt_of_le_of_lt hT hz)⟩

theorem Near.mono {c T T' : ℝ} {x y : C2 → ℝ} (h : Near c T x y) (hT : T ≤ T') : Near c T' x y :=
  ⟨h.1.mono hT, h.2.1.mono hT, h.2.2.mono hT⟩

theorem two_t_pos {T : ℝ} (hT : 1 ≤ T) {z : C2} (hz : T < sqNorm z) : 1 ≤ 2 * sqNorm z := by linarith

theorem PolyB.const (T : ℝ) (a : ℝ) : PolyB T (fun _ => a) := ⟨|a|, 0, fun z _ => by simp⟩

theorem PolyB.add {T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : PolyB T φ) (h2 : PolyB T ψ) :
    PolyB T (fun z => φ z + ψ z) := by
  obtain ⟨C1, N1, hC1⟩ := h1
  obtain ⟨C2, N2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, N1 + N2, fun z hz => ?_⟩
  have hp := two_t_pos hT hz
  have hs := sqNorm_nonneg' z
  have e1 : (2 * sqNorm z) ^ N1 ≤ (2 * sqNorm z) ^ (N1 + N2) := pow_le_pow_right₀ hp (by omega)
  have e2 : (2 * sqNorm z) ^ N2 ≤ (2 * sqNorm z) ^ (N1 + N2) := pow_le_pow_right₀ hp (by omega)
  have p1 : 0 ≤ (2 * sqNorm z) ^ N1 := by positivity
  have p2 : 0 ≤ (2 * sqNorm z) ^ N2 := by positivity
  calc |φ z + ψ z| ≤ |φ z| + |ψ z| := abs_add_le _ _
    _ ≤ C1 * (2 * sqNorm z) ^ N1 + C2 * (2 * sqNorm z) ^ N2 := add_le_add (hC1 z hz) (hC2 z hz)
    _ ≤ |C1| * (2 * sqNorm z) ^ N1 + |C2| * (2 * sqNorm z) ^ N2 :=
        add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) p1) (mul_le_mul_of_nonneg_right (le_abs_self _) p2)
    _ ≤ |C1| * (2 * sqNorm z) ^ (N1 + N2) + |C2| * (2 * sqNorm z) ^ (N1 + N2) :=
        add_le_add (mul_le_mul_of_nonneg_left e1 (abs_nonneg _)) (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
    _ = (|C1| + |C2|) * (2 * sqNorm z) ^ (N1 + N2) := by ring

theorem PolyB.mul {T : ℝ} {φ ψ : C2 → ℝ} (h1 : PolyB T φ) (h2 : PolyB T ψ) :
    PolyB T (fun z => φ z * ψ z) := by
  obtain ⟨C1, N1, hC1⟩ := h1
  obtain ⟨C2, N2, hC2⟩ := h2
  refine ⟨|C1| * |C2|, N1 + N2, fun z hz => ?_⟩
  have hs := sqNorm_nonneg' z
  have p1 : 0 ≤ (2 * sqNorm z) ^ N1 := by positivity
  have p2 : 0 ≤ (2 * sqNorm z) ^ N2 := by positivity
  have b1 : |φ z| ≤ |C1| * (2 * sqNorm z) ^ N1 :=
    (hC1 z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) p1)
  have b2 : |ψ z| ≤ |C2| * (2 * sqNorm z) ^ N2 :=
    (hC2 z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) p2)
  calc |φ z * ψ z| = |φ z| * |ψ z| := abs_mul _ _
    _ ≤ (|C1| * (2 * sqNorm z) ^ N1) * (|C2| * (2 * sqNorm z) ^ N2) :=
        mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    _ = |C1| * |C2| * (2 * sqNorm z) ^ (N1 + N2) := by ring

theorem PolyB.neg {T : ℝ} {φ : C2 → ℝ} (h : PolyB T φ) : PolyB T (fun z => -φ z) := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨C, N, fun z hz => by simpa using hC z hz⟩

theorem PolyB.sub {T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : PolyB T φ) (h2 : PolyB T ψ) :
    PolyB T (fun z => φ z - ψ z) := by
  simpa [sub_eq_add_neg] using h1.add hT h2.neg

theorem PolyB.sum {T : ℝ} (hT : 1 ≤ T) {ι : Type*} (s : Finset ι) {φ : ι → C2 → ℝ}
    (h : ∀ i ∈ s, PolyB T (φ i)) : PolyB T (fun z => ∑ i ∈ s, φ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PolyB.const T 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hT (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem ExpS.add {c T : ℝ} (hT : 1 ≤ T) {φ ψ : C2 → ℝ} (h1 : ExpS c T φ) (h2 : ExpS c T ψ) :
    ExpS c T (fun z => φ z + ψ z) := by
  obtain ⟨C1, N1, hC1⟩ := h1
  obtain ⟨C2, N2, hC2⟩ := h2
  refine ⟨|C1| + |C2|, N1 + N2, fun z hz => ?_⟩
  have hp := two_t_pos hT hz
  have hs := sqNorm_nonneg' z
  have e1 : (2 * sqNorm z) ^ N1 ≤ (2 * sqNorm z) ^ (N1 + N2) := pow_le_pow_right₀ hp (by omega)
  have e2 : (2 * sqNorm z) ^ N2 ≤ (2 * sqNorm z) ^ (N1 + N2) := pow_le_pow_right₀ hp (by omega)
  have ex := (Real.exp_pos (-c * sqNorm z)).le
  have p1 : 0 ≤ (2 * sqNorm z) ^ N1 := by positivity
  have p2 : 0 ≤ (2 * sqNorm z) ^ N2 := by positivity
  have b1 : |φ z| ≤ |C1| * (2 * sqNorm z) ^ (N1 + N2) * Real.exp (-c * sqNorm z) :=
    (hC1 z hz).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_abs_self _) p1).trans (mul_le_mul_of_nonneg_left e1 (abs_nonneg _))) ex)
  have b2 : |ψ z| ≤ |C2| * (2 * sqNorm z) ^ (N1 + N2) * Real.exp (-c * sqNorm z) :=
    (hC2 z hz).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right (le_abs_self _) p2).trans (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))) ex)
  calc |φ z + ψ z| ≤ |φ z| + |ψ z| := abs_add_le _ _
    _ ≤ _ := add_le_add b1 b2
    _ = (|C1| + |C2|) * (2 * sqNorm z) ^ (N1 + N2) * Real.exp (-c * sqNorm z) := by ring

theorem ExpS.zero (c T : ℝ) : ExpS c T (fun _ => 0) := ⟨0, 0, fun z _ => by simp⟩

theorem ExpS.neg {c T : ℝ} {φ : C2 → ℝ} (h : ExpS c T φ) : ExpS c T (fun z => -φ z) := by
  obtain ⟨C, N, hC⟩ := h
  exact ⟨C, N, fun z hz => by simpa using hC z hz⟩

theorem ExpS.sum {c T : ℝ} (hT : 1 ≤ T) {ι : Type*} (s : Finset ι) {φ : ι → C2 → ℝ}
    (h : ∀ i ∈ s, ExpS c T (φ i)) : ExpS c T (fun z => ∑ i ∈ s, φ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpS.zero c T
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hT (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem PolyB.mul_expS {c T : ℝ} {φ ψ : C2 → ℝ} (h1 : PolyB T φ) (h2 : ExpS c T ψ) :
    ExpS c T (fun z => φ z * ψ z) := by
  obtain ⟨C1, N1, hC1⟩ := h1
  obtain ⟨C2, N2, hC2⟩ := h2
  refine ⟨|C1| * |C2|, N1 + N2, fun z hz => ?_⟩
  have hs := sqNorm_nonneg' z
  have ex := (Real.exp_pos (-c * sqNorm z)).le
  have p1 : 0 ≤ (2 * sqNorm z) ^ N1 := by positivity
  have p2 : 0 ≤ (2 * sqNorm z) ^ N2 := by positivity
  have b1 : |φ z| ≤ |C1| * (2 * sqNorm z) ^ N1 :=
    (hC1 z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) p1)
  have b2 : |ψ z| ≤ |C2| * (2 * sqNorm z) ^ N2 * Real.exp (-c * sqNorm z) :=
    (hC2 z hz).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) p2) ex)
  calc |φ z * ψ z| = |φ z| * |ψ z| := abs_mul _ _
    _ ≤ (|C1| * (2 * sqNorm z) ^ N1) * (|C2| * (2 * sqNorm z) ^ N2 * Real.exp (-c * sqNorm z)) :=
        mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
    _ = |C1| * |C2| * (2 * sqNorm z) ^ (N1 + N2) * Real.exp (-c * sqNorm z) := by ring

theorem ExpS.toPoly {c T : ℝ} (hc : 0 ≤ c) {φ : C2 → ℝ} (h : ExpS c T φ) : PolyB T φ := by
  obtain ⟨C, N, hC⟩ := h
  refine ⟨|C|, N, fun z hz => ?_⟩
  have hs := sqNorm_nonneg' z
  have p1 : 0 ≤ (2 * sqNorm z) ^ N := by positivity
  have hex : Real.exp (-c * sqNorm z) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith
  calc |φ z| ≤ C * (2 * sqNorm z) ^ N * Real.exp (-c * sqNorm z) := hC z hz
    _ ≤ |C| * (2 * sqNorm z) ^ N * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) p1) hex (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

theorem Near.refl {c T : ℝ} {x : C2 → ℝ} (h : PolyB T x) : Near c T x x :=
  ⟨h, h, by simpa using ExpS.zero c T⟩

theorem Near.const (c T a : ℝ) : Near c T (fun _ => a) (fun _ => a) := Near.refl (PolyB.const T a)

theorem Near.add {c T : ℝ} (hT : 1 ≤ T) {x y x' y' : C2 → ℝ} (h1 : Near c T x y) (h2 : Near c T x' y') :
    Near c T (fun z => x z + x' z) (fun z => y z + y' z) := by
  refine ⟨h1.1.add hT h2.1, h1.2.1.add hT h2.2.1, ?_⟩
  have := h1.2.2.add hT h2.2.2
  convert this using 2; ring

theorem Near.neg {c T : ℝ} {x y : C2 → ℝ} (h : Near c T x y) : Near c T (fun z => -x z) (fun z => -y z) := by
  refine ⟨h.1.neg, h.2.1.neg, ?_⟩
  have := h.2.2.neg
  convert this using 2; ring

theorem Near.sub {c T : ℝ} (hT : 1 ≤ T) {x y x' y' : C2 → ℝ} (h1 : Near c T x y) (h2 : Near c T x' y') :
    Near c T (fun z => x z - x' z) (fun z => y z - y' z) := by
  simpa [sub_eq_add_neg] using h1.add hT h2.neg

theorem Near.mul {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T) {x y x' y' : C2 → ℝ} (h1 : Near c T x y)
    (h2 : Near c T x' y') :
    Near c T (fun z => x z * x' z) (fun z => y z * y' z) := by
  refine ⟨h1.1.mul h2.1, h1.2.1.mul h2.2.1, ?_⟩
  have e1 : ExpS c T (fun z => (x z - y z) * x' z) := by
    simpa [mul_comm] using h2.1.mul_expS h1.2.2
  have e2 : ExpS c T (fun z => y z * (x' z - y' z)) := h1.2.1.mul_expS h2.2.2
  have := e1.add hT e2
  convert this using 2; ring

theorem Near.sum {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T) {ι : Type*} (s : Finset ι) {x y : ι → C2 → ℝ}
    (h : ∀ i ∈ s, Near c T (x i) (y i)) :
    Near c T (fun z => ∑ i ∈ s, x i z) (fun z => ∑ i ∈ s, y i z) := by
  refine ⟨PolyB.sum hT s fun i hi => (h i hi).1, PolyB.sum hT s fun i hi => (h i hi).2.1, ?_⟩
  have := ExpS.sum hT s fun i hi => (h i hi).2.2
  convert this using 2; simp [Finset.sum_sub_distrib]

theorem Near.const_mul {c T : ℝ} (hc : 0 ≤ c) (hT : 1 ≤ T) (a : ℝ) {x y : C2 → ℝ} (h : Near c T x y) :
    Near c T (fun z => a * x z) (fun z => a * y z) :=
  (Near.const c T a).mul hc hT h

/-- Polynomial times exponential decay is eventually below any `δ > 0`. -/
theorem pe_small (c K δ : ℝ) (N : ℕ) (hc : 0 < c) (hδ : 0 < δ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ t : ℝ, T < t → K * (2 * t) ^ N * Real.exp (-c * t) ≤ δ := by
  set M : ℕ := N + 1 with hM
  refine ⟨max 1 (|K| * 2 ^ N * (M.factorial : ℝ) / (δ * c ^ M)), le_max_left _ _, fun t ht => ?_⟩
  have ht1 : 1 < t := lt_of_le_of_lt (le_max_left _ _) ht
  have ht0 : 0 < t := by linarith
  have hT : |K| * 2 ^ N * (M.factorial : ℝ) / (δ * c ^ M) < t := lt_of_le_of_lt (le_max_right _ _) ht
  have h1 : (c * t) ^ M / (M.factorial : ℝ) ≤ Real.exp (c * t) :=
    Real.pow_div_factorial_le_exp (c * t) (by positivity) M
  have hfac : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
  have h2 : |K| * 2 ^ N * (M.factorial : ℝ) ≤ t * (δ * c ^ M) := by
    rw [div_lt_iff₀ (by positivity)] at hT; linarith
  have h3 : K * (2 * t) ^ N ≤ δ * Real.exp (c * t) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 hδ.le)
    have e1 : K * (2 * t) ^ N ≤ |K| * 2 ^ N * t ^ N := by
      rw [mul_pow]
      have : 0 ≤ (2:ℝ) ^ N * t ^ N := by positivity
      calc K * (2 ^ N * t ^ N) ≤ |K| * (2 ^ N * t ^ N) := mul_le_mul_of_nonneg_right (le_abs_self K) this
        _ = |K| * 2 ^ N * t ^ N := by ring
    refine e1.trans ?_
    rw [mul_pow, ← mul_div_assoc, le_div_iff₀ hfac]
    have : t ^ N * (t * (δ * c ^ M)) = δ * c ^ M * t ^ M := by rw [hM]; ring
    have h4 : 0 ≤ t ^ N := by positivity
    calc |K| * 2 ^ N * t ^ N * (M.factorial : ℝ)
        = t ^ N * (|K| * 2 ^ N * (M.factorial : ℝ)) := by ring
      _ ≤ t ^ N * (t * (δ * c ^ M)) := mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by rw [this]; ring
  have h5 : Real.exp (-c * t) = (Real.exp (c * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h5]
  have hpos := Real.exp_pos (c * t)
  calc K * (2 * t) ^ N * (Real.exp (c * t))⁻¹ = (K * (2 * t) ^ N) / Real.exp (c * t) := by ring
    _ ≤ δ := by rw [div_le_iff₀ hpos]; linarith

theorem ExpS.small {c T : ℝ} (hc : 0 < c) (hT : 1 ≤ T) {φ : C2 → ℝ} (h : ExpS c T φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T1 : ℝ, T ≤ T1 ∧ ∀ z, T1 < sqNorm z → |φ z| ≤ δ := by
  obtain ⟨C, N, hC⟩ := h
  obtain ⟨T2, hT2, hs⟩ := pe_small c C δ N hc hδ
  refine ⟨max T T2, le_max_left _ _, fun z hz => ?_⟩
  exact (hC z (lt_of_le_of_lt (le_max_left _ _) hz)).trans (hs _ (lt_of_le_of_lt (le_max_right _ _) hz))

end EinsteinSmallDiameter.Construction.AHEndAux
