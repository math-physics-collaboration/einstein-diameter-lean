import EinsteinSmallDiameter.AHClassical.CoeffLeaves
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Lemmas D10/D11, part 1: an all-orders derivative calculus on the end region `{|z|² > 4}`

`WB ρ g₁` (for a weight `ρ : ℝ → ℝ`, in practice `1` or `e^{−t}`): `g₁ : ℂ² → F` is smooth on
`Ue = {z | 4 < |z|²}` and for every order `n` there are `C ≥ 0`, `N` with
`‖D^k g₁(z)‖ ≤ C t^N ρ(t)` for all `k ≤ n`, `z ∈ Ue`, `t = |z|²` (derivatives within `Ue`).

Closure: constants, continuous linear maps, sums, products (Leibniz, `norm_iteratedFDerivWithin_mul_le`),
`g₁ • e` for a constant vector `e`, composition `f(|z|²)` with a one-variable function whose derivatives
are bounded by `C t^N ρ(t)` (Faà di Bruno, `norm_iteratedFDerivWithin_comp_le`), `1/|z|²`.
Finally `t^N e^{−t} ≤ 2^N N! e^{−t/2}`.
-/

open scoped ContDiff Nat

namespace EinsteinSmallDiameter.AHClassical.ModelD10Aux1

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel Set

/-- The end region `{z | 4 < |z|²}`. -/
def Ue : Set C2 := {z | 4 < sqNorm z}

theorem sqNorm_continuous' : Continuous sqNorm := by
  unfold sqNorm; fun_prop

theorem isOpen_Ue : IsOpen Ue := isOpen_lt continuous_const sqNorm_continuous'

theorem uniqueDiffOn_Ue : UniqueDiffOn ℝ Ue := isOpen_Ue.uniqueDiffOn

theorem one_le_of_mem {z : C2} (hz : z ∈ Ue) : 1 ≤ sqNorm z := by
  have : 4 < sqNorm z := hz
  linarith

/-- The weighted class: smooth on `Ue`, all derivatives up to any order bounded by `C t^N ρ(t)`. -/
def WB {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ρ : ℝ → ℝ) (g₁ : C2 → F) : Prop :=
  ContDiffOn ℝ ∞ g₁ Ue ∧ ∀ n : ℕ, ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ k ≤ n, ∀ z ∈ Ue,
    ‖iteratedFDerivWithin ℝ k g₁ Ue z‖ ≤ C * sqNorm z ^ N * ρ (sqNorm z)

/-- Monotonicity of `C t^N ρ` in `C` and `N` for `t ≥ 1`, `ρ ≥ 0`. -/
theorem bound_mono {t ρ C C' : ℝ} {N N' : ℕ} (ht : 1 ≤ t) (hρ : 0 ≤ ρ) (hC : C ≤ C')
    (hC' : 0 ≤ C') (hN : N ≤ N') : C * t ^ N * ρ ≤ C' * t ^ N' * ρ := by
  apply mul_le_mul_of_nonneg_right _ hρ
  calc C * t ^ N ≤ C' * t ^ N := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ C' * t ^ N' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hN) hC'

/-- Per-order bounds give bounds uniform over all orders `≤ n`. -/
theorem uniformize {α : Type*} (S : Set α) (w ρ : α → ℝ) (hw : ∀ x ∈ S, 1 ≤ w x)
    (hρ : ∀ x ∈ S, 0 ≤ ρ x) (P : ℕ → α → ℝ)
    (h : ∀ k, ∃ C : ℝ, ∃ N : ℕ, ∀ x ∈ S, P k x ≤ C * w x ^ N * ρ x) (n : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, 0 ≤ C ∧ ∀ k ≤ n, ∀ x ∈ S, P k x ≤ C * w x ^ N * ρ x := by
  induction n with
  | zero =>
    obtain ⟨C, N, hC⟩ := h 0
    refine ⟨max C 0, N, le_max_right _ _, fun k hk x hx => ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    exact (hC x hx).trans (bound_mono (hw x hx) (hρ x hx) (le_max_left _ _) (le_max_right _ _) le_rfl)
  | succ n ih =>
    obtain ⟨C1, N1, hC1, h1⟩ := ih
    obtain ⟨C2, N2, hC2⟩ := h (n + 1)
    refine ⟨max C1 (max C2 0), max N1 N2, le_max_of_le_right (le_max_right _ _), fun k hk x hx => ?_⟩
    have h0 : 0 ≤ max C1 (max C2 0) := le_max_of_le_right (le_max_right _ _)
    rcases Nat.lt_or_ge k (n + 1) with hlt | hge
    · exact (h1 k (by omega) x hx).trans
        (bound_mono (hw x hx) (hρ x hx) (le_max_left _ _) h0 (le_max_left _ _))
    · have hk' : k = n + 1 := by omega
      subst hk'
      exact (hC2 x hx).trans (bound_mono (hw x hx) (hρ x hx)
        ((le_max_left C2 0).trans (le_max_right _ _)) h0 (le_max_right _ _))

section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem le_inf {k : ℕ} : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top

/-- Constructor from per-order bounds. -/
theorem WB.of_each {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {g₁ : C2 → F} (hg₁ : ContDiffOn ℝ ∞ g₁ Ue)
    (h : ∀ k : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ z ∈ Ue,
      ‖iteratedFDerivWithin ℝ k g₁ Ue z‖ ≤ C * sqNorm z ^ N * ρ (sqNorm z)) : WB ρ g₁ :=
  ⟨hg₁, uniformize Ue sqNorm (fun z => ρ (sqNorm z)) (fun z hz => one_le_of_mem hz)
    (fun z _ => hρ _) (fun k z => ‖iteratedFDerivWithin ℝ k g₁ Ue z‖) h⟩

theorem WB.congr {ρ : ℝ → ℝ} {g₁ g₂ : C2 → F} (h : WB ρ g₁) (he : EqOn g₁ g₂ Ue) : WB ρ g₂ := by
  refine ⟨h.1.congr (fun z hz => (he hz).symm), fun n => ?_⟩
  obtain ⟨C, N, hC, b⟩ := h.2 n
  refine ⟨C, N, hC, fun k hk z hz => ?_⟩
  rw [iteratedFDerivWithin_congr (fun x hx => (he hx).symm) hz k]
  exact b k hk z hz

theorem WB.zero {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) : WB ρ (fun _ : C2 => (0 : F)) := by
  refine WB.of_each hρ contDiffOn_const fun k => ⟨0, 0, fun z hz => ?_⟩
  rcases k with _ | k
  · simp
  · rw [iteratedFDerivWithin_const_of_ne (by omega)]; simp

theorem WB.const (c : F) : WB (fun _ => 1) (fun _ : C2 => c) := by
  refine WB.of_each (fun _ => zero_le_one) contDiffOn_const fun k => ⟨‖c‖, 0, fun z hz => ?_⟩
  rcases k with _ | k
  · simp
  · rw [iteratedFDerivWithin_const_of_ne (by omega)]; simp

theorem WB.add {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {g₁ g₂ : C2 → F} (h1 : WB ρ g₁) (h2 : WB ρ g₂) :
    WB ρ (fun z => g₁ z + g₂ z) := by
  refine WB.of_each hρ (h1.1.add h2.1) fun k => ?_
  obtain ⟨C1, N1, hC1, b1⟩ := h1.2 k
  obtain ⟨C2, N2, hC2, b2⟩ := h2.2 k
  refine ⟨C1 + C2, N1 + N2, fun z hz => ?_⟩
  have ht := one_le_of_mem hz
  have e : iteratedFDerivWithin ℝ k (fun z => g₁ z + g₂ z) Ue z =
      iteratedFDerivWithin ℝ k g₁ Ue z + iteratedFDerivWithin ℝ k g₂ Ue z :=
    iteratedFDerivWithin_add_apply ((h1.1.contDiffWithinAt hz).of_le le_inf)
      ((h2.1.contDiffWithinAt hz).of_le le_inf) uniqueDiffOn_Ue hz
  rw [e]
  have a1 := (b1 k le_rfl z hz).trans
    (bound_mono ht (hρ _) le_rfl hC1 (show N1 ≤ N1 + N2 by omega))
  have a2 := (b2 k le_rfl z hz).trans
    (bound_mono ht (hρ _) le_rfl hC2 (show N2 ≤ N1 + N2 by omega))
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ C1 * sqNorm z ^ (N1 + N2) * ρ (sqNorm z) + C2 * sqNorm z ^ (N1 + N2) * ρ (sqNorm z) :=
        add_le_add a1 a2
    _ = _ := by ring

theorem WB.neg {ρ : ℝ → ℝ} {g₁ : C2 → F} (h : WB ρ g₁) : WB ρ (fun z => -g₁ z) := by
  refine ⟨h.1.neg, fun n => ?_⟩
  obtain ⟨C, N, hC, b⟩ := h.2 n
  refine ⟨C, N, hC, fun k hk z hz => ?_⟩
  rw [show (fun z => -g₁ z) = -g₁ from rfl, iteratedFDerivWithin_neg_apply uniqueDiffOn_Ue hz, norm_neg]
  exact b k hk z hz

theorem WB.sub {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {g₁ g₂ : C2 → F} (h1 : WB ρ g₁) (h2 : WB ρ g₂) :
    WB ρ (fun z => g₁ z - g₂ z) := by
  simpa [sub_eq_add_neg] using h1.add hρ h2.neg

theorem WB.sum {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {ι : Type*} (s : Finset ι) {g₁ : ι → C2 → F}
    (h : ∀ i ∈ s, WB ρ (g₁ i)) : WB ρ (fun z => ∑ i ∈ s, g₁ i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using WB.zero (F := F) hρ
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hρ (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- `g₁ • e` for a scalar `g₁` and a constant vector `e`. -/
theorem WB.smul_const {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {g₁ : C2 → ℝ} (h : WB ρ g₁) (e : F) :
    WB ρ (fun z => g₁ z • e) := by
  let L : ℝ →L[ℝ] F := (ContinuousLinearMap.id ℝ ℝ).smulRight e
  have hL : (fun z => g₁ z • e) = L ∘ g₁ := by funext z; simp [L]
  rw [hL]
  refine WB.of_each hρ (L.contDiff.comp_contDiffOn h.1) fun k => ?_
  obtain ⟨C, N, hC, b⟩ := h.2 k
  refine ⟨‖L‖ * C, N, fun z hz => ?_⟩
  refine (L.norm_iteratedFDerivWithin_comp_left (h.1.contDiffWithinAt hz) uniqueDiffOn_Ue hz
    le_inf).trans ?_
  calc ‖L‖ * ‖iteratedFDerivWithin ℝ k g₁ Ue z‖ ≤ ‖L‖ * (C * sqNorm z ^ N * ρ (sqNorm z)) :=
        mul_le_mul_of_nonneg_left (b k le_rfl z hz) (norm_nonneg _)
    _ = _ := by ring

end

/-- Products of scalar functions (Leibniz). -/
theorem WB.mul {ρ1 ρ2 : ℝ → ℝ} (hρ1 : ∀ t, 0 ≤ ρ1 t) (hρ2 : ∀ t, 0 ≤ ρ2 t) {g₁ g₂ : C2 → ℝ}
    (h1 : WB ρ1 g₁) (h2 : WB ρ2 g₂) : WB (fun t => ρ1 t * ρ2 t) (fun z => g₁ z * g₂ z) := by
  refine WB.of_each (fun t => mul_nonneg (hρ1 t) (hρ2 t)) (h1.1.mul h2.1) fun k => ?_
  obtain ⟨C1, N1, hC1, b1⟩ := h1.2 k
  obtain ⟨C2, N2, hC2, b2⟩ := h2.2 k
  refine ⟨2 ^ k * (C1 * C2), N1 + N2, fun z hz => ?_⟩
  set t := sqNorm z
  refine (norm_iteratedFDerivWithin_mul_le h1.1 h2.1 uniqueDiffOn_Ue hz le_inf).trans ?_
  have hA : 0 ≤ C1 * t ^ N1 * ρ1 t := by have := hρ1 t; have : 0 ≤ t := by linarith [one_le_of_mem hz]
                                         positivity
  calc ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i g₁ Ue z‖ *
        ‖iteratedFDerivWithin ℝ (k - i) g₂ Ue z‖
      ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C1 * t ^ N1 * ρ1 t) *
        (C2 * t ^ N2 * ρ2 t) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ k := by simp at hi; omega
        exact mul_le_mul (mul_le_mul_of_nonneg_left (b1 i hi' z hz) (by positivity))
          (b2 (k - i) (by omega) z hz) (norm_nonneg _) (mul_nonneg (by positivity) hA)
    _ = (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) * (C1 * C2 * t ^ (N1 + N2) * (ρ1 t * ρ2 t)) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    _ = 2 ^ k * (C1 * C2) * t ^ (N1 + N2) * (ρ1 t * ρ2 t) := by
        have : (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ)) = 2 ^ k := by
          exact_mod_cast Nat.sum_range_choose k
        rw [this]; ring

/-- Product of a weighted function with a polynomially bounded one. -/
theorem WB.mul_poly {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {g₁ g₂ : C2 → ℝ} (h1 : WB ρ g₁)
    (h2 : WB (fun _ => 1) g₂) : WB ρ (fun z => g₁ z * g₂ z) := by
  have := h1.mul hρ (fun _ => zero_le_one) h2
  simpa only [mul_one] using this

/-- Products of polynomially bounded functions. -/
theorem WB.mul1 {g₁ g₂ : C2 → ℝ} (h1 : WB (fun _ => 1) g₁) (h2 : WB (fun _ => 1) g₂) :
    WB (fun _ => 1) (fun z => g₁ z * g₂ z) :=
  WB.mul_poly (fun _ => zero_le_one) h1 h2

/-- A continuous linear functional is polynomially bounded with all derivatives. -/
theorem WB.clm (L : C2 →L[ℝ] ℝ) : WB (fun _ => 1) (fun z => L z) := by
  refine WB.of_each (fun _ => zero_le_one) L.contDiff.contDiffOn fun k => ⟨‖L‖, 1, fun z hz => ?_⟩
  have ht := one_le_of_mem hz
  have hL0 := norm_nonneg L
  rw [iteratedFDerivWithin_of_isOpen k isOpen_Ue hz]
  rcases k with _ | k
  · rw [norm_iteratedFDeriv_zero]
    have hz1 : ‖z‖ ≤ sqNorm z := by
      rw [Prod.norm_def]
      have h1 : ‖z.1‖ ^ 2 ≤ sqNorm z := by
        rw [← Complex.normSq_eq_norm_sq]; unfold sqNorm; linarith [Complex.normSq_nonneg z.2]
      have h2 : ‖z.2‖ ^ 2 ≤ sqNorm z := by
        rw [← Complex.normSq_eq_norm_sq]; unfold sqNorm; linarith [Complex.normSq_nonneg z.1]
      have n1 := norm_nonneg z.1
      have n2 := norm_nonneg z.2
      refine max_le ?_ ?_ <;> nlinarith
    calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ ‖L‖ * sqNorm z := mul_le_mul_of_nonneg_left hz1 hL0
      _ = _ := by ring
  · rw [← norm_iteratedFDeriv_fderiv]
    have e : fderiv ℝ (fun z => L z) = fun _ => L := funext fun x => L.fderiv
    rw [e]
    rcases k with _ | k
    · rw [norm_iteratedFDeriv_zero]
      nlinarith
    · rw [iteratedFDeriv_const_of_ne (by omega)]; simp; positivity

/-- The coordinates of `ℂ²`. -/
noncomputable def crdCLM (i : Fin 4) : C2 →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)] i

theorem WB.re1 : WB (fun _ => 1) (fun z : C2 => z.1.re) := by
  simpa [crdCLM] using WB.clm (crdCLM 0)
theorem WB.im1 : WB (fun _ => 1) (fun z : C2 => z.1.im) := by
  simpa [crdCLM] using WB.clm (crdCLM 1)
theorem WB.re2 : WB (fun _ => 1) (fun z : C2 => z.2.re) := by
  simpa [crdCLM] using WB.clm (crdCLM 2)
theorem WB.im2 : WB (fun _ => 1) (fun z : C2 => z.2.im) := by
  simpa [crdCLM] using WB.clm (crdCLM 3)

theorem WB.add1 {g₁ g₂ : C2 → ℝ} (h1 : WB (fun _ => 1) g₁) (h2 : WB (fun _ => 1) g₂) :
    WB (fun _ => 1) (fun z => g₁ z + g₂ z) := h1.add (fun _ => zero_le_one) h2
theorem WB.sub1 {g₁ g₂ : C2 → ℝ} (h1 : WB (fun _ => 1) g₁) (h2 : WB (fun _ => 1) g₂) :
    WB (fun _ => 1) (fun z => g₁ z - g₂ z) := h1.sub (fun _ => zero_le_one) h2
theorem WB.const1 (c : ℝ) : WB (fun _ => 1) (fun _ : C2 => c) := WB.const c

/-- `|z|²` is polynomially bounded with all derivatives. -/
theorem WB.tt : WB (fun _ => 1) sqNorm := by
  have h := ((WB.re1.mul1 WB.re1).add1 (WB.im1.mul1 WB.im1)).add1
    ((WB.re2.mul1 WB.re2).add1 (WB.im2.mul1 WB.im2))
  refine h.congr fun z _ => ?_
  simp only [AHEndModel.sqNorm, Complex.normSq_apply]

/-- Composition `f(|z|²)` with a one-variable function whose derivatives are bounded by `C t^N ρ(t)`
on `t > 4` (Faà di Bruno). -/
theorem WB.comp1 {ρ : ℝ → ℝ} (hρ : ∀ t, 0 ≤ ρ t) {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ioi 4))
    (hb : ∀ k, ∃ C : ℝ, ∃ N : ℕ, ∀ t ∈ Ioi (4 : ℝ), |iteratedDeriv k f t| ≤ C * t ^ N * ρ t) :
    WB ρ (fun z => f (sqNorm z)) := by
  have hs := WB.tt
  have hcd : ContDiffOn ℝ ∞ (fun z => f (sqNorm z)) Ue := hf.comp hs.1 (fun z hz => hz)
  refine WB.of_each hρ hcd fun k => ?_
  obtain ⟨Cf, Nf, hCf, bf⟩ := uniformize (Ioi (4 : ℝ)) id ρ
    (fun t ht => by have : (4 : ℝ) < t := ht; simp only [id]; linarith) (fun t _ => hρ t)
    (fun i t => |iteratedDeriv i f t|) hb k
  obtain ⟨Cs, Ns, hCs, bs⟩ := hs.2 k
  refine ⟨k ! * Cf * (max 1 Cs) ^ k, Nf + Ns * k, fun z hz => ?_⟩
  have ht4 : 4 < sqNorm z := hz
  have h1 := one_le_of_mem hz
  set t := sqNorm z with ht
  set D := max 1 Cs * t ^ Ns with hDdef
  have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ h1)
  have key := norm_iteratedFDerivWithin_comp_le (g := f) (f := sqNorm) (t := Ioi 4) (s := Ue) (x := z)
    (n := k) hf hs.1 le_inf (uniqueDiffOn_Ioi 4) uniqueDiffOn_Ue (fun z hz => hz) hz
    (C := Cf * t ^ Nf * ρ t) (D := D) (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi ht4, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
        Real.norm_eq_abs]
      exact bf i hi t ht4)
    (fun i hi1 hi => by
      refine (bs i hi z hz).trans ?_
      calc Cs * t ^ Ns * 1 ≤ D := by
            rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ ≤ D ^ i := le_self_pow₀ hD1 (by omega))
  refine (show ‖iteratedFDerivWithin ℝ k (fun z => f (sqNorm z)) Ue z‖ ≤ _ from key).trans (le_of_eq ?_)
  rw [hDdef, mul_pow, ← pow_mul, pow_add]; ring

/-- `1/|z|²` is polynomially bounded with all derivatives. -/
theorem WB.inv : WB (fun _ => 1) (fun z => (sqNorm z)⁻¹) := by
  refine WB.comp1 (f := Inv.inv) (fun _ => zero_le_one)
    ((contDiffOn_inv ℝ (n := ∞)).mono fun t ht => by
      have : (4 : ℝ) < t := ht; simp only [mem_compl_iff, mem_singleton_iff]; linarith) fun k => ?_
  refine ⟨k !, 0, fun t ht => ?_⟩
  have ht4 : (4 : ℝ) < t := ht
  rw [iteratedDeriv_eq_iterate, iter_deriv_inv]
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
    abs_of_pos (zpow_pos (by linarith) _)]
  have : t ^ (-1 - k : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by omega)
  have hf : (0 : ℝ) ≤ k ! := by positivity
  simpa using mul_le_mul_of_nonneg_left this hf

/-- Polynomial times `e^{−t}` is at most a constant times `e^{−t/2}`. -/
theorem pow_mul_exp_le (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ N * Real.exp (-t) ≤ 2 ^ N * N ! * Real.exp (-(1 / 2) * t) := by
  have h := Real.pow_div_factorial_le_exp (x := t / 2) (by positivity) N
  have hf : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
  have h2 : t ^ N ≤ 2 ^ N * N ! * Real.exp (t / 2) := by
    rw [div_le_iff₀ hf, div_pow] at h
    have : t ^ N = 2 ^ N * (t ^ N / 2 ^ N) := by field_simp
    rw [this]
    have h3 : 0 ≤ (2 : ℝ) ^ N := by positivity
    nlinarith
  have e : Real.exp (-(1 / 2) * t) = Real.exp (t / 2) * Real.exp (-t) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have := Real.exp_pos (-t)
  nlinarith

/-- Turning a `WB (e^{−t})` bound into the lemma's form `C e^{−t/2}` for the global `iteratedFDeriv`. -/
theorem WB.final {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g₁ : C2 → F}
    (h : WB (fun t => Real.exp (-t)) g₁) (n : ℕ) :
    ∃ C : ℝ, ∀ z : C2, 4 < sqNorm z →
      ‖iteratedFDeriv ℝ n g₁ z‖ ≤ C * Real.exp (-(1 / 2) * sqNorm z) := by
  obtain ⟨C, N, hC, b⟩ := h.2 n
  refine ⟨C * (2 ^ N * N !), fun z hz => ?_⟩
  have hz' : z ∈ Ue := hz
  rw [← iteratedFDerivWithin_of_isOpen n isOpen_Ue hz']
  refine (b n le_rfl z hz').trans ?_
  have := pow_mul_exp_le N (show 0 ≤ sqNorm z by linarith)
  calc C * sqNorm z ^ N * Real.exp (-sqNorm z) = C * (sqNorm z ^ N * Real.exp (-sqNorm z)) := by ring
    _ ≤ C * (2 ^ N * N ! * Real.exp (-(1 / 2) * sqNorm z)) := mul_le_mul_of_nonneg_left this hC
    _ = _ := by ring

end EinsteinSmallDiameter.AHClassical.ModelD10Aux1
