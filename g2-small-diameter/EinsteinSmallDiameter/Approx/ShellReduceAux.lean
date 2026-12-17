import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Bounded jets on open sets (helper for `ShellReduce.lean`)

`JB n s f c` : `f` is `Cⁿ` on `s` and all derivatives of order `≤ n` are bounded by `c` on `s`.
Closure properties (derivative, bilinear maps, composition) used by the isometry-transfer and
chain-rule lemmas of `ShellReduce.lean`.
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux

variable {D V W Z : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- `f` is `Cⁿ` on `s` and its derivatives of order `≤ n` are bounded by `c`. -/
def JB (n : ℕ) (s : Set D) (f : D → V) (c : ℝ) : Prop :=
  ContDiffOn ℝ n f s ∧ ∀ i ≤ n, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ c

theorem JB.mono {n m : ℕ} {s : Set D} {f : D → V} {c c' : ℝ} (h : JB n s f c) (hn : m ≤ n)
    (hc : c ≤ c') : JB m s f c' :=
  ⟨h.1.of_le (by exact_mod_cast hn), fun i hi x hx ↦ (h.2 i (hi.trans hn) x hx).trans hc⟩

theorem JB.subset {n : ℕ} {s t : Set D} {f : D → V} {c : ℝ} (h : JB n s f c) (hts : t ⊆ s)
    (ht : IsOpen t) (hs : IsOpen s) : JB n t f c :=
  ⟨h.1.mono hts, fun i hi x hx ↦ h.2 i hi x (hts hx)⟩

theorem JB.norm0 {n : ℕ} {s : Set D} {f : D → V} {c : ℝ} (h : JB n s f c) {x : D} (hx : x ∈ s) :
    ‖f x‖ ≤ c := by
  have := h.2 0 (Nat.zero_le _) x hx
  simpa using this

theorem JB.norm_it {n : ℕ} {s : Set D} {f : D → V} {c : ℝ} (h : JB n s f c) {x : D} (hx : x ∈ s)
    {i : ℕ} (hi : i ≤ n) : ‖iteratedFDeriv ℝ i f x‖ ≤ c := h.2 i hi x hx

theorem JB.fderiv {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → V} {c : ℝ} (h : JB (n + 1) s f c) :
    JB n s (_root_.fderiv ℝ f) c := by
  refine ⟨h.1.fderiv_of_isOpen hs (by exact_mod_cast le_rfl), fun i hi x hx ↦ ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  exact h.2 (i + 1) (by omega) x hx

/-- Conversely: bounds on `f` and on `fderiv f` give bounds on `f` one order higher. -/
theorem JB.of_fderiv {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → V} {c c₀ : ℝ}
    (hf : ContDiffOn ℝ (n + 1 : ℕ) f s) (h0 : ∀ x ∈ s, ‖f x‖ ≤ c₀)
    (h : JB n s (_root_.fderiv ℝ f) c) : JB (n + 1) s f (max c c₀) := by
  refine ⟨hf, fun i hi x hx ↦ ?_⟩
  rcases i with _ | i
  · simpa using (h0 x hx).trans (le_max_right _ _)
  · rw [← norm_iteratedFDeriv_fderiv]
    exact (h.2 i (by omega) x hx).trans (le_max_left _ _)

theorem JB.const {n : ℕ} (s : Set D) (v : V) : JB n s (fun _ ↦ v) ‖v‖ := by
  refine ⟨contDiffOn_const, fun i hi x hx ↦ ?_⟩
  rcases i with _ | i
  · simp
  · simp [iteratedFDeriv_const_of_ne]

theorem JB.add {n : ℕ} {s : Set D} (hs : IsOpen s) {f g : D → V} {c₁ c₂ : ℝ} (hf : JB n s f c₁)
    (hg : JB n s g c₂) : JB n s (fun x ↦ f x + g x) (c₁ + c₂) := by
  refine ⟨hf.1.add hg.1, fun i hi x hx ↦ ?_⟩
  have h1 : iteratedFDeriv ℝ i (fun x ↦ f x + g x) x = iteratedFDeriv ℝ i f x + iteratedFDeriv ℝ i g x :=
    iteratedFDeriv_add_apply ((hf.1.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
      ((hg.1.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
  rw [h1]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 i hi x hx) (hg.2 i hi x hx))

theorem JB.sub {n : ℕ} {s : Set D} (hs : IsOpen s) {f g : D → V} {c₁ c₂ : ℝ} (hf : JB n s f c₁)
    (hg : JB n s g c₂) : JB n s (fun x ↦ f x - g x) (c₁ + c₂) := by
  refine ⟨hf.1.sub hg.1, fun i hi x hx ↦ ?_⟩
  have h1 : iteratedFDeriv ℝ i (fun x ↦ f x - g x) x = iteratedFDeriv ℝ i f x - iteratedFDeriv ℝ i g x :=
    iteratedFDeriv_sub_apply ((hf.1.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
      ((hg.1.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
  rw [h1]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 i hi x hx) (hg.2 i hi x hx))

theorem JB.smul_const {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → V} {c : ℝ} (hf : JB n s f c)
    (a : ℝ) : JB n s (fun x ↦ a • f x) (|a| * c) := by
  refine ⟨hf.1.const_smul a, fun i hi x hx ↦ ?_⟩
  have h1 : iteratedFDeriv ℝ i (fun x ↦ a • f x) x = a • iteratedFDeriv ℝ i f x :=
    iteratedFDeriv_const_smul_apply ((hf.1.contDiffAt (hs.mem_nhds hx)).of_le (by exact_mod_cast hi))
  rw [h1, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 i hi x hx) (abs_nonneg _)

theorem JB.clm {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → V} {c : ℝ} (hf : JB n s f c)
    (L : V →L[ℝ] W) : JB n s (fun x ↦ L (f x)) (‖L‖ * c) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun i hi x hx ↦ ?_⟩
  have := L.norm_iteratedFDeriv_comp_left ((hf.1.contDiffAt (hs.mem_nhds hx))) (n := i)
    (by exact_mod_cast hi)
  exact this.trans (mul_le_mul_of_nonneg_left (hf.2 i hi x hx) (norm_nonneg _))

theorem JB.bilin {n : ℕ} {s : Set D} (hs : IsOpen s) {f : D → V} {g : D → W} {c₁ c₂ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (B : V →L[ℝ] W →L[ℝ] Z) (hf : JB n s f c₁) (hg : JB n s g c₂) :
    JB n s (fun x ↦ B (f x) (g x)) (‖B‖ * 2 ^ n * c₁ * c₂) := by
  have hcd : ContDiffOn ℝ n (fun x ↦ B (f x) (g x)) s :=
    B.isBoundedBilinearMap.contDiff.comp_contDiffOn (hf.1.prodMk hg.1)
  refine ⟨hcd, ?_⟩
  intro i hi x hx
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear hf.1 hg.1 hs.uniqueDiffOn hx
    (n := i) (by exact_mod_cast hi)
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  refine h.trans ?_
  have hsum : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * ‖iteratedFDerivWithin ℝ k f s x‖ *
      ‖iteratedFDerivWithin ℝ (i - k) g s x‖ ≤ ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * c₁ * c₂ := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk' : k ≤ i := by simpa [Nat.lt_succ_iff] using hk
    rw [iteratedFDerivWithin_of_isOpen _ hs hx, iteratedFDerivWithin_of_isOpen _ hs hx]
    have a1 := hf.2 k (hk'.trans hi) x hx
    have a2 := hg.2 (i - k) (by omega) x hx
    have : (0 : ℝ) ≤ i.choose k := Nat.cast_nonneg _
    gcongr
  have h2 : ∑ k ∈ Finset.range (i + 1), (i.choose k : ℝ) * c₁ * c₂ = 2 ^ i * c₁ * c₂ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
  have h3 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
  have hB := norm_nonneg B
  refine (mul_le_mul_of_nonneg_left (hsum.trans h2.le) hB).trans ?_
  have step2 : ‖B‖ * (2 ^ i * c₁ * c₂) ≤ ‖B‖ * (2 ^ n * c₁ * c₂) := by gcongr
  linarith [step2]

/-- Composition with a `Cⁿ` map on an open set, derivatives of the outer map bounded along the image. -/
theorem JB.comp {n : ℕ} {s : Set D} {t : Set V} (hs : IsOpen s) (ht : IsOpen t) {g : V → W}
    {f : D → V} {d C : ℝ} (hg : ContDiffOn ℝ n g t) (hf : JB n s f d) (hmaps : Set.MapsTo f s t)
    (hC0 : 0 ≤ C) (hC : ∀ x ∈ s, ∀ i ≤ n, ‖iteratedFDeriv ℝ i g (f x)‖ ≤ C) :
    JB n s (fun x ↦ g (f x)) (n.factorial * C * (max d 1) ^ n) := by
  refine ⟨hg.comp hf.1 hmaps, fun i hi x hx ↦ ?_⟩
  have hD1 : 1 ≤ max d 1 := le_max_right _ _
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := i) (N := n) hg hf.1
    (by exact_mod_cast hi) ht.uniqueDiffOn hs.uniqueDiffOn hmaps hx (C := C) (D := max d 1)
    (fun j hj ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ ht (hmaps hx)]
      exact hC x hx j (hj.trans hi))
    (fun j hj1 hjn ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ hs hx]
      exact (hf.2 j (hjn.trans hi) x hx).trans ((le_max_left _ _).trans
        (le_self_pow₀ hD1 (by omega))))
  rw [iteratedFDerivWithin_of_isOpen _ hs hx] at h
  refine h.trans ?_
  have h1 : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have h2 : (max d 1) ^ i ≤ (max d 1) ^ n := pow_le_pow_right₀ hD1 hi
  calc (i.factorial : ℝ) * C * (max d 1) ^ i ≤ n.factorial * C * (max d 1) ^ n := by gcongr
