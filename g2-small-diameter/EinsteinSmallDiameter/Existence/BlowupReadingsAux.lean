import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Bases
import EinsteinSmallDiameter.Existence.GenericArzela

/-!
# Helpers for `BlowupReadings.lean` (generic gluing of local `C¹` limits)

* `blowupReadings_diag` — diagonal extraction for countably many subsequence properties;
* `blowupReadings_eq_of_close` — two limits of sequences that are asymptotically close are equal;
* `blowupReadings_local` — one local `C¹` limit along a given subsequence from `C^{1,α}` bounds.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence

/-- **Diagonal extraction.** If for each `k` the property `P k` of subsequences is stable under
passing to a subsequence and under dropping finitely many initial terms, and every subsequence has
a further subsequence with `P k`, then one subsequence has `P k` for all `k`. -/
theorem blowupReadings_diag (P : ℕ → (ℕ → ℕ) → Prop)
    (hsub : ∀ k (φ : ℕ → ℕ), P k φ → ∀ ψ : ℕ → ℕ, StrictMono ψ → P k (φ ∘ ψ))
    (hshift : ∀ k (φ : ℕ → ℕ) N, P k (fun n => φ (n + N)) → P k φ)
    (hex : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ, StrictMono ψ ∧ P k (φ ∘ ψ)) :
    ∃ φ, StrictMono φ ∧ ∀ k, P k φ := by
  choose! ψ hψ using hex
  let φs : ℕ → (ℕ → ℕ) := fun k => Nat.rec id (fun k f => f ∘ ψ k f) k
  have hφs_succ : ∀ k, φs (k + 1) = φs k ∘ ψ k (φs k) := fun k => rfl
  have hmono : ∀ k, StrictMono (φs k) := by
    intro k
    induction k with
    | zero => exact strictMono_id
    | succ k ih => rw [hφs_succ]; exact ih.comp (hψ k _ ih).1
  have hP : ∀ k, P k (φs (k + 1)) := fun k => by
    rw [hφs_succ]; exact (hψ k _ (hmono k)).2
  have hrange : ∀ k n, k ≤ n → ∃ χ : ℕ → ℕ, StrictMono χ ∧ φs n = φs k ∘ χ := by
    intro k n hkn
    induction n, hkn using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ n hkn ih =>
      obtain ⟨χ, hχ, he⟩ := ih
      exact ⟨χ ∘ ψ n (φs n), hχ.comp (hψ n _ (hmono n)).1, by rw [hφs_succ, he]; rfl⟩
  set d : ℕ → ℕ := fun n => φs n n with hd
  have hdmono : StrictMono d := by
    apply strictMono_nat_of_lt_succ
    intro n
    simp only [hd, hφs_succ, Function.comp]
    have h1 : n + 1 ≤ ψ n (φs n) (n + 1) := (hψ n _ (hmono n)).1.id_le (n + 1)
    exact (hmono n) (by omega)
  refine ⟨d, hdmono, fun k => ?_⟩
  apply hshift k d (k + 1)
  have hex2 : ∀ j, ∃ a, φs (k + 1) a = d (j + (k + 1)) := by
    intro j
    obtain ⟨χ, -, he⟩ := hrange (k + 1) (j + (k + 1)) (by omega)
    exact ⟨χ (j + (k + 1)), by simp [hd, he]⟩
  choose m hm using hex2
  have hmm : StrictMono m := by
    apply strictMono_nat_of_lt_succ
    intro j
    have : φs (k + 1) (m j) < φs (k + 1) (m (j + 1)) := by
      rw [hm, hm]; exact hdmono (show j + (k + 1) < j + 1 + (k + 1) by omega)
    exact (hmono (k + 1)).lt_iff_lt.1 this
  have := hsub k _ (hP k) m hmm
  convert this using 1
  funext j
  simp [hm]

/-- Two limits of asymptotically close sequences coincide. -/
theorem blowupReadings_eq_of_close {G : Type*} [NormedAddCommGroup G] (a b : G) (x y : ℕ → G)
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (hx : ∀ ε > 0, ∀ᶠ n in atTop, ‖x n - a‖ ≤ ε)
    (hy : ∀ ε > 0, ∀ᶠ n in atTop, ‖y n - b‖ ≤ ε) (hxy : ∀ᶠ n in atTop, ‖x n - y n‖ ≤ e n) :
    a = b := by
  refine eq_of_forall_dist_le fun ε hε => ?_
  have h3 : (0:ℝ) < ε / 3 := by positivity
  obtain ⟨n, ⟨h1, h2⟩, h3', h4⟩ := (((hx _ h3).and (hy _ h3)).and (hxy.and
    (he.eventually (ge_mem_nhds h3)))).exists
  rw [dist_eq_norm]
  calc ‖a - b‖ = ‖-(x n - a) + (x n - y n) + (y n - b)‖ := by congr 1; abel
    _ ≤ ‖-(x n - a)‖ + ‖x n - y n‖ + ‖y n - b‖ := norm_add₃_le
    _ ≤ ε := by rw [norm_neg]; linarith

/-- A local `C¹` limit, along a subsequence of a given strictly monotone `φ`, of functions bounded in
`C^{1,α}(B)` for all large `n` (from `exists_subseq_tendsto_C1`). -/
theorem blowupReadings_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {B : Set E7} (hB : IsOpen B) {α : ℝ≥0} (hα : 0 < α)
    (g : ℕ → E7 → F)
    (hg : ∃ C : ℝ≥0, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (g n) B ∧
      (∀ p ∈ B, ‖g n p‖ ≤ C ∧ ‖fderiv ℝ (g n) p‖ ≤ C) ∧ HolderOnWith C α (fderiv ℝ (g n)) B)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : E7 → F, ContDiffOn ℝ 1 v B ∧
      ∀ K ⊆ B, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ K,
        ‖g (φ (ψ n)) p - v p‖ ≤ ε ∧ ‖fderiv ℝ (g (φ (ψ n))) p - fderiv ℝ v p‖ ≤ ε := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hC)
  obtain ⟨ψ, v, hψ, hv, hl1, hl2⟩ := exists_subseq_tendsto_C1 hB hα
    (fun m => g (φ (m + N))) (fun m => (hN (m + N) (by omega)).1)
    (fun K hKB _ => ⟨C, fun m => ⟨fun p hp => (hN (m + N) (by omega)).2.1 p (hKB hp),
      (hN (m + N) (by omega)).2.2.mono hKB⟩⟩)
  refine ⟨fun m => ψ m + N, fun a b h => by simpa using hψ h, v, hv, fun K hKB hK ε hε => ?_⟩
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hB).1 hl1 K hKB hK
  have h2 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hB).1 hl2 K hKB hK
  rw [Metric.tendstoUniformlyOn_iff] at h1 h2
  filter_upwards [h1 ε hε, h2 ε hε] with n a b p hp
  refine ⟨?_, ?_⟩
  · have := a p hp
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  · have := b p hp
    rw [dist_comm, dist_eq_norm] at this
    exact this.le


end Existence
end EinsteinSmallDiameter
