import EinsteinSmallDiameter.Existence.BlowupHyps

/-!
# Limits of deleted sets and of group representatives

No limit `FlatModel` is built. What the blow-up argument
needs from the models is: a limit family `𝓕` of affine subspaces (for `flat_liouville` on `ℝ⁷`) with
`dist(·, L_n) → dist(·, L)` locally uniformly; unboundedness of `dist(·, L)` for uncapped models
(from (A7)); and, for capped models, one limit translation part per element of `Fg` (from (A6)).

Lemma: `deleted_set_subseq`. Proved: `unbounded_of_rate`, `allowed_reps_subseq`, `deletedSet_eq_L`.
-/

open scoped Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models

/-- The union `L = ⋃ 𝓕` of a family of affine subspaces of `ℝ⁷`. -/
noncomputable def deletedSet (𝓕 : Set (AffineSubspace ℝ E7)) : Set E7 := ⋃ P ∈ 𝓕, (P : Set E7)

/-- The deleted set of a flat model is `deletedSet` of its components (by definition). -/
theorem deletedSet_eq_L (m : FlatModel) : deletedSet m.comps = m.L := rfl

/-- **The hypotheses of `flat_liouville` on the family** (with `n = 7`): nonempty affine subspaces of
codimension `≥ 2`, at most `N` meeting each open unit ball. -/
def DeletedFamily (𝓕 : Set (AffineSubspace ℝ E7)) (N : ℕ) : Prop :=
  (∀ P ∈ 𝓕, (P : Set E7).Nonempty ∧ Module.finrank ℝ P.direction + 2 ≤ 7) ∧
    ∀ x : E7, {P ∈ 𝓕 | ((P : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {P ∈ 𝓕 | ((P : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ N

/-- **Unboundedness passes to the limit .** If `f n → g` locally uniformly
on `ℝ⁷` and every `f n` reaches the value `T` within the ball of radius `Cu (T + 1)` (amendment (A7)
for `f n = dist(·, L_n)`), then `g` is unbounded above. -/
theorem unbounded_of_rate {f : ℕ → E7 → ℝ} {g : E7 → ℝ} (hfg : TendstoLocallyUniformly f g atTop)
    (Cu : ℝ) (h : ∀ n, ∀ T : ℝ, 0 ≤ T → ∃ p : E7, ‖p‖ ≤ Cu * (T + 1) ∧ T ≤ f n p) :
    ¬ BddAbove (range g) := by
  rintro ⟨B, hB⟩
  set T : ℝ := max B 0 + 2 with hT
  have hT0 : 0 ≤ T := by positivity
  have hK : IsCompact (closedBall (0 : E7) (Cu * (T + 1))) := isCompact_closedBall _ _
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1 hfg) _ hK
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu 1 one_pos).exists
  obtain ⟨p, hp, hTp⟩ := h n T hT0
  have hpK : p ∈ closedBall (0 : E7) (Cu * (T + 1)) := mem_closedBall_zero_iff.2 hp
  have h1 := hn p hpK
  have h2 : g p ≤ B := hB ⟨p, rfl⟩
  rw [Real.dist_eq, abs_lt] at h1
  have : B ≤ max B 0 := le_max_left _ _
  linarith [h1.1, h1.2]

/-- **Limits of group representatives.** Finitely many sequences of vectors
bounded by `Dm` (the translation parts of the representatives of (A6), indexed by a finite type) have
a common convergent subsequence. -/
theorem allowed_reps_subseq {ι : Type*} [Fintype ι] (Dm : ℝ) (b : ℕ → ι → E7)
    (hb : ∀ n a, ‖b n a‖ ≤ Dm) :
    ∃ (φ : ℕ → ℕ) (bl : ι → E7), StrictMono φ ∧
      ∀ a, Tendsto (fun n => b (φ n) a) atTop (𝓝 (bl a)) := by
  have hmem : ∀ n, b n ∈ closedBall (0 : ι → E7) (max Dm 0) := fun n =>
    mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (le_max_right Dm 0)).2 fun a =>
      (hb n a).trans (le_max_left _ _))
  obtain ⟨bl, -, φ, hφ, ht⟩ := tendsto_subseq_of_bounded isBounded_closedBall hmem
  exact ⟨φ, bl, hφ, fun a => (tendsto_pi_nhds.1 ht) a⟩

end Existence
end EinsteinSmallDiameter
