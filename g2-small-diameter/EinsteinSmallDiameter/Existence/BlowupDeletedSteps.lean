import EinsteinSmallDiameter.Existence.BlowupDeleted
import TauCeti.Topology.ContinuousMap.Ascoli
import EinsteinSmallDiameter.Existence.BlowupDeletedAux1
import EinsteinSmallDiameter.Existence.BlowupDeletedAux2
import EinsteinSmallDiameter.Existence.BlowupDeletedAux3

/-!
# Decomposition of `deleted_set_subseq`

Route: the distance functions `dist(·, L_n)` are `1`-Lipschitz, so a subsequence converges locally
uniformly to some `g` (`infDist_subseq`); a locally uniform limit of distance functions is the distance
to its zero set `Z` (`infDist_limit_eq`); `Z` is the union of a `DeletedFamily` with the same bound `N`,
namely the MAXIMAL affine subspaces contained in `Z` (`zeroSet_deletedFamily`, using the compactness of
single affine subspaces `affine_subseq`). `deleted_set_subseq'` follows from these lemmas.
-/

open scoped Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

/-- **Lemma (Arzelà–Ascoli for distance functions).** If `dist(0, A n) ≤ Dd`, a subsequence of
`dist(·, A n)` converges locally uniformly on `ℝ⁷`. Proof: the functions are `1`-Lipschitz
(`Metric.lipschitz_infDist_pt`) and bounded by `‖p‖ + Dd` at `p` (`infDist_le_infDist_add_dist`);
Arzelà–Ascoli on `closedBall 0 j` (`BoundedContinuousFunction.arzela_ascoli` or Tau Ceti's
`exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn`, as in `GenericArzela.lean`) and a
diagonal over `j`; `tendstoLocallyUniformly_iff_forall_isCompact`. -/
theorem infDist_subseq (A : ℕ → Set E7) (Dd : ℝ) (h0 : ∀ n, infDist (0 : E7) (A n) ≤ Dd) :
    ∃ (φ : ℕ → ℕ) (g : E7 → ℝ), StrictMono φ ∧
      TendstoLocallyUniformly (fun n (p : E7) => infDist p (A (φ n))) g atTop := by
  have hlip : ∀ n, LipschitzWith 1 (fun p : E7 => infDist p (A n)) := fun n =>
    LipschitzWith.of_le_add_mul 1 (fun x y => by
      have := infDist_le_infDist_add_dist (x := x) (y := y) (s := A n)
      simp only [NNReal.coe_one, one_mul]; exact this)
  have hequi : EquicontinuousOn (fun n (p : E7) => infDist p (A n)) univ := by
    have : UniformEquicontinuous (fun n (p : E7) => infDist p (A n)) :=
      LipschitzWith.uniformEquicontinuous _ 1 hlip
    exact this.equicontinuous.equicontinuousOn _
  have hbd : ∀ x ∈ (univ : Set E7), ∃ Q, IsCompact Q ∧ ∀ n, infDist x (A n) ∈ Q := by
    intro x _
    refine ⟨Icc 0 (‖x‖ + Dd), isCompact_Icc, fun n => ⟨infDist_nonneg, ?_⟩⟩
    have := infDist_le_infDist_add_dist (x := x) (y := (0:E7)) (s := A n)
    have h2 := h0 n
    rw [dist_zero_right] at this
    linarith
  obtain ⟨φ, hφ, g, -, hg⟩ :=
    TauCeti.exists_strictMono_tendstoLocallyUniformlyOn_of_equicontinuousOn isOpen_univ hequi hbd
  refine ⟨φ, g, hφ, ?_⟩
  rwa [tendstoLocallyUniformlyOn_univ] at hg

/-- **Lemma (limits of distance functions).** If `dist(·, A n) → g` locally uniformly with `A n ≠ ∅`,
then the zero set `Z = {g = 0}` is nonempty and `g = dist(·, Z)`. Proof: for `p`, choose
`a_n ∈ A n` with `‖p − a_n‖ ≤ dist(p, A n) + 1/(n+1)` (`exists_dist_lt_of_infDist_lt`); bounded, so a
subsequence converges to `a`; `g(a) = lim dist(a, A n) ≤ lim ‖a − a_n‖ = 0` (uniform convergence on a
compact neighbourhood), so `a ∈ Z` and `dist(p, Z) ≤ ‖p − a‖ = g(p)`; conversely `g` is `1`-Lipschitz
(limit of `1`-Lipschitz functions), so `g(p) ≤ g(z) + ‖p − z‖ = ‖p − z‖` for `z ∈ Z`. Nonempty: the
same construction at `p = 0`. -/
theorem infDist_limit_eq {A : ℕ → Set E7} (hA : ∀ n, (A n).Nonempty) {g : E7 → ℝ}
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (A n)) g atTop) :
    {p | g p = 0}.Nonempty ∧ ∀ p, g p = infDist p {q | g q = 0} := by
  have hpt : ∀ p, Tendsto (fun n => infDist p (A n)) atTop (𝓝 (g p)) := fun p =>
    (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ p)
  have hg0 : ∀ p, 0 ≤ g p := fun p => ge_of_tendsto' (hpt p) (fun n => infDist_nonneg)
  have hgl : ∀ p q, g p ≤ g q + dist p q := by
    intro p q
    have h2 := (hpt q).add_const (dist p q)
    exact le_of_tendsto_of_tendsto (hpt p) h2 (Eventually.of_forall fun n =>
      infDist_le_infDist_add_dist)
  have key : ∀ p, ∃ a, g a = 0 ∧ dist p a ≤ g p := by
    intro p
    have hex : ∀ n, ∃ a ∈ A n, dist p a < infDist p (A n) + 1 / ((n:ℝ) + 1) := fun n =>
      (infDist_lt_iff (hA n)).1 (by
        have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
        linarith)
    choose a haA had using hex
    obtain ⟨R, hR⟩ := (hpt p).bddAbove_range
    have hbdd : ∀ n, a n ∈ closedBall p (R + 1) := by
      intro n
      rw [mem_closedBall]
      have h1 : infDist p (A n) ≤ R := hR ⟨n, rfl⟩
      have h2 : 1 / ((n:ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      rw [dist_comm]
      linarith [had n]
    obtain ⟨b, -, ψ, hψ, hb⟩ := tendsto_subseq_of_bounded (isBounded_closedBall) hbdd
    have hdist : Tendsto (fun n => dist p (a (ψ n))) atTop (𝓝 (dist p b)) :=
      tendsto_const_nhds.dist hb
    have hbp : dist p b ≤ g p := by
      have h1 : Tendsto (fun n => infDist p (A (ψ n)) + 1 / ((ψ n : ℝ) + 1)) atTop (𝓝 (g p + 0)) := by
        refine ((hpt p).comp hψ.tendsto_atTop).add ?_
        have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        exact this.comp hψ.tendsto_atTop
      rw [add_zero] at h1
      exact le_of_tendsto_of_tendsto hdist h1 (Eventually.of_forall fun n => (had _).le)
    have hz : g b = 0 := by
      have h1 : Tendsto (fun n => infDist b (A (ψ n))) atTop (𝓝 (g b)) :=
        (hpt b).comp hψ.tendsto_atTop
      have h2 : Tendsto (fun n => dist b (a (ψ n))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := b)).dist hb
      have : g b ≤ 0 := le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun n =>
        infDist_le_dist_of_mem (haA _))
      exact le_antisymm this (hg0 b)
    exact ⟨b, hz, hbp⟩
  obtain ⟨a0, ha0, -⟩ := key 0
  refine ⟨⟨a0, ha0⟩, fun p => ?_⟩
  apply le_antisymm
  · exact (le_infDist ⟨a0, ha0⟩).2 (fun z hz => by
      have := hgl p z
      have hz' : g z = 0 := hz
      linarith)
  · obtain ⟨a, ha, hpa⟩ := key p
    exact (infDist_le_dist_of_mem (x := p) (s := {q | g q = 0}) ha).trans hpa

/-- **Lemma (compactness of single affine subspaces).** Nonempty affine subspaces `P n` of `ℝ⁷` of
codimension `≥ 2` with `dist(0, P n) ≤ r` have a subsequence and a nonempty affine subspace `P` of
codimension `≥ 2` with `dist(·, P_{φ n}) → dist(·, P)` locally uniformly.
Proof: `P n = o_n + V_n` with `o_n` the point nearest `0` (`‖o_n‖ ≤ r`) and `π_n` the orthogonal
projection onto `V_n` (`Submodule.starProjection` / `orthogonalProjection`); then
`dist(p, P n) = ‖(1 − π_n)(p − o_n)‖` (`EuclideanGeometry`/`AffineSubspace` distance to an affine
subspace via orthogonal projection). `(π_n, o_n)` lie in the compact set of idempotent self-adjoint
operators of norm `≤ 1` times `closedBall 0 r`; take a convergent subsequence `(π, o)`; `π` is an
orthogonal projection, `P := o + range π`, `rank π = trace π = lim rank π_n` (trace continuous), so the
codimension bound passes; the formula is jointly continuous, hence uniform convergence on compacts. -/
theorem affine_subseq (P : ℕ → AffineSubspace ℝ E7) (r : ℝ)
    (hne : ∀ n, (P n : Set E7).Nonempty) (hcodim : ∀ n, Module.finrank ℝ (P n).direction + 2 ≤ 7)
    (h0 : ∀ n, infDist (0 : E7) (P n : Set E7) ≤ r) :
    ∃ (φ : ℕ → ℕ) (Q : AffineSubspace ℝ E7), StrictMono φ ∧ (Q : Set E7).Nonempty ∧
      Module.finrank ℝ Q.direction + 2 ≤ 7 ∧
      TendstoLocallyUniformly (fun n (p : E7) => infDist p (P (φ n) : Set E7))
        (fun p => infDist p (Q : Set E7)) atTop := by
  obtain ⟨φ, Q, hφ, hQ, hdim, hQc⟩ := dA_affine_subseq 5 P r hne
    (fun n => by have := hcodim n; omega) h0
  exact ⟨φ, Q, hφ, hQ, by omega, hQc⟩

/-- **Lemma (the zero set is a deleted family), with the hypothesis `hne`:** every
`deletedSet (𝓕 n)` is nonempty. (The hypothesis `hne` is needed:
`𝓕 n = ∅` gives `g = 0`, `{g = 0} = univ`, which is not a `DeletedFamily` union.)
Route: `dD_local_cover` (`BlowupDeletedAux3`) gives, for each `x`, at most `N` limit planes covering
`{g = 0} ∩ B(x,1)`; the family is the set of maximal affine subspaces inside `{g = 0}`; counting and
codimension by `dB_cover_aff` (`BlowupDeletedAux2`): a plane meeting `B(x,1)` inside the cover lies in
one limit plane, hence equals it by maximality. -/
theorem zeroSet_deletedFamily' (N : ℕ) (𝓕 : ℕ → Set (AffineSubspace ℝ E7))
    (hcodim : ∀ n, ∀ P ∈ 𝓕 n, Module.finrank ℝ P.direction + 2 ≤ 7)
    (hfin : ∀ n, ∀ x : E7, {P ∈ 𝓕 n | ((P : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {P ∈ 𝓕 n | ((P : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ N)
    (hne : ∀ n, (deletedSet (𝓕 n)).Nonempty)
    {g : E7 → ℝ}
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (deletedSet (𝓕 n))) g atTop) :
    ∃ 𝓕l : Set (AffineSubspace ℝ E7), DeletedFamily 𝓕l N ∧ deletedSet 𝓕l = {p | g p = 0} := by
  classical
  have hpt : ∀ p, Tendsto (fun n => infDist p (⋃ P ∈ 𝓕 n, (P : Set E7))) atTop (𝓝 (g p)) :=
    fun p => (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (mem_univ p)
  have hloc : ∀ x : E7, ∃ S : Finset (AffineSubspace ℝ E7), S.card ≤ N ∧
      (∀ Q ∈ S, (Q : Set E7).Nonempty ∧ Module.finrank ℝ Q.direction ≤ 5 ∧ ∀ p ∈ Q, g p = 0) ∧
      ∀ z, g z = 0 → dist z x < 1 → ∃ Q ∈ S, z ∈ Q := fun x =>
    dD_local_cover 5 N x 𝓕 (fun n P hP => by have := hcodim n P hP; omega) (fun n => hfin n x)
      (fun n => hne n) hpt
  choose S hScard hSprop hScover using hloc
  set Z : Set E7 := {p | g p = 0} with hZ
  let 𝓕l : Set (AffineSubspace ℝ E7) := {Q | (Q : Set E7).Nonempty ∧ (Q : Set E7) ⊆ Z ∧
    ∀ Q' : AffineSubspace ℝ E7, (Q' : Set E7) ⊆ Z → Q ≤ Q' → Q' ≤ Q}
  -- key: a maximal plane through a point near x is a member of S x
  have hK : ∀ Q ∈ 𝓕l, ∀ o ∈ Q, ∀ x : E7, dist o x < 1 → ∃ A ∈ S x, Q = A := by
    intro Q hQ o ho x hox
    obtain ⟨-, hQZ, hmax⟩ := hQ
    obtain ⟨A, hAS, hQA⟩ := dB_cover_aff Q o ho (1 - dist o x) (by linarith) (S x) (by
      intro q hq hqo
      refine hScover x q (hQZ hq) ?_
      calc dist q x ≤ dist q o + dist o x := dist_triangle _ _ _
        _ < 1 := by linarith)
    refine ⟨A, hAS, le_antisymm hQA (hmax A (fun p hp => (hSprop x A hAS).2.2 p hp) hQA)⟩
  have hfr : ∀ A : AffineSubspace ℝ E7, (A : Set E7).Nonempty → (A : Set E7) ⊆ Z →
      ∃ Q ∈ 𝓕l, A ≤ Q := by
    intro A hA hAZ
    let C : Set (AffineSubspace ℝ E7) := {Q | A ≤ Q ∧ (Q : Set E7) ⊆ Z}
    have hCne : C.Nonempty := ⟨A, le_rfl, hAZ⟩
    obtain ⟨Q, hQC, hQmin⟩ := (measure (fun Q : AffineSubspace ℝ E7 =>
      Module.finrank ℝ E7 - Module.finrank ℝ Q.direction)).wf.has_min C hCne
    have hQne : (Q : Set E7).Nonempty := by
      obtain ⟨p, hp⟩ := hA; exact ⟨p, hQC.1 hp⟩
    refine ⟨Q, ⟨hQne, hQC.2, fun Q' hQ'Z hQQ' => ?_⟩, hQC.1⟩
    by_contra hnle
    have hlt : Q < Q' := lt_of_le_of_ne hQQ' (fun h => hnle (h ▸ le_rfl))
    have h1 := AffineSubspace.direction_lt_of_nonempty hlt hQne
    have h2 := Submodule.finrank_lt_finrank_of_lt h1
    have h3 := Q'.direction.finrank_le
    refine hQmin Q' ⟨hQC.1.trans hQQ', hQ'Z⟩ ?_
    show Module.finrank ℝ E7 - Module.finrank ℝ Q'.direction < Module.finrank ℝ E7 - Module.finrank ℝ Q.direction
    omega
  refine ⟨𝓕l, ⟨fun Q hQ => ⟨hQ.1, ?_⟩, fun x => ?_⟩, ?_⟩
  · obtain ⟨o, ho⟩ := hQ.1
    obtain ⟨A, hAS, rfl⟩ := hK Q hQ o ho o (by simp)
    have := (hSprop o Q hAS).2.1
    omega
  · have hsub : {Q ∈ 𝓕l | ((Q : Set E7) ∩ ball x 1).Nonempty} ⊆ ((S x : Finset _) : Set (AffineSubspace ℝ E7)) := by
      rintro Q ⟨hQ, o, hoQ, hox⟩
      obtain ⟨A, hAS, rfl⟩ := hK Q hQ o hoQ x (mem_ball.1 hox)
      exact hAS
    refine ⟨(S x).finite_toSet.subset hsub, ?_⟩
    calc _ ≤ ((S x : Finset _) : Set (AffineSubspace ℝ E7)).ncard :=
          Set.ncard_le_ncard hsub (S x).finite_toSet
      _ = (S x).card := Set.ncard_coe_finset _
      _ ≤ N := hScard x
  · ext z
    constructor
    · intro hz
      obtain ⟨Q, hQ, hzQ⟩ := Set.mem_iUnion₂.1 hz
      exact hQ.2.1 hzQ
    · intro hz
      obtain ⟨A, hAS, hzA⟩ := hScover z z hz (by simp)
      obtain ⟨Q, hQ, hAQ⟩ := hfr A (hSprop z A hAS).1 (fun p hp => (hSprop z A hAS).2.2 p hp)
      exact Set.mem_iUnion₂.2 ⟨Q, hQ, hAQ hzA⟩

/-- **`deleted_set_subseq`, proved from the lemmas of this file.** -/
theorem deleted_set_subseq' (N : ℕ) (Dd : ℝ) (𝓕 : ℕ → Set (AffineSubspace ℝ E7))
    (hcodim : ∀ n, ∀ P ∈ 𝓕 n, Module.finrank ℝ P.direction + 2 ≤ 7)
    (hfin : ∀ n, ∀ x : E7, {P ∈ 𝓕 n | ((P : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {P ∈ 𝓕 n | ((P : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ N)
    (hne : ∀ n, (deletedSet (𝓕 n)).Nonempty) (h0 : ∀ n, infDist (0 : E7) (deletedSet (𝓕 n)) ≤ Dd) :
    ∃ (φ : ℕ → ℕ) (𝓕l : Set (AffineSubspace ℝ E7)), StrictMono φ ∧ DeletedFamily 𝓕l N ∧
      (deletedSet 𝓕l).Nonempty ∧
      TendstoLocallyUniformly (fun n (p : E7) => infDist p (deletedSet (𝓕 (φ n))))
        (fun p => infDist p (deletedSet 𝓕l)) atTop := by
  obtain ⟨φ, g, hφ, hg⟩ := infDist_subseq (fun n => deletedSet (𝓕 n)) Dd h0
  obtain ⟨hZ, hgZ⟩ := infDist_limit_eq (A := fun n => deletedSet (𝓕 (φ n))) (fun n => hne (φ n)) hg
  obtain ⟨𝓕l, hfam, hset⟩ := zeroSet_deletedFamily' N (fun n => 𝓕 (φ n)) (fun n => hcodim (φ n))
    (fun n => hfin (φ n)) (fun n => hne (φ n)) hg
  refine ⟨φ, 𝓕l, hφ, hfam, by rw [hset]; exact hZ, ?_⟩
  have hfun : g = fun p => infDist p (deletedSet 𝓕l) := by
    funext p; rw [hset]; exact hgZ p
  rw [← hfun]
  exact hg

end Existence
end EinsteinSmallDiameter
