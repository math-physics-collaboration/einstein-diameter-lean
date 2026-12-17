import EinsteinSmallDiameter.Existence.BlowupDeletedAux1
import EinsteinSmallDiameter.Existence.BlowupReadingsAux

/-!
# Helpers for `BlowupDeletedSteps.lean`: limits of finite configurations of affine subspaces

* `dC_config_subseq`: finite sets `M n` of at most `N` nonempty affine subspaces (dimension `≤ d`,
  `dist(0, ·) ≤ r`) have a common subsequence along which the members, enumerated by `Fin m`,
  converge (in the sense of distance functions) to `m` nonempty affine subspaces;
* `dD_local_cover`: if `dist(·, ⋃ 𝓕 n) → g` pointwise (unions nonempty), at most `N` members meet the
  ball `B(x,1)`, then `{g = 0} ∩ B(x,1)` is covered by at most `N` limit planes contained in `{g = 0}`.
-/

open scoped Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- enumeration of a finite set of known cardinality -/
theorem dC_enum {α : Type*} (S : Set α) (hS : S.Finite) (m : ℕ) (hm : S.ncard = m) :
    ∃ e : Fin m → α, S = range e := by
  classical
  have hc : hS.toFinset.card = m := by rw [← hm, Set.ncard_eq_toFinset_card S hS]
  let eq := hS.toFinset.equivFinOfCardEq hc
  refine ⟨fun k => (eq.symm k : α), ?_⟩
  ext a
  constructor
  · intro ha
    exact ⟨eq ⟨a, hS.mem_toFinset.2 ha⟩, by simp⟩
  · rintro ⟨k, rfl⟩
    exact hS.mem_toFinset.1 (eq.symm k).2

theorem dC_config_subseq (d N : ℕ) (r : ℝ) (M : ℕ → Set (AffineSubspace ℝ E))
    (hfin : ∀ n, (M n).Finite) (hcard : ∀ n, (M n).ncard ≤ N)
    (hmem : ∀ n, ∀ P ∈ M n, (P : Set E).Nonempty ∧ Module.finrank ℝ P.direction ≤ d ∧
      infDist (0 : E) (P : Set E) ≤ r) :
    ∃ (φ : ℕ → ℕ) (m : ℕ) (e : ℕ → Fin m → AffineSubspace ℝ E) (Q : Fin m → AffineSubspace ℝ E),
      StrictMono φ ∧ m ≤ N ∧ (∀ n, M (φ n) = range (e n)) ∧
      (∀ k, (Q k : Set E).Nonempty ∧ Module.finrank ℝ (Q k).direction ≤ d) ∧
      ∀ k p, Tendsto (fun n => infDist p (e n k : Set E)) atTop (𝓝 (infDist p (Q k : Set E))) := by
  classical
  -- Step 1: constant cardinality along a subsequence
  obtain ⟨m, hmN, hfreq⟩ : ∃ m, m ≤ N ∧ ∃ᶠ n in atTop, (M n).ncard = m := by
    by_contra hcon
    push Not at hcon
    have : ∀ᶠ n in atTop, ∀ m ∈ Finset.range (N + 1), (M n).ncard ≠ m := by
      rw [Filter.eventually_all_finset]
      intro m hm
      have := hcon m (by simpa [Nat.lt_succ_iff] using hm)
      simpa [Filter.not_frequently] using this
    obtain ⟨n, hn⟩ := this.exists
    exact hn _ (by simpa [Nat.lt_succ_iff] using hcard n) rfl
  obtain ⟨φ0, hφ0, hφ0m⟩ := Filter.extraction_of_frequently_atTop hfreq
  -- enumerations
  choose e0 he0 using fun n => dC_enum (M (φ0 n)) (hfin _) m (hφ0m n)
  -- slots
  let s : ℕ → ℕ → AffineSubspace ℝ E := fun k n => if h : k < m then e0 n ⟨k, h⟩ else ⊤
  let Pr : ℕ → (ℕ → ℕ) → Prop := fun k ψ => k < m → ∃ Q : AffineSubspace ℝ E,
    (Q : Set E).Nonempty ∧ Module.finrank ℝ Q.direction ≤ d ∧
      ∀ p, Tendsto (fun n => infDist p (s k (ψ n) : Set E)) atTop (𝓝 (infDist p (Q : Set E)))
  have hsub : ∀ k (ψ : ℕ → ℕ), Pr k ψ → ∀ χ : ℕ → ℕ, StrictMono χ → Pr k (ψ ∘ χ) := by
    intro k ψ h χ hχ hk
    obtain ⟨Q, h1, h2, h3⟩ := h hk
    exact ⟨Q, h1, h2, fun p => (h3 p).comp hχ.tendsto_atTop⟩
  have hshift : ∀ k (ψ : ℕ → ℕ) K, Pr k (fun n => ψ (n + K)) → Pr k ψ := by
    intro k ψ K h hk
    obtain ⟨Q, h1, h2, h3⟩ := h hk
    exact ⟨Q, h1, h2, fun p => (tendsto_add_atTop_iff_nat (f := fun n => infDist p (s k (ψ n) : Set E)) K).1 (h3 p)⟩
  have hex : ∀ k (ψ : ℕ → ℕ), StrictMono ψ → ∃ χ, StrictMono χ ∧ Pr k (ψ ∘ χ) := by
    intro k ψ hψ
    by_cases hk : k < m
    · have hmemk : ∀ n, (e0 (ψ n) ⟨k, hk⟩ : AffineSubspace ℝ E) ∈ M (φ0 (ψ n)) := by
        intro n; rw [he0]; exact ⟨_, rfl⟩
      obtain ⟨χ, Q, hχ, hQ, hQd, hlim⟩ := dA_affine_subseq d (fun n => e0 (ψ n) ⟨k, hk⟩) r
        (fun n => (hmem _ _ (hmemk n)).1) (fun n => (hmem _ _ (hmemk n)).2.1)
        (fun n => (hmem _ _ (hmemk n)).2.2)
      refine ⟨χ, hχ, fun _ => ⟨Q, hQ, hQd, fun p => ?_⟩⟩
      have := (tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ p)
      simpa [s, hk] using this
    · exact ⟨id, strictMono_id, fun h => absurd h hk⟩
  obtain ⟨χ, hχ, hPr⟩ := blowupReadings_diag Pr hsub hshift hex
  choose! Q hQ using fun k (hk : k < m) => hPr k hk
  refine ⟨φ0 ∘ χ, m, fun n => e0 (χ n), fun k => Q k.1, hφ0.comp hχ, hmN, fun n => he0 (χ n),
    fun k => ⟨(hQ k.1 k.2).1, (hQ k.1 k.2).2.1⟩, fun k p => ?_⟩
  have := (hQ k.1 k.2).2.2 p
  simpa [s, k.2] using this

/-- local cover by limit planes. -/
theorem dD_local_cover (d N : ℕ) (x : E) (𝓕 : ℕ → Set (AffineSubspace ℝ E))
    (hdim : ∀ n, ∀ P ∈ 𝓕 n, Module.finrank ℝ P.direction ≤ d)
    (hfin : ∀ n, {P ∈ 𝓕 n | ((P : Set E) ∩ ball x 1).Nonempty}.Finite ∧
      {P ∈ 𝓕 n | ((P : Set E) ∩ ball x 1).Nonempty}.ncard ≤ N)
    (hne : ∀ n, (⋃ P ∈ 𝓕 n, (P : Set E)).Nonempty) {g : E → ℝ}
    (hpt : ∀ p, Tendsto (fun n => infDist p (⋃ P ∈ 𝓕 n, (P : Set E))) atTop (𝓝 (g p))) :
    ∃ S : Finset (AffineSubspace ℝ E), S.card ≤ N ∧
      (∀ Q ∈ S, (Q : Set E).Nonempty ∧ Module.finrank ℝ Q.direction ≤ d ∧ ∀ p ∈ Q, g p = 0) ∧
      ∀ z, g z = 0 → dist z x < 1 → ∃ Q ∈ S, z ∈ Q := by
  classical
  set L : ℕ → Set E := fun n => ⋃ P ∈ 𝓕 n, (P : Set E) with hL
  set M : ℕ → Set (AffineSubspace ℝ E) :=
    fun n => {P ∈ 𝓕 n | ((P : Set E) ∩ ball x 1).Nonempty} with hM
  have hg0 : ∀ p, 0 ≤ g p := fun p => ge_of_tendsto' (hpt p) (fun n => infDist_nonneg)
  obtain ⟨φ, m, e, Q, hφ, hmN, hMe, hQ, hlim⟩ := dC_config_subseq d N (‖x‖ + 1) M
    (fun n => (hfin n).1) (fun n => (hfin n).2) (by
      intro n P hP
      obtain ⟨a, haP, hax⟩ := hP.2
      refine ⟨⟨a, haP⟩, hdim n P hP.1, ?_⟩
      calc infDist (0 : E) (P : Set E) ≤ dist 0 a := infDist_le_dist_of_mem haP
        _ ≤ dist 0 x + dist x a := dist_triangle _ _ _
        _ ≤ ‖x‖ + 1 := by
          rw [dist_zero_left]; rw [mem_ball] at hax; rw [dist_comm] at hax; linarith [hax.le])
  have heM : ∀ n k, e n k ∈ M (φ n) := fun n k => by rw [hMe]; exact ⟨k, rfl⟩
  have hle : ∀ n k p, infDist p (L (φ n)) ≤ infDist p (e n k : Set E) := by
    intro n k p
    obtain ⟨a, haP, -⟩ := (heM n k).2
    refine infDist_le_infDist_of_subset ?_ ⟨a, haP⟩
    intro y hy
    exact Set.mem_iUnion₂.2 ⟨e n k, (heM n k).1, hy⟩
  have hgφ : ∀ p, Tendsto (fun n => infDist p (L (φ n))) atTop (𝓝 (g p)) := fun p =>
    (hpt p).comp hφ.tendsto_atTop
  refine ⟨Finset.univ.image Q, ?_, ?_, ?_⟩
  · calc (Finset.univ.image Q).card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_image_le
      _ = m := by simp
      _ ≤ N := hmN
  · intro Q' hQ'
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hQ'
    refine ⟨(hQ k).1, (hQ k).2, fun p hp => ?_⟩
    have h1 : g p ≤ 0 := by
      have h2 : Tendsto (fun n => infDist p (e n k : Set E)) atTop (𝓝 (infDist p (Q k : Set E))) :=
        hlim k p
      rw [infDist_zero_of_mem hp] at h2
      exact le_of_tendsto_of_tendsto (hgφ p) h2 (Eventually.of_forall fun n => hle n k p)
    exact le_antisymm h1 (hg0 p)
  · intro z hz hzx
    set ε : ℕ → ℝ := fun n => infDist z (L (φ n)) + 1 / ((n : ℝ) + 1) with hε
    have hεlim : Tendsto ε atTop (𝓝 0) := by
      have h1 := hgφ z
      rw [hz] at h1
      have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h3 := h1.add h2
      rw [add_zero] at h3
      exact h3
    have hsmall : ∀ᶠ n in atTop, ε n < 1 - dist z x :=
      hεlim.eventually (gt_mem_nhds (by linarith))
    have hR : ∀ᶠ n in atTop, ∃ k : Fin m, infDist z (e n k : Set E) < ε n := by
      filter_upwards [hsmall] with n hn
      have hlt : infDist z (L (φ n)) < ε n := by
        have : (0:ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        simp only [hε]; linarith
      obtain ⟨a, haL, hza⟩ := (infDist_lt_iff (hne (φ n))).1 hlt
      obtain ⟨P, hP, haP⟩ := Set.mem_iUnion₂.1 haL
      have hPM : P ∈ M (φ n) := by
        refine ⟨hP, a, haP, ?_⟩
        rw [mem_ball]
        calc dist a x ≤ dist a z + dist z x := dist_triangle _ _ _
          _ < 1 := by rw [dist_comm a z]; linarith
      rw [hMe] at hPM
      obtain ⟨k, rfl⟩ := hPM
      exact ⟨k, lt_of_le_of_lt (infDist_le_dist_of_mem haP) hza⟩
    have hk : ∃ k : Fin m, ∃ᶠ n in atTop, infDist z (e n k : Set E) < ε n := by
      by_contra hcon
      push Not at hcon
      have : ∀ᶠ n in atTop, ∀ k : Fin m, ¬ infDist z (e n k : Set E) < ε n := by
        rw [Filter.eventually_all]
        intro k
        simpa [Filter.not_frequently] using hcon k
      obtain ⟨n, hn1, hn2⟩ := (hR.and this).exists
      obtain ⟨k, hk⟩ := hn1
      exact hn2 k hk
    obtain ⟨k, hkf⟩ := hk
    refine ⟨Q k, Finset.mem_image.2 ⟨k, Finset.mem_univ _, rfl⟩, ?_⟩
    have hQc : IsClosed ((Q k : AffineSubspace ℝ E) : Set E) :=
      AffineSubspace.isClosed_of_finiteDimensional _
    refine (hQc.mem_iff_infDist_zero (hQ k).1).2 ?_
    set lam := infDist z (Q k : Set E) with hlam
    apply le_antisymm _ infDist_nonneg
    by_contra hpos
    push Not at hpos
    have h1 : ∀ᶠ n in atTop, lam / 2 < infDist z (e n k : Set E) :=
      (hlim k z).eventually (lt_mem_nhds (by linarith))
    have h2 : ∀ᶠ n in atTop, ε n < lam / 2 := hεlim.eventually (gt_mem_nhds (by linarith))
    obtain ⟨n, hn1, hn2, hn3⟩ := (hkf.and_eventually (h1.and h2)).exists
    linarith

end
end Existence
end EinsteinSmallDiameter
