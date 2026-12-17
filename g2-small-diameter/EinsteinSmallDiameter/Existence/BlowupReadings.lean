import EinsteinSmallDiameter.Existence.BlowupFlat
import EinsteinSmallDiameter.Existence.BlowupReadingsAux
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC5

/-!
# Decomposition of `flat_readings_limit`

`flat_readings_limit'` (same statement as `flat_readings_limit` in `BlowupFlat.lean`) is derived here
from five smaller lemmas:
* `glue_limit` — generic Arzelà–Ascoli + diagonal + gluing for families of local functions indexed by
  centres (no geometry);
* `rescRead_contDiff` — chart readings of a `C¹` form in a smooth map are `C¹`;
* `flat_centres_adm` — centres in a compact subset of `ℝ⁷ ∖ L` are eventually admissible with
  `rad` bounded below;
* `flat_readings_bounded` — uniform `C^{1,α}` bounds of the rescaled readings (via (A8));
* `flat_readings_compat` — readings at two overlapping centres agree up to `o(1)` in `C¹` (via (A4)).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma (generic gluing of local limits).** Let `U ⊆ ℝ⁷` be open and, for every `n`, `f n v` a
function defined (and `C¹`) on the ball `B(v, rad n v / 2)` around every centre `v ∈ A n`. Suppose:
compact subsets of `U` consist eventually of centres with `rad` bounded below (`hadm`); readings at
centres of a compact `K ⊆ U` are bounded in `C^{1,α}` on their half balls (`hbd`); and readings at two
centres agree, together with their derivatives, at common points of `K` up to `e n → 0` (`hcompat`).
Then along a subsequence there is `u`, `C¹` on `U`, with `f n v → u` in `C¹`, uniformly over all
centres, at the points of every compact `K ⊆ U`.
Proof plan. (1) Countable dense `Q ⊆ U` (`TopologicalSpace.exists_countable_dense` of the subtype, or
`ℚ`-points); for `q ∈ Q` the closed ball `K_q = closedBall q (r_q)`, `r_q > 0` with `K_q ⊆ U`; by
`hadm` with `K = {q}` and a smaller radius, eventually `q ∈ A n` and `rad n q ≥ 8 r'_q`; put
`B_q = ball q r'_q`. (2) On `B_q` the functions `f n q` (eventually defined there) satisfy the
hypotheses of `exists_subseq_tendsto_C1` (bounds from `hbd` with `K = {q}`; `HolderOnWith` restricts
to subsets); diagonal over an enumeration of `Q` (`Filter.extraction_forall_of_eventually` applied to
"`f (φ n) q` converges in `C¹` on `B_q`" is not a pointwise statement, so do the diagonal by
recursion: `φ_{k+1} = φ_k ∘ ψ_k`, then `n ↦ φ_n n`). (3) Gluing: for `p ∈ B_q ∩ B_{q'}`, `hcompat`
with `K = closure (B_q) ∪ closure (B_{q'})` gives `f n q p − f n q' p → 0`, so the limits agree;
define `u p` by any `q` with `p ∈ B_q` (`Classical.choose`), and `u = 0` off `U`. `u` is `C¹` on each
`B_q`, hence on `U`. (4) Uniformity over centres: for compact `K ⊆ U`, finitely many `B_q` cover `K`
with a Lebesgue number; for `p ∈ K` and any centre `v ∈ A n` with `p ∈ B(v, rad/2)`, compare
`f n v p` with `f n q p` by `hcompat` (with the compact `K ∪ ⋃ closure B_q`), and `f n q p` with
`u p` by (2) (uniform on `closure B_q`... use slightly smaller balls).
(generic, ~300 lines). -/
theorem glue_limit {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {U : Set E7} (hU : IsOpen U) {α : ℝ≥0} (hα : 0 < α)
    (A : ℕ → Set E7) (rad : ℕ → E7 → ℝ) (f : ℕ → E7 → E7 → F)
    (hC1 : ∀ n, ∀ v ∈ A n, ContDiffOn ℝ 1 (f n v) (ball v (rad n v / 2)))
    (hadm : ∀ K ⊆ U, IsCompact K → ∃ r > 0, ∀ᶠ n in atTop, ∀ v ∈ K, v ∈ A n ∧ r ≤ rad n v)
    (hbd : ∀ K ⊆ U, IsCompact K → ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ v ∈ K,
      (∀ p ∈ ball v (rad n v / 2), ‖f n v p‖ ≤ C ∧ ‖fderiv ℝ (f n v) p‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (f n v)) (ball v (rad n v / 2)))
    (hcompat : ∀ K ⊆ U, IsCompact K → ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ v ∈ A n, ∀ w ∈ A n, ∀ p ∈ ball v (rad n v / 2) ∩ ball w (rad n w / 2) ∩ K,
        ‖f n v p - f n w p‖ ≤ e n ∧ ‖fderiv ℝ (f n v) p - fderiv ℝ (f n w) p‖ ≤ e n) :
    ∃ (φ : ℕ → ℕ) (u : E7 → F), StrictMono φ ∧ ContDiffOn ℝ 1 u U ∧
      ∀ K ⊆ U, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ v ∈ A (φ n),
        ∀ p ∈ ball v (rad (φ n) v / 2) ∩ K,
          ‖f (φ n) v p - u p‖ ≤ ε ∧ ‖fderiv ℝ (f (φ n) v) p - fderiv ℝ u p‖ ≤ ε := by
  classical
  by_cases hUe : U = ∅
  · subst hUe
    refine ⟨id, 0, strictMono_id, contDiffOn_empty, fun K hK _ => ?_⟩
    rw [Set.subset_empty_iff] at hK
    subst hK
    intro ε _
    exact Eventually.of_forall fun n v _ p hp => absurd hp.2 (Set.notMem_empty p)
  have hex : ∀ x ∈ U, ∃ s > 0, closedBall x s ⊆ U ∧ ∀ᶠ n in atTop, x ∈ A n ∧ 4 * s ≤ rad n x := by
    intro x hx
    obtain ⟨r, hr, hev⟩ := hadm {x} (by simpa using hx) isCompact_singleton
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
    refine ⟨min (r / 4) (ε / 2), by positivity, ?_, ?_⟩
    · exact (closedBall_subset_ball (lt_of_le_of_lt (min_le_right _ _) (by linarith))).trans hball
    · filter_upwards [hev] with n hn
      obtain ⟨h1, h2⟩ := hn x rfl
      exact ⟨h1, by linarith [min_le_left (r / 4) (ε / 2)]⟩
  choose! s hs0 hsU hsA using hex
  have : Nonempty U := (Set.ne_empty_iff_nonempty.1 hUe).to_subtype
  obtain ⟨t, htc, htU⟩ := TopologicalSpace.countable_cover_nhds
    (α := U) (f := fun x => Subtype.val ⁻¹' ball (x : E7) (s x / 2)) (fun x =>
      (continuous_subtypeVal.continuousAt.preimage_mem_nhds
        (ball_mem_nhds _ (half_pos (hs0 x x.2)))))
  have htne : t.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    subst h
    obtain ⟨x⟩ := ‹Nonempty U›
    have : x ∈ (⋃ y ∈ (∅ : Set U), Subtype.val ⁻¹' ball (y : E7) (s y / 2)) := by
      rw [htU]; trivial
    simp at this
  obtain ⟨c, hc⟩ := htc.exists_eq_range htne
  set q : ℕ → E7 := fun k => (c k : E7) with hq
  have hqU : ∀ k, q k ∈ U := fun k => (c k).2
  set sk : ℕ → ℝ := fun k => s (q k) with hsk
  have hsk0 : ∀ k, 0 < sk k := fun k => hs0 _ (hqU k)
  have hcover : ∀ p ∈ U, ∃ k, p ∈ ball (q k) (sk k / 2) := by
    intro p hp
    have : (⟨p, hp⟩ : U) ∈ (⋃ y ∈ t, Subtype.val ⁻¹' ball (y : E7) (s y / 2)) := by
      rw [htU]; trivial
    simp only [Set.mem_iUnion] at this
    obtain ⟨y, hy, hpy⟩ := this
    rw [hc] at hy
    obtain ⟨k, rfl⟩ := hy
    exact ⟨k, hpy⟩
  have hBU : ∀ k, ball (q k) (sk k) ⊆ U := fun k =>
    ball_subset_closedBall.trans (hsU _ (hqU k))
  -- local limits
  let P : ℕ → (ℕ → ℕ) → Prop := fun k φ => ∃ v : E7 → F, ContDiffOn ℝ 1 v (ball (q k) (sk k)) ∧
    ∀ K ⊆ ball (q k) (sk k), IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ K,
      ‖f (φ n) (q k) p - v p‖ ≤ ε ∧ ‖fderiv ℝ (f (φ n) (q k)) p - fderiv ℝ v p‖ ≤ ε
  have hsub : ∀ k (φ : ℕ → ℕ), P k φ → ∀ ψ : ℕ → ℕ, StrictMono ψ → P k (φ ∘ ψ) := by
    rintro k φ ⟨v, hv, h⟩ ψ hψ
    exact ⟨v, hv, fun K hK hKc ε hε => hψ.tendsto_atTop.eventually (h K hK hKc ε hε)⟩
  have hshift : ∀ k (φ : ℕ → ℕ) N, P k (fun n => φ (n + N)) → P k φ := by
    rintro k φ N ⟨v, hv, h⟩
    refine ⟨v, hv, fun K hK hKc ε hε => ?_⟩
    obtain ⟨a, ha⟩ := eventually_atTop.1 (h K hK hKc ε hε)
    refine eventually_atTop.2 ⟨a + N, fun b hb => ?_⟩
    have := ha (b - N) (by omega)
    have e : b - N + N = b := by omega
    simpa only [e] using this
  have hex' : ∀ k (φ : ℕ → ℕ), StrictMono φ → ∃ ψ, StrictMono ψ ∧ P k (φ ∘ ψ) := by
    intro k φ hφ
    have hqU' := hqU k
    obtain ⟨C, hC⟩ := hbd {q k} (by simpa using hqU') isCompact_singleton
    have hloc : ∃ C : ℝ≥0, ∀ᶠ n in atTop, ContDiffOn ℝ 1 (f n (q k)) (ball (q k) (sk k)) ∧
        (∀ p ∈ ball (q k) (sk k), ‖f n (q k) p‖ ≤ C ∧ ‖fderiv ℝ (f n (q k)) p‖ ≤ C) ∧
        HolderOnWith C α (fderiv ℝ (f n (q k))) (ball (q k) (sk k)) := by
      refine ⟨C, ?_⟩
      filter_upwards [hC, hsA (q k) hqU'] with n hn hA
      obtain ⟨hAn, hrad⟩ := hA
      have hsub' : ball (q k) (sk k) ⊆ ball (q k) (rad n (q k) / 2) :=
        ball_subset_ball (by linarith [hsk0 k])
      obtain ⟨hb1, hb2⟩ := hn (q k) rfl
      exact ⟨(hC1 n _ hAn).mono hsub', fun p hp => hb1 p (hsub' hp), hb2.mono hsub'⟩
    obtain ⟨ψ, hψ, v, hv, h⟩ := blowupReadings_local isOpen_ball hα (fun n => f n (q k)) hloc φ hφ
    exact ⟨ψ, hψ, v, hv, h⟩
  obtain ⟨φ₀, hφ₀, hP⟩ := blowupReadings_diag P hsub hshift hex'
  choose v hv hvl using hP
  -- agreement on overlaps
  have hagree : ∀ k j, ∀ p ∈ ball (q k) (sk k) ∩ ball (q j) (sk j),
      v k p = v j p ∧ fderiv ℝ (v k) p = fderiv ℝ (v j) p := by
    intro k j p ⟨hpk, hpj⟩
    have hpU : p ∈ U := hBU k hpk
    obtain ⟨e, he, hev⟩ := hcompat {p} (by simpa using hpU) isCompact_singleton
    have hcE := hφ₀.tendsto_atTop.eventually hev
    have hAk := hφ₀.tendsto_atTop.eventually (hsA (q k) (hqU k))
    have hAj := hφ₀.tendsto_atTop.eventually (hsA (q j) (hqU j))
    have hK : ∀ i, p ∈ ball (q i) (sk i) → ∀ ε > 0, ∀ᶠ n in atTop,
        ‖f (φ₀ n) (q i) p - v i p‖ ≤ ε ∧ ‖fderiv ℝ (f (φ₀ n) (q i)) p - fderiv ℝ (v i) p‖ ≤ ε :=
      fun i hi ε hε => by
        filter_upwards [hvl i {p} (by simpa using hi) isCompact_singleton ε hε] with n hn
        exact hn p rfl
    have hmain : ∀ᶠ n in atTop, ‖f (φ₀ n) (q k) p - f (φ₀ n) (q j) p‖ ≤ (e ∘ φ₀) n ∧
        ‖fderiv ℝ (f (φ₀ n) (q k)) p - fderiv ℝ (f (φ₀ n) (q j)) p‖ ≤ (e ∘ φ₀) n := by
      filter_upwards [hcE, hAk, hAj] with n hn ⟨hk1, hk2⟩ ⟨hj1, hj2⟩
      refine hn (q k) hk1 (q j) hj1 p ⟨⟨?_, ?_⟩, rfl⟩
      · exact ball_subset_ball (show sk k ≤ rad (φ₀ n) (q k) / 2 by linarith [hsk0 k]) hpk
      · exact ball_subset_ball (show sk j ≤ rad (φ₀ n) (q j) / 2 by linarith [hsk0 j]) hpj
    refine ⟨blowupReadings_eq_of_close _ _ _ _ (e ∘ φ₀) (he.comp hφ₀.tendsto_atTop) (fun ε hε => ?_) (fun ε hε => ?_)
      (hmain.mono fun n h => h.1), blowupReadings_eq_of_close _ _ _ _ (e ∘ φ₀) (he.comp hφ₀.tendsto_atTop) (fun ε hε => ?_)
      (fun ε hε => ?_) (hmain.mono fun n h => h.2)⟩
    · exact (hK k hpk ε hε).mono fun n h => h.1
    · exact (hK j hpj ε hε).mono fun n h => h.1
    · exact (hK k hpk ε hε).mono fun n h => h.2
    · exact (hK j hpj ε hε).mono fun n h => h.2
  -- the glued limit
  let u : E7 → F := fun p => if h : ∃ k, p ∈ ball (q k) (sk k) then v (Classical.choose h) p else 0
  have hu_eq : ∀ k, ∀ p ∈ ball (q k) (sk k), u p = v k p := by
    intro k p hp
    have h : ∃ k, p ∈ ball (q k) (sk k) := ⟨k, hp⟩
    simp only [u, dif_pos h]
    exact (hagree _ _ p ⟨Classical.choose_spec h, hp⟩).1
  have hu_fd : ∀ k, ∀ p ∈ ball (q k) (sk k), fderiv ℝ u p = fderiv ℝ (v k) p := fun k p hp =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hp) (hu_eq k)).fderiv_eq
  have huC : ContDiffOn ℝ 1 u U := by
    refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
    obtain ⟨k, hk⟩ := hcover p hp
    refine ⟨ball (q k) (sk k), isOpen_ball, ball_subset_ball (by linarith [hsk0 k]) hk, ?_⟩
    exact ((hv k).mono Set.inter_subset_right).congr fun y hy => hu_eq k y hy.2
  refine ⟨φ₀, u, hφ₀, huC, fun K hKU hK ε hε => ?_⟩
  obtain ⟨e, he, hev⟩ := hcompat K hKU hK
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover (fun k => ball (q k) (sk k / 2))
    (fun _ => isOpen_ball) (fun p hp => by
      obtain ⟨k, hk⟩ := hcover p (hKU hp)
      exact Set.mem_iUnion.2 ⟨k, hk⟩)
  have hε2 : (0:ℝ) < ε / 2 := by positivity
  have hE1 : ∀ᶠ n in atTop, ∀ k ∈ T, ∀ p ∈ K ∩ closedBall (q k) (sk k / 2),
      ‖f (φ₀ n) (q k) p - v k p‖ ≤ ε / 2 ∧ ‖fderiv ℝ (f (φ₀ n) (q k)) p - fderiv ℝ (v k) p‖ ≤ ε / 2 := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact hvl k (K ∩ closedBall (q k) (sk k / 2))
      (fun p hp => closedBall_subset_ball (by linarith [hsk0 k]) hp.2)
      (hK.inter_right isClosed_closedBall) (ε / 2) hε2
  have hE2 : ∀ᶠ n in atTop, ∀ k ∈ T, q k ∈ A (φ₀ n) ∧ 4 * sk k ≤ rad (φ₀ n) (q k) := by
    rw [Filter.eventually_all_finset]
    intro k _
    exact hφ₀.tendsto_atTop.eventually (hsA (q k) (hqU k))
  filter_upwards [hE1, hE2, hφ₀.tendsto_atTop.eventually hev,
    (he.comp hφ₀.tendsto_atTop).eventually (ge_mem_nhds hε2)] with n h1 h2 h3 h4
  intro w hw p ⟨hpw, hpK⟩
  obtain ⟨k, hkT, hpk⟩ := by simpa using hT hpK
  have hpB : p ∈ ball (q k) (sk k) := ball_subset_ball (show sk k / 2 ≤ sk k by linarith [hsk0 k]) hpk
  obtain ⟨hAk, hradk⟩ := h2 k hkT
  have hc := h3 w hw (q k) hAk p ⟨⟨hpw, ball_subset_ball (show sk k / 2 ≤ rad (φ₀ n) (q k) / 2 by linarith [hsk0 k, hradk]) hpk⟩, hpK⟩
  obtain ⟨hl1, hl2⟩ := h1 k hkT p ⟨hpK, ball_subset_closedBall hpk⟩
  have h4' : e (φ₀ n) ≤ ε / 2 := h4
  rw [hu_eq k p hpB, hu_fd k p hpB]
  constructor
  · calc ‖f (φ₀ n) w p - v k p‖ = ‖(f (φ₀ n) w p - f (φ₀ n) (q k) p) +
          (f (φ₀ n) (q k) p - v k p)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε := by linarith [hc.1]
  · calc ‖fderiv ℝ (f (φ₀ n) w) p - fderiv ℝ (v k) p‖ = ‖(fderiv ℝ (f (φ₀ n) w) p -
          fderiv ℝ (f (φ₀ n) (q k)) p) + (fderiv ℝ (f (φ₀ n) (q k)) p - fderiv ℝ (v k) p)‖ := by
          congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ ≤ ε := by linarith [hc.2]

/-- **Lemma (readings are `C¹`).** The rescaled reading of a `C¹` 3-form in a smooth map
`Φ : ℝ⁷ → M` is a `C¹` map `ℝ⁷ → Λ³`. Proof: `chartReading Φ η p = (η (Φ p)) ∘ (mfderiv Φ p)^{⊗3}`;
in the chart at `Φ p₀` (constant near `p₀`), `η` is `C¹` (`TauCeti.IsSmoothForm`, read in
`extChartAt`) and `mfderiv Φ` is smooth (`ContMDiff.contMDiff_tangentMap` / `writtenInExtChartAt`);
compose with `pullAlt` (smooth bilinear, `csn_contDiff_pullAlt_joint`); the scalar factor is constant.
See also `csn_isSmoothForm_comp_natural` (`ChartSystemAuxNat2.lean`). -/
theorem rescRead_contDiff (D : G2Datum) (δ : ℝ) (x : D.M) {Φ : E7 → D.M}
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3}
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) : ContDiff ℝ 1 (rescRead D δ x Φ η) := by
  unfold rescRead
  exact (contDiff_chartReading Φ hΦ η hη).const_smul _

/-- **Lemma (admissible centres).** Under the convergence of the deleted sets, a compact `Kc ⊆ ℝ⁷ ∖ L`
(`L` closed) consists eventually of admissible centres with `rad ≥ r > 0`.
Proof: `d_K = inf_{Kc} dist(·, L) > 0` (compact, `L` closed and nonempty — nonempty because
`dist(0, L_n) ≥ dInf_n(0) ≥ 1 − e_n` by (B1') at the base point and `hconv`, while `infDist 0 ∅ = 0`);
`hconv` uniform on `Kc` gives `dist(v, L_n) ≥ d_K/2` eventually, and `R_n → ∞` gives `‖v‖ ≤ R_n`,
`1/R_n ≤ d_K/2`; `rad v = min 1 (dist/2) ≥ min 1 (d_K/4)`. -/
theorem flat_centres_adm (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) (𝓕 : Set (AffineSubspace ℝ E7)) (hL : IsClosed (deletedSet 𝓕))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) (hKL : Kc ⊆ (deletedSet 𝓕)ᶜ) :
    ∃ r > 0, ∀ᶠ n in atTop, ∀ v ∈ Kc, v ∈ (S.m n).Adm (S.R n) ∧ r ≤ (S.m n).rad v := by
  -- lower bound of infDist 0 L_n
  have hlow : ∀ᶠ n in atTop, 1 - S.e n ≤ infDist (0 : E7) (S.m n).L := by
    filter_upwards [S.hR.eventually_gt_atTop 0] with n hR
    obtain ⟨-, h2, ⟨h0, h00⟩, -⟩ := S.charts n
    have hrad : 0 < (S.m n).rad 0 := by
      unfold FlatModel.rad
      have : 0 < 1 / S.R n := by positivity
      exact lt_min one_pos (by linarith [h0.2])
    have hb := (h2 0 h0).2 0 (Metric.mem_ball_self hrad)
    rw [h00, div_self ((D (i n)).ρ_pos (x n)).ne'] at hb
    rw [abs_le] at hb
    have hd : 1 - S.e n ≤ (S.m n).dInf 0 := by linarith [hb.2]
    refine hd.trans ?_
    unfold FlatModel.dInf
    cases hc : (S.m n).cap with
    | none => exact le_rfl
    | some d => exact min_le_left _ _
  have hne : (deletedSet 𝓕).Nonempty := by
    by_contra hE
    rw [Set.not_nonempty_iff_eq_empty] at hE
    have h0 := (tendstoLocallyUniformlyOn_univ.2 hconv).tendsto_at (Set.mem_univ (0 : E7))
    rw [hE, Metric.infDist_empty] at h0
    have h1 : Tendsto (fun n => 1 - S.e n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub S.he
    have := le_of_tendsto_of_tendsto h1 h0 hlow
    linarith
  -- a uniform positive lower bound d of dist to L on Kc
  obtain ⟨d, hd, hdK⟩ : ∃ d > 0, ∀ v ∈ Kc, d ≤ infDist v (deletedSet 𝓕) := by
    rcases Kc.eq_empty_or_nonempty with rfl | hKn
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨v₀, hv₀, hmin⟩ := hK.exists_isMinOn hKn
      ((continuous_infDist_pt (deletedSet 𝓕)).continuousOn)
    refine ⟨infDist v₀ (deletedSet 𝓕), ?_, fun v hv => hmin hv⟩
    exact (hL.notMem_iff_infDist_pos hne).1 (hKL hv₀)
  obtain ⟨M, hM⟩ := hK.isBounded.exists_norm_le
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.1 hconv) Kc hK
  rw [Metric.tendstoUniformlyOn_iff] at hu
  have hu' := hu (d / 2) (by positivity)
  refine ⟨min 1 (d / 4), by positivity, ?_⟩
  filter_upwards [hu', S.hR.eventually_ge_atTop (max M (2 / d))] with n hn hRn
  intro v hv
  have h1 : d / 2 ≤ infDist v (S.m n).L := by
    have := hn v hv
    rw [Real.dist_eq, abs_lt] at this
    linarith [hdK v hv, this.1]
  have hRpos : 0 < S.R n := lt_of_lt_of_le (lt_max_of_lt_right (by positivity)) hRn
  refine ⟨⟨(hM v hv).trans ((le_max_left _ _).trans hRn), ?_⟩, ?_⟩
  · rw [div_le_iff₀ hRpos]
    have : 2 / d ≤ S.R n := (le_max_right _ _).trans hRn
    rw [div_le_iff₀ hd] at this
    nlinarith
  · unfold FlatModel.rad
    exact min_le_min le_rfl (by linarith)

/-- **Lemma (uniform `C^{1,α}` bounds of the readings).** For compact
`Kc ⊆ ℝ⁷ ∖ L` there is `C` with, eventually, for every centre `v ∈ Kc`, the rescaled reading
`rescRead … (Ψ_n v) η_n` bounded by `C` in `C⁰`, its derivative bounded by `C`, and the derivative
`α`-Hölder with constant `C` on `B(v, rad v / 2)`.
Note: (A8) gives `τ` of class `C²`; the bracket below is only `C^{1,α}`,
so the composition estimate is `pullAlt_comp_holder_bound` (not `holderENormOn_one_comp`).
Proof plan. `flat_centres_adm` gives `r` with `v` admissible, `rad v ≥ r`. For `p ∈ B(v, rad v/2)`
(A8) `S.atlas n` with this `r`: `τ` with `τ p = 0`, `Ψ_v = Φ_z ∘ τ` on `B(p, r₂ r)` (`z = Ψ_v p`), so
there `rescRead … (Ψ v) η = (w(z)/w(x)) (ρ(z)/ρ(x))³ · τ^*[w(z)⁻¹ ρ(z)⁻³ Φ_z^* η]` (chain rule for
`mfderiv` of a composition, `chartReading` of `Φ_z ∘ τ`); the bracket has `holderENormOn 1 α (ball 0 c₀)
≤ 1` (definition of `weightedNorm` and `F.bound`); `ρ(z)/ρ(x) = dInf_n(p) ± e_n` ((B1'),
`S.charts`) and `dInf_n` is bounded above and below on the half balls (capped: `min(dist, cap)` with
`cap ∈ [1, Dm]`; uncapped: `dist`; `dist(p, L_n) ≥ (3/4) dist(v, L_n)` on the half ball, and bounded
above on bounded sets via `hconv`), so the prefactor and its reciprocal are bounded; pull-back by `τ`
with `‖τ‖_{C^{2,α}} ≤ CA r` costs a constant (`holderENormOn_one_comp`, `pullAlt` bilinear). Patch:
`C⁰` and `C¹` bounds are pointwise; for the Hölder constant on the whole half ball use the local one
for `|a − b| < r₂ r` and `2·sup|D·| (r₂ r)^{-α} |a − b|^α` otherwise.
With the `C²` clause of (A8): `brc_flat_bounded_core` (`BlowupReadingsAuxC3.lean`,
any degree `k`) — (A8) is used at the fixed radius `r` of `flat_centres_adm` on balls of radius
`min (r₂ r) 1` around every point of the half balls, then `pullAlt_comp_holder_bound'` and the patching
`brcData_patch`. -/
theorem flat_readings_bounded (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x)
    (𝓕 : Set (AffineSubspace ℝ E7)) (hL : IsClosed (deletedSet 𝓕))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) (hKL : Kc ⊆ (deletedSet 𝓕)ᶜ) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ v ∈ Kc,
      (∀ p ∈ ball v ((S.m n).rad v / 2),
        ‖rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n) p‖ ≤ C ∧
        ‖fderiv ℝ (rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n)) p‖ ≤ C) ∧
      HolderOnWith C α (fderiv ℝ (rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n)))
        (ball v ((S.m n).rad v / 2)) := by
  obtain ⟨r, hr, hadm⟩ := flat_centres_adm H S 𝓕 hL hconv Kc hK hKL
  exact brc_flat_bounded_core H S F.η F.smooth F.bound 𝓕 hconv Kc hK hr hadm

/-- **Lemma (compatibility of readings at overlapping centres).** For compact
`Kc ⊆ ℝ⁷ ∖ L` there is `e n → 0` with, eventually, for all admissible centres `v, w` and every common
point `p ∈ Kc` of their half balls: the readings at `v` and `w` and their derivatives differ by
`≤ e n` at `p`.
Proof plan. Centres `v` with `p ∈ B(v, rad v/2)`, `p ∈ Kc`, satisfy `‖v − p‖ < 1/2` and
`dist(v, L_n) ≥ (4/5) dist(p, L_n)`, so they lie eventually in the compact
`K' = {v : infDist v Kc ≤ 1/2, dist(v, L) ≥ d_K/2} ⊆ Lᶜ`; apply `flat_readings_bounded` on `K'`.
(A4) `S.compat n` (with `τ_n` of class `C²` on the ball; the derivative
estimate uses `D²τ_n` through the chain rule): `τ_n` with `Ψ_w ∘ τ_n = Ψ_v` on `B(p, min(rad v, rad w)/4)` and
`‖τ_n − id‖_{C²} ≤ e_n` there; hence `rescRead (Ψ v) = τ_n^* rescRead (Ψ w)` on that ball; so
`|f_v(p) − f_w(p)| ≤ |Dτ_n(p)^*f_w(τ_n p) − f_w(τ_n p)| + |f_w(τ_n p) − f_w(p)| ≤ C e_n`, and for the
derivatives use the Hölder bound of `Df_w`, `‖D²τ_n‖ ≤ e_n`: `≤ C(e_n + e_n^α)`. Take
`e n := C (S.e n + S.e n ^ α)` (with `max 0`).
With the `C²` clause of (A4): `brc_flat_compat_core` (`BlowupReadingsAuxC5.lean`,
any degree `k`); `e n = X (3L+2) (ε_n + ε_n^α)` with `ε_n = max (S.e n) 0`. -/
theorem flat_readings_compat (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x)
    (𝓕 : Set (AffineSubspace ℝ E7)) (hL : IsClosed (deletedSet 𝓕))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) (hKL : Kc ⊆ (deletedSet 𝓕)ᶜ) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ v ∈ (S.m n).Adm (S.R n), ∀ w ∈ (S.m n).Adm (S.R n),
        ∀ p ∈ ball v ((S.m n).rad v / 2) ∩ ball w ((S.m n).rad w / 2) ∩ Kc,
          ‖rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n) p -
              rescRead (D (i n)) δ (x n) (S.Ψ n w) (F.η n) p‖ ≤ e n ∧
          ‖fderiv ℝ (rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n)) p -
              fderiv ℝ (rescRead (D (i n)) δ (x n) (S.Ψ n w) (F.η n)) p‖ ≤ e n := by
  obtain ⟨r, hr, hadm⟩ := flat_centres_adm H S 𝓕 hL hconv Kc hK hKL
  exact brc_flat_compat_core H S F.η F.smooth F.bound 𝓕 hconv Kc hK hr hadm

/-- **`flat_readings_limit`, proved from the lemmas of this file.** -/
theorem flat_readings_limit' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x)
    (𝓕 : Set (AffineSubspace ℝ E7)) (hloc : DeletedFamily 𝓕 S.N)
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop) :
    ∃ (φs : ℕ → ℕ) (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3), StrictMono φs ∧
      ContDiffOn ℝ 1 (fun p => atPoint u p) (deletedSet 𝓕)ᶜ ∧
      FlatReadConv S F φs (deletedSet 𝓕) u := by
  have hL : IsClosed (deletedSet 𝓕) := hloc.isClosed
  obtain ⟨φ, u, hφ, hu, hlim⟩ := glue_limit (F := Alt 3) hL.isOpen_compl H.hα
    (fun n => (S.m n).Adm (S.R n)) (fun n => (S.m n).rad)
    (fun n v => rescRead (D (i n)) δ (x n) (S.Ψ n v) (F.η n))
    (fun n v _ => (rescRead_contDiff (D (i n)) δ (x n) ((S.charts n).1 v) (F.smooth n)).contDiffOn)
    (fun K hKU hK => flat_centres_adm H S 𝓕 hL hconv K hK hKU)
    (fun K hKU hK => flat_readings_bounded H hi S F 𝓕 hL hconv K hK hKU)
    (fun K hKU hK => flat_readings_compat H hi S F 𝓕 hL hconv K hK hKU)
  exact ⟨φ, u, hφ, hu, fun Kc hK hKL e he => hlim Kc hKL hK e he⟩

end Existence
end EinsteinSmallDiameter
