import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC3
import EinsteinSmallDiameter.Existence.BlowupReadingsAuxC4

/-!
# Helpers of `BlowupReadings.lean` (C, 5): compatibility of the readings at overlapping centres

`brc_flat_compat_core` is the content of `flat_readings_compat` / `flat_readings_compat_k` (any degree
`k`), with the admissibility of the centres of the compact `Kc` as a hypothesis (so that this file does
not depend on `BlowupReadings.lean`). Proof: the centres `v` with `p ∈ B(v, rad v/2)`, `p ∈ Kc` have
`rad v ≥ r'` and lie in the compact `cthickening (1/2) Kc`; `brc_flat_local_core` gives local `C^{1,α}`
data of the reading at `w` on a ball of fixed radius around `p`; (A4) gives `τ` with
`Ψ_w ∘ τ = Ψ_v` and `‖τ − id‖_{C²} ≤ ε_n`, so `f_v = τ^* f_w` (`brc_read_comp`) and
`brc_compat_point` gives the `C¹` estimate `X(3L+2)(ε_n + ε_n^α)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The sup of `‖f‖` is bounded by the `C^{k,α}` norm. -/
theorem brc_sup0_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (α : ℝ≥0)
    (s : Set E7) (f : E7 → F) : (⨆ x ∈ s, ‖f x‖ₑ) ≤ holderENormOn k α s f := by
  unfold holderENormOn
  refine le_trans ?_ le_self_add
  have := Finset.single_le_sum (f := fun j => ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_range.2 (Nat.succ_pos k))
  simpa [enorm_iteratedFDeriv_zero'] using this

/-- `BrcData` restricts to subsets. -/
theorem brcData_mono_set {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0}
    {f : E7 → F} {s t : Set E7} {Y : ℝ} (hst : s ⊆ t) (h : BrcData α f t Y) : BrcData α f s Y :=
  ⟨fun q hq => h.1 q (hst hq), h.2.mono hst⟩

/-- A reading in `Ψ_v = Ψ_w ∘ τ` is the pull-back by `τ` of the reading in `Ψ_w`. -/
theorem brc_read_comp (D : G2Datum) (δ : ℝ) (x : D.M) (k : ℕ) {Ψv Ψw : E7 → D.M}
    (hΨw : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψw) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) {b : E7} {ρ : ℝ}
    {τ : E7 → E7} (hτ : ContDiffOn ℝ 2 τ (ball b ρ)) (hΨ : ∀ q ∈ ball b ρ, Ψw (τ q) = Ψv q)
    {q : E7} (hq : q ∈ ball b ρ) :
    brcRead D δ x k Ψv η q = brcG k (fderiv ℝ τ q) (brcRead D δ x k Ψw η (τ q)) := by
  have hτd : DifferentiableAt ℝ τ q :=
    ((hτ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero q hq).differentiableAt
      (isOpen_ball.mem_nhds hq)
  have hev : Ψv =ᶠ[nhds q] Ψw ∘ τ :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hq) fun y hy => (hΨ y hy).symm
  have hcr : chartReading Ψv η q = chartReading (Ψw ∘ τ) η q := by
    unfold chartReading
    rw [hev.mfderiv_eq, hev.eq_of_nhds]
    rfl
  unfold brcRead
  rw [hcr, brc_chartReading_comp _ hΨw τ η q hτd]
  rw [brcG_apply]
  ext v
  rfl


/-- **Readings at overlapping centres agree up to `o(1)` in `C¹`** (core of `flat_readings_compat`). -/
theorem brc_flat_compat_core (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) {k : ℕ} (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k)
    (hη1 : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n))
    (hηb : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (η n) ≤ 1)
    (𝓕 : Set (AffineSubspace ℝ E7))
    (hconv : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m n).L)
      (fun p => infDist p (deletedSet 𝓕)) atTop)
    (Kc : Set E7) (hK : IsCompact Kc) {r : ℝ} (hr : 0 < r)
    (hadm : ∀ᶠ n in atTop, ∀ v ∈ Kc, v ∈ (S.m n).Adm (S.R n) ∧ r ≤ (S.m n).rad v) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ v ∈ (S.m n).Adm (S.R n), ∀ w ∈ (S.m n).Adm (S.R n),
        ∀ p ∈ ball v ((S.m n).rad v / 2) ∩ ball w ((S.m n).rad w / 2) ∩ Kc,
          ‖brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n) p -
              brcRead (D (i n)) δ (x n) k (S.Ψ n w) (η n) p‖ ≤ e n ∧
          ‖fderiv ℝ (brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n)) p -
              fderiv ℝ (brcRead (D (i n)) δ (x n) k (S.Ψ n w) (η n)) p‖ ≤ e n := by
  classical
  set r' : ℝ := min 1 (4 * r / 5) with hr'
  have hr'pos : 0 < r' := lt_min one_pos (by positivity)
  set Kb : Set E7 := cthickening (1 / 2) Kc with hKb
  have hKbc : IsCompact Kb := hK.cthickening
  set V : ℕ → Set E7 := fun n => {v | v ∈ (S.m n).Adm (S.R n) ∧ r' ≤ (S.m n).rad v ∧ v ∈ Kb}
    with hV
  obtain ⟨ρ'', X, hρ, hρ1, hX, hev⟩ := brc_flat_local_core H S η hη1 hηb 𝓕 hconv Kb hKbc V
    (fun n v hv => hv.2.2) hr'pos (Filter.Eventually.of_forall fun n v hv => ⟨hv.1, hv.2.1⟩)
  obtain ⟨L, hL0, hLG⟩ := brcG_local k
  have hα0 : 0 < (α : ℝ) := by exact_mod_cast H.hα
  set ρ5 : ℝ := min ρ'' (r' / 4) with hρ5
  have hρ5pos : 0 < ρ5 := lt_min hρ (by positivity)
  set ε : ℕ → ℝ := fun n => max (S.e n) 0 with hε
  have hε0 : ∀ n, 0 ≤ ε n := fun n => le_max_right _ _
  have hεt : Tendsto ε atTop (𝓝 0) := by
    have := S.he.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this
  refine ⟨fun n => X * (3 * L + 2) * (ε n + ε n ^ (α : ℝ)), ?_, ?_⟩
  · have h1 : Tendsto (fun n => ε n ^ (α : ℝ)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (α : ℝ) (Or.inr hα0.le)).tendsto).comp hεt
      simpa [Function.comp_def, Real.zero_rpow hα0.ne'] using this
    have := (hεt.add h1).const_mul (X * (3 * L + 2))
    simpa using this
  have hsmall : ∀ᶠ n in atTop, ε n < min 1 ρ5 := hεt.eventually (gt_mem_nhds (lt_min one_pos hρ5pos))
  filter_upwards [hadm, hev, hsmall] with n hn hnev hnε
  intro v hvA w hwA p hp
  obtain ⟨⟨hpv, hpw⟩, hpK⟩ := hp
  obtain ⟨-, hpr⟩ := hn p hpK
  have hpad := (hn p hpK).1
  -- lower bounds on the radii
  have hlow : ∀ u ∈ (S.m n).Adm (S.R n), p ∈ ball u ((S.m n).rad u / 2) → u ∈ V n := by
    intro u hu hpu
    have hpd : dist p u < (S.m n).rad u / 2 := mem_ball.1 hpu
    have hradle2 : (S.m n).rad u ≤ infDist u (S.m n).L / 2 := min_le_right _ _
    have hradp : (S.m n).rad p ≤ infDist p (S.m n).L / 2 := min_le_right _ _
    have h1 : 2 * r ≤ infDist p (S.m n).L := by linarith [hpr.trans hradp]
    have h2 := Metric.infDist_le_infDist_add_dist (x := p) (y := u) (s := (S.m n).L)
    have h3 : 8 * r / 5 ≤ infDist u (S.m n).L := by linarith
    refine ⟨hu, ?_, ?_⟩
    · show r' ≤ min 1 (infDist u (S.m n).L / 2)
      exact le_min (min_le_left _ _) ((min_le_right _ _).trans (by linarith))
    · refine Metric.mem_cthickening_of_dist_le u p (1 / 2) Kc hpK ?_
      have : (S.m n).rad u ≤ 1 := min_le_left _ _
      rw [dist_comm]; linarith
  have hvV := hlow v hvA hpv
  have hwV := hlow w hwA hpw
  have hlocal := hnev w hwV p hpw
  obtain ⟨τ, hτΨ, hτN, hτ2⟩ := S.compat n v hvA w hwA p ⟨hpv, hpw⟩
  set ρ4 : ℝ := min ((S.m n).rad v) ((S.m n).rad w) / 4 with hρ4
  have hρ54 : ρ5 ≤ ρ4 := by
    have h1 : r' ≤ (S.m n).rad v := hvV.2.1
    have h2 : r' ≤ (S.m n).rad w := hwV.2.1
    have : r' ≤ min ((S.m n).rad v) ((S.m n).rad w) := le_min h1 h2
    calc ρ5 ≤ r' / 4 := min_le_right _ _
      _ ≤ _ := by rw [hρ4]; linarith
  have hsub4 : ball p ρ5 ⊆ ball p ρ4 := ball_subset_ball hρ54
  have hsub'' : ball p ρ5 ⊆ ball p ρ'' := ball_subset_ball (min_le_left _ _)
  have hε1 : ε n < 1 := lt_of_lt_of_le hnε (min_le_left _ _)
  have hε5 : ε n < ρ5 := lt_of_lt_of_le hnε (min_le_right _ _)
  -- bounds on τ - id
  have hN5 : holderENormOn 2 0 (ball p ρ5) (fun p' => τ p' - p') ≤ ENNReal.ofReal (ε n) :=
    (holderENormOn_mono 2 0 hsub4 _).trans (hτN.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hτ0 : ∀ q ∈ ball p ρ5, ‖τ q - q‖ ≤ ε n := by
    intro q hq
    have := (le_iSup₂ (f := fun x (_ : x ∈ ball p ρ5) => ‖(fun p' => τ p' - p') x‖ₑ) q hq).trans
      ((brc_sup0_le 2 0 _ _).trans hN5)
    rwa [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (hε0 n)] at this
  have hD := brcData_of_N1 (hε0 n) ((brc_deriv_norm_le 0 (ball p ρ5) (fun p' => τ p' - p')).trans hN5)
  have hτ2' : ContDiffOn ℝ 2 τ (ball p ρ5) := (hτ2.mono hsub4)
  have hτd : ∀ q ∈ ball p ρ5, DifferentiableAt ℝ τ q := fun q hq =>
    ((hτ2'.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).differentiableOn one_ne_zero q hq).differentiableAt
      (isOpen_ball.mem_nhds hq)
  have hpb : p ∈ ball p ρ5 := mem_ball_self hρ5pos
  have hder : ∀ q ∈ ball p ρ5, fderiv ℝ (fun p' => τ p' - p') q = fderiv ℝ τ q - 1 :=
    fun q hq => (((hτd q hq).hasFDerivAt.sub (hasFDerivAt_id q)).fderiv)
  have hu1 : fderiv ℝ (fun p' => τ p' - p') p = fderiv ℝ τ p - 1 := hder p hpb
  have hu2 : fderiv ℝ (fderiv ℝ (fun p' => τ p' - p')) p = fderiv ℝ (fderiv ℝ τ) p := by
    have hev2 : fderiv ℝ (fun p' => τ p' - p') =ᶠ[nhds p] fun q => fderiv ℝ τ q - 1 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hpb) hder
    rw [hev2.fderiv_eq, fderiv_sub_const]
  have hτ1b : ‖fderiv ℝ τ p - 1‖ ≤ ε n := by rw [← hu1]; exact (hD.1 p hpb).1
  have hτ2b : ‖fderiv ℝ (fderiv ℝ τ) p‖ ≤ ε n := by rw [← hu2]; exact (hD.1 p hpb).2
  have hgs : ContDiff ℝ 1 (brcRead (D (i n)) δ (x n) k (S.Ψ n w) (η n)) :=
    (contDiff_chartReading (S.Ψ n w) ((S.charts n).1 w) (η n) (hη1 n)).const_smul _
  have hgd : ∀ q ∈ ball p ρ5, DifferentiableAt ℝ (brcRead (D (i n)) δ (x n) k (S.Ψ n w) (η n)) q :=
    fun q _ => (hgs.differentiable (by simp)) q
  have hgb := brcData_mono_set hsub'' hlocal
  have hfv : ∀ q ∈ ball p ρ5, brcRead (D (i n)) δ (x n) k (S.Ψ n v) (η n) q =
      brcG k (fderiv ℝ τ q) (brcRead (D (i n)) δ (x n) k (S.Ψ n w) (η n) (τ q)) := fun q hq =>
    brc_read_comp (D (i n)) δ (x n) k ((S.charts n).1 w) (η n) hτ2 hτΨ (hsub4 hq)
  exact brc_compat_point ((brcG_contDiff k).of_le (by simp)) hL0 hLG hρ5pos (hε0 n) hε1.le hε5 hX
    hgd hgb hτ2' hτ0 hτ1b hτ2b hfv

end Existence
end EinsteinSmallDiameter
