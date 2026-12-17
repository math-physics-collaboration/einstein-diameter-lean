import EinsteinSmallDiameter.Existence.BlowupReadingsK
import EinsteinSmallDiameter.Existence.BlowupFlatAuxD1

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

/-!
# Helpers for the pair case: invariance and continuity of limits of degree-`k` readings

`flat_limit_invariant_K` is `flat_limit_invariant'` (`BlowupFlat.lean`) for degree-`k` readings
(`rescReadK`, `FlatReadConvK`); `flat_limit_continuousOn_K` derives the continuity of the limit off
`L` (hypothesis `hu` of `flat_limit_invariant'`) from the continuity of the readings.
-/

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Invariance of limits of degree-`k` readings** (as `flat_limit_invariant'`). -/
theorem flat_limit_invariant_K (H : L2Hyps D α δ) {i : ℕ → ℕ}
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k) {φs : ℕ → ℕ} (hφs : StrictMono φs)
    {L : Set E7} (hL : IsClosed L) (hLne : L.Nonempty) {u : E7 → Alt k}
    (hconv : FlatReadConvK S η φs L u) (hu : ContinuousOn u Lᶜ)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop)
    (A : E7 ≃ₗᵢ[ℝ] E7) (g : ℕ → AllowedMap) (hg : ∀ n, g n ∈ (S.m (φs n)).allowed)
    (hgA : ∀ n, (g n).A = A) (b : E7) (hb : Tendsto (fun n => (g n).b) atTop (𝓝 b)) :
    ∀ p ∈ Lᶜ, A p + b ∉ L ∧
      pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) (u (A p + b)) = u p := by
  intro p hp
  have hd : 0 < infDist p L := (hL.notMem_iff_infDist_pos hLne).1 hp
  have hgp : ∀ n, (g n).toFun p = A p + (g n).b := fun n => by
    unfold AllowedMap.toFun; rw [hgA n]
  have hbn : Tendsto (fun n => ‖(g n).b - b‖) atTop (𝓝 0) := by
    have := (hb.sub_const b)
    simpa using this.norm
  -- step 1
  have hq1 : infDist (A p + b) L = infDist p L := by
    have h1 := bfA_tendsto_at hdist (A p + b)
    have h2 := bfA_tendsto_at hdist p
    have h3 : Tendsto (fun n => infDist (A p + b) (S.m (φs n)).L - infDist p (S.m (φs n)).L)
        atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) hbn
      have e1 : infDist p (S.m (φs n)).L = infDist ((g n).toFun p) (S.m (φs n)).L :=
        (bfD_allowed_infDist _ (hg n) p).symm
      have e2 : dist (A p + b) ((g n).toFun p) = ‖(g n).b - b‖ := by
        rw [hgp n, dist_add_left, dist_eq_norm, norm_sub_rev]
      rw [e1, Real.norm_eq_abs, abs_sub_le_iff]
      constructor
      · have := infDist_le_infDist_add_dist (x := A p + b) (y := (g n).toFun p) (s := (S.m (φs n)).L)
        linarith
      · have := infDist_le_infDist_add_dist (x := (g n).toFun p) (y := A p + b) (s := (S.m (φs n)).L)
        rw [dist_comm] at this
        linarith
    have := tendsto_nhds_unique (h1.sub h2) h3
    linarith
  have hqL : A p + b ∉ L := fun h => by
    rw [Metric.infDist_zero_of_mem h] at hq1
    linarith
  refine ⟨hqL, ?_⟩
  set d := infDist p L with hd_def
  set q := A p + b with hq_def
  set Acl : E7 →L[ℝ] E7 := (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) with hAcl
  have hc := bfA_center H S hφs hdist hd
  have hR := S.hR.comp hφs.tendsto_atTop
  have he0 := (S.he.comp hφs.tendsto_atTop).abs
  set r' : ℝ := min 1 (d / 4) with hr'
  have hr'pos : 0 < r' := lt_min one_pos (by positivity)
  have hcond : ∀ᶠ n in atTop, p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      (g n).toFun p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ ‖(g n).toFun p - p‖ ≤ S.R (φs n) := by
    filter_upwards [hc, hR.eventually_ge_atTop (2 * ‖p‖ + ‖b‖ + 1),
      hb.norm.eventually (gt_mem_nhds (lt_add_one ‖b‖))] with n hn hRn hbn'
    change 2 * ‖p‖ + ‖b‖ + 1 ≤ S.R (φs n) at hRn
    have hAp : ‖A p‖ = ‖p‖ := A.norm_map p
    refine ⟨hn.1, ⟨?_, ?_⟩, ?_⟩
    · rw [hgp n]
      calc ‖A p + (g n).b‖ ≤ ‖A p‖ + ‖(g n).b‖ := norm_add_le _ _
        _ ≤ S.R (φs n) := by rw [hAp]; linarith [norm_nonneg p, norm_nonneg b]
    · rw [bfD_allowed_infDist _ (hg n) p]
      exact hn.1.2
    · rw [hgp n]
      calc ‖A p + (g n).b - p‖ ≤ ‖A p‖ + ‖(g n).b‖ + ‖p‖ := by
            calc ‖A p + (g n).b - p‖ ≤ ‖A p + (g n).b‖ + ‖p‖ := norm_sub_le _ _
              _ ≤ ‖A p‖ + ‖(g n).b‖ + ‖p‖ := by gcongr; exact norm_add_le _ _
        _ ≤ S.R (φs n) := by rw [hAp]; linarith [norm_nonneg p, norm_nonneg b]
  have hτ : ∀ n, ∃ τ : E7 → E7, (p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      (g n).toFun p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ ‖(g n).toFun p - p‖ ≤ S.R (φs n)) →
      ((∀ p' ∈ ball p ((S.m (φs n)).rad p / 2),
          S.Ψ (φs n) ((g n).toFun p) (τ p') = S.Ψ (φs n) p p') ∧
        holderENormOn 2 0 (ball p ((S.m (φs n)).rad p / 2)) (fun p' => τ p' - (g n).toFun p') ≤
          ENNReal.ofReal (S.e (φs n)) ∧
        ContDiffOn ℝ 2 τ (ball p ((S.m (φs n)).rad p / 2))) := by
    intro n
    by_cases hcn : p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧
      (g n).toFun p ∈ (S.m (φs n)).Adm (S.R (φs n)) ∧ ‖(g n).toFun p - p‖ ≤ S.R (φs n)
    · obtain ⟨-, -, -, -, h5, -⟩ := S.charts (φs n)
      obtain ⟨τ, h1, h2, h3⟩ := h5 p hcn.1 (g n) (hg n) hcn.2.1 hcn.2.2
      exact ⟨τ, fun _ => ⟨h1, h2, h3⟩⟩
    · exact ⟨id, fun h => absurd h hcn⟩
  choose τ hτ using hτ
  have hbd : ∀ᶠ n in atTop, ‖τ n p - (g n).toFun p‖ ≤ |S.e (φs n)| ∧
      ‖fderiv ℝ (τ n) p - Acl‖ ≤ |S.e (φs n)| := by
    filter_upwards [hcond, hc] with n hn hcn
    obtain ⟨h1, h2, h3⟩ := hτ n hn
    have := bfD_trans_bound (mem_ball_self (half_pos hcn.2.1)) isOpen_ball h3 h2
    rw [hgA n] at this
    exact this
  have hw : Tendsto (fun n => (g n).toFun p) atTop (𝓝 q) := by
    have : (fun n => (g n).toFun p) = fun n => A p + (g n).b := funext hgp
    rw [this]
    exact tendsto_const_nhds.add hb
  have ht : Tendsto (fun n => τ n p) atTop (𝓝 q) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => |S.e (φs n)| + ‖(g n).toFun p - q‖) atTop (𝓝 0) := by
      have := he0.add (tendsto_iff_norm_sub_tendsto_zero.1 hw)
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h0
    filter_upwards [hbd] with n hn
    calc ‖τ n p - q‖ ≤ ‖τ n p - (g n).toFun p‖ + ‖(g n).toFun p - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by gcongr; exact hn.1
  have hD : Tendsto (fun n => fderiv ℝ (τ n) p) atTop (𝓝 Acl) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ (by simpa using he0)
    filter_upwards [hbd] with n hn using hn.2
  -- the identity of readings
  have hid : ∀ᶠ n in atTop,
      rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) p) (η (φs n)) p =
        pullAlt (fderiv ℝ (τ n) p) (rescReadK (D (i (φs n))) δ (x (φs n)) k
          (S.Ψ (φs n) ((g n).toFun p)) (η (φs n)) (τ n p)) := by
    filter_upwards [hcond, hc] with n hn hcn
    obtain ⟨h1, h2, h3⟩ := hτ n hn
    unfold rescReadK
    rw [bfD_chart_comp (((S.charts (φs n)).1 _)) isOpen_ball (mem_ball_self (half_pos hcn.2.1)) h3 h1,
      bfD_pullAlt_smul]
  -- limit of the left side
  have hpL : p ∈ Lᶜ := hp
  have hL1 : Tendsto (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) p) (η (φs n)) p)
      atTop (𝓝 (u p)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hc, hconv {p} isCompact_singleton (by simpa using hpL) (ε / 2)
      (half_pos hε)] with n hn hn2
    have := (hn2 p hn.1 p ⟨mem_ball_self (half_pos hn.2.1), Set.mem_singleton p⟩).1
    rw [dist_eq_norm]; linarith
  -- limit of the right side
  have hKL : closedBall q (d / 2) ⊆ Lᶜ := by
    intro y hy hyL
    have := infDist_le_dist_of_mem (x := q) hyL
    rw [hq1] at this
    have hy' := mem_closedBall.1 hy
    rw [dist_comm] at hy'
    linarith
  have hdn : ∀ᶠ n in atTop, d / 2 < infDist p (S.m (φs n)).L :=
    (bfA_tendsto_at hdist p).eventually (lt_mem_nhds (half_lt_self hd))
  have hcont : ContinuousAt u q := hu.continuousAt (hL.isOpen_compl.mem_nhds hqL)
  have hcont' : Tendsto (fun n => u (τ n p)) atTop (𝓝 (u q)) :=
    hcont.tendsto.comp ht
  have ha : Tendsto (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k
      (S.Ψ (φs n) ((g n).toFun p)) (η (φs n)) (τ n p)) atTop (𝓝 (u q)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcond, hbd, hdn, he0.eventually (gt_mem_nhds (half_pos hr'pos)),
      ht.eventually (closedBall_mem_nhds q (half_pos hd)),
      hconv (closedBall q (d / 2)) (isCompact_closedBall _ _) hKL (ε / 2) (half_pos hε),
      (Metric.tendsto_nhds.1 hcont') (ε / 2) (half_pos hε)] with n hn hbn hdn' hen htn hn2 hcn
    have hrad : (S.m (φs n)).rad ((g n).toFun p) = (S.m (φs n)).rad p := by
      unfold FlatModel.rad; rw [bfD_allowed_infDist _ (hg n) p]
    have hrad' : r' ≤ (S.m (φs n)).rad p := by
      unfold FlatModel.rad
      refine le_min (min_le_left _ _) ?_
      exact (min_le_right _ _).trans (by linarith)
    have hmem : τ n p ∈ ball ((g n).toFun p) ((S.m (φs n)).rad ((g n).toFun p) / 2) := by
      have hen' : |S.e (φs n)| < r' / 2 := hen
      rw [mem_ball, dist_eq_norm, hrad]
      linarith [hbn.1]
    have := (hn2 ((g n).toFun p) hn.2.1 (τ n p) ⟨hmem, htn⟩).1
    rw [dist_eq_norm]
    rw [dist_eq_norm] at hcn
    calc _ ≤ ‖_ - u (τ n p)‖ + ‖u (τ n p) - u q‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  have hR1 := bfD_pullAlt_tendsto hD ha
  exact (tendsto_nhds_unique (hR1.congr' (hid.mono fun n h => h.symm)) hL1)


/-- The limit of `FlatReadConvK` is continuous off a closed nonempty `L` (uniform limit of the
continuous readings at the centre `p`). -/
theorem flat_limit_continuousOn_K (H : L2Hyps D α δ) {i : ℕ → ℕ}
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) {k : ℕ}
    (η : ∀ n, TauCeti.RoughForm 𝓘₇ (D (i n)).M ℝ k)
    (hη : ∀ n, TauCeti.IsSmoothForm 𝓘₇ 1 (η n)) {φs : ℕ → ℕ} (hφs : StrictMono φs)
    {L : Set E7} (hL : IsClosed L) (hLne : L.Nonempty) {u : E7 → Alt k}
    (hconv : FlatReadConvK S η φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) : ContinuousOn u Lᶜ := by
  intro p hp
  have hd : 0 < infDist p L := (hL.notMem_iff_infDist_pos hLne).1 hp
  have hc := bfA_center H S hφs hdist hd
  have hdn : ∀ᶠ n in atTop, infDist p L / 2 < infDist p (S.m (φs n)).L :=
    (bfA_tendsto_at hdist p).eventually (lt_mem_nhds (half_lt_self hd))
  set r' : ℝ := min 1 (infDist p L / 4) with hr'
  have hr'pos : 0 < r' := lt_min one_pos (by positivity)
  have hKL : closedBall p (infDist p L / 2) ⊆ Lᶜ := by
    intro y hy hyL
    have := infDist_le_dist_of_mem (x := p) hyL
    have hy' := mem_closedBall.1 hy
    rw [dist_comm] at hy'
    linarith
  have hunif : TendstoUniformlyOn
      (fun n => rescReadK (D (i (φs n))) δ (x (φs n)) k (S.Ψ (φs n) p) (η (φs n))) u atTop
      (ball p (r' / 2)) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hc, hdn, hconv (closedBall p (infDist p L / 2)) (isCompact_closedBall _ _) hKL
      (ε / 2) (half_pos hε)] with n hn hdn' hn2 q hq
    have hrad' : r' ≤ (S.m (φs n)).rad p := by
      unfold FlatModel.rad
      refine le_min (min_le_left _ _) ?_
      exact (min_le_right _ _).trans (by linarith)
    have hq1 : q ∈ ball p ((S.m (φs n)).rad p / 2) := by
      rw [mem_ball] at hq ⊢; linarith
    have hq2 : q ∈ closedBall p (infDist p L / 2) := by
      rw [mem_ball] at hq
      rw [mem_closedBall]
      have : r' ≤ infDist p L / 4 := min_le_right _ _
      linarith
    have := (hn2 p hn.1 q ⟨hq1, hq2⟩).1
    rw [dist_eq_norm, norm_sub_rev]
    linarith
  have hcont : ContinuousOn u (ball p (r' / 2)) := by
    refine hunif.continuousOn (Eventually.of_forall fun n => ?_).frequently
    exact (rescReadK_contDiff _ δ _ k ((S.charts (φs n)).1 p) (hη (φs n))).continuous.continuousOn
  exact (hcont.continuousAt (isOpen_ball.mem_nhds (mem_ball_self (half_pos hr'pos)))).continuousWithinAt

end Existence
end EinsteinSmallDiameter
