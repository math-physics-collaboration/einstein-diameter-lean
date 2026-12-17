import EinsteinSmallDiameter.Existence.BlowupPairSteps
import EinsteinSmallDiameter.Existence.PairChartSystem
import EinsteinSmallDiameter.Existence.BlowupCorePassing
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux1
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux2
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux3
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux4
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux5
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux6

/-!
# Core case of the uniform estimate for the gauge pairs `(V,u)`, per chart (pair analogue of `BlowupCoreSplit2–5`, `BlowupCorePassing`)

The core pair lemmas `core_pair_C1'`,
`core_pair_smooth'` use
the per-chart convergence `CoreReadConvK` (degree `k = 1` for `V♭`, `k = 0` for `u`) and the generic
`core_readings_limit_k'`. The `C¹ → C^∞` step works as for 3-forms: the limit has local `C^{1,α}`
readings (`LocC1HolderPair`, both components in ONE chart), which `core_pair_smooth'` uses through
`pair_linear_regularity`.

Lemmas: `cpc_limit`, `cpc_holder_pair`, `cpc_dh_tendsto_zero`, `cpc_dh_tendsto_limit`, `cpc_equation`,
`cpc_props`, `core_pair_C1'` (assembly), `core_pair_smooth'`; then `lem_passing_core_pair''`, `pair_core_absurd''`.
`lem_passing_core_pair''` uses `core_pair_rescale'` (`BlowupPairCoreAux6.lean`, a proof of the statement of the
lemma `core_pair_rescale` of `BlowupPairSteps.lean`, which cannot import the core machinery).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Local `C^{1,α}` readings of a 1-form `ζ` and a 0-form `ξ` in a COMMON chart around every point
(pair version of `LocC1Holder`). -/
def LocC1HolderPair {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] (α : ℝ≥0)
    (ζ : TauCeti.RoughForm 𝓘₇ N ℝ 1) (ξ : TauCeti.RoughForm 𝓘₇ N ℝ 0) : Prop :=
  ∀ q : N, ∃ Φ : E7 → N, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ Φ 0 = q ∧ (mfderiv 𝓘₇ 𝓘₇ Φ 0).IsInvertible ∧
    ∃ r > 0, ∃ C : ℝ≥0, ContDiffOn ℝ 1 (chartReading Φ ζ) (ball 0 r) ∧
      HolderOnWith C α (fderiv ℝ (chartReading Φ ζ)) (ball 0 r) ∧
      ContDiffOn ℝ 1 (chartReading Φ ξ) (ball 0 r) ∧
      HolderOnWith C α (fderiv ℝ (chartReading Φ ξ)) (ball 0 r)

/-- **Lemma (common limit of the two readings).** Along one subsequence the
degree-1 readings of `V♭` and the degree-0 readings of `u` converge per chart (`CoreReadConvK`) to
`C¹` forms `ζV`, `ζu` on `ℝ³ × Y`, with the same `κl`, `yl`.
Proof: `core_readings_limit_k'` (`BlowupCoreSplit2.lean`) for `η = V♭` (bound `≤ 1` from `P.bound`,
`le_self_add`), then for `η = u` along the first subsequence: define `CoreSeq.comp` (as
`FlatSeq.comp`, `BlowupFlat.lean`) and apply `core_readings_limit_k'` to `S.comp φ₁`; unfold
(`CoreReadConvK` of the composed sequence is that of `S` along `φ₁ ∘ ψ`, definitional); the first
convergence passes to `φ₁ ∘ ψ` (`hψ.tendsto_atTop.eventually`); `κl`, `yl` agree by
`tendsto_nhds_unique` (both are limits of `κ_{φ₁(ψ n)}`, `y₀(φ₁(ψ n))`). -/
theorem cpc_limit (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) :
    ∃ (φs : ℕ → ℕ) (κl : ℝ) (yl : H.Yc.ah.Y) (ζV : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 1)
      (ζu : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 0),
      StrictMono φs ∧ S.t ≤ κl ∧ κl ≤ 1 ∧ TauCeti.IsSmoothForm 𝓘₇ 1 ζV ∧
      TauCeti.IsSmoothForm 𝓘₇ 1 ζu ∧
      CoreReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs ζV κl yl ∧
      CoreReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs ζu κl yl := by
  obtain ⟨φ₁, κ₁, y₁, ζV, hφ₁, hκt, hκ1, hζV, hV⟩ := core_readings_limit_k' H hi S
    (fun n => flatφ (D (i n)).φ (P.V n)) P.smoothV (fun n => le_trans le_self_add (P.bound n))
  obtain ⟨φ₂, κ₂, y₂, ζu, hφ₂, -, -, hζu, hU⟩ := core_readings_limit_k' H
    (hi.comp hφ₁.tendsto_atTop) (S.comp φ₁)
    (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φ₁ n))) (fun n => TauCeti.isSmoothForm_ofFunction_iff.2 (P.smoothu (φ₁ n)))
    (fun n => le_trans le_add_self (P.bound (φ₁ n)))
  have hV' := hV.comp_sub hφ₂
  have h1 : κ₂ = κ₁ := tendsto_nhds_unique hU.1 (hV.1.comp hφ₂.tendsto_atTop)
  have h2 : y₂ = y₁ := tendsto_nhds_unique hU.2.1 (hV.2.1.comp hφ₂.tendsto_atTop)
  subst h1 h2
  exact ⟨φ₁ ∘ φ₂, κ₂, y₂, ζV, ζu, hφ₁.comp hφ₂, hκt, hκ1, hζV, hζu, hV', hU⟩

/-- **Lemma (local `C^{1,α}` readings of the limit pair).** Copy of
`core_limit_holder'` (`BlowupCoreSplit2.lean`, proof included there) for the two sequences at once,
with the common chart `Φ = coreChart q.1 q.2`, `r = 1/8`, and `C` the maximum of the two constants of
`bcs2_bounded_one` (applied to `V♭` and to `u`; generic in the degree). -/
theorem cpc_holder_pair (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} {yl : H.Yc.ah.Y}
    {ζV : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 1}
    {ζu : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 0}
    (hζV : TauCeti.IsSmoothForm 𝓘₇ 1 ζV) (hζu : TauCeti.IsSmoothForm 𝓘₇ 1 ζu)
    (hV : CoreReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs ζV κl yl)
    (hU : CoreReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs ζu κl yl) :
    LocC1HolderPair α ζV ζu := by
  intro q
  obtain ⟨h0, hinv⟩ := bcs1_coreChart_zero S q.1 q.2
  obtain ⟨C₁, h₁⟩ := cpc_holder_one H hi S (fun n => flatφ (D (i n)).φ (P.V n)) P.smoothV
    (fun n => le_trans le_self_add (P.bound n)) hφs hV q
  obtain ⟨C₂, h₂⟩ := cpc_holder_one H hi S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n))
    (fun n => TauCeti.isSmoothForm_ofFunction_iff.2 (P.smoothu n))
    (fun n => le_trans le_add_self (P.bound n)) hφs hU q
  have hs := bcs1_coreChart_smooth S q.1 q.2
  refine ⟨coreChart H.models.chartY q.1 q.2, hs, h0, hinv, 1 / 8, by norm_num, max C₁ C₂,
    (contDiff_chartReading _ hs ζV hζV).contDiffOn, ?_,
    (contDiff_chartReading _ hs ζu hζu).contDiffOn, ?_⟩
  · intro a ha b hb
    exact (h₁ a ha b hb).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_left _ _)) le_rfl)
  · intro a ha b hb
    exact (h₂ a ha b hb).trans (mul_le_mul' (ENNReal.coe_le_coe.2 (le_max_right _ _)) le_rfl)

/-- `dhatComp` at `0` of the rescaled readings in the core chart `(t₀, y)` of the member `φs n`
(pair analogue of `coreDT`). -/
noncomputable def coreDH {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (P : ContraPairs H i x) (φs : ℕ → ℕ) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) (n : ℕ) : Alt 1 × Alt 0 :=
  dhatComp (M := E7)
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (fun q' => S.Ψ (φs n) (t₀ + tProj q') (H.models.chartY y (wProj q')))
        (D (i (φs n))).φ q)
    (coreRdK S (fun m => flatφ (D (i m)).φ (P.V m)) (φs n) t₀ y)
    (coreRdK S (fun m => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u m)) (φs n) t₀ y) 0

set_option maxHeartbeats 800000 in
set_option maxRecDepth 100000 in
/-- **Lemma (the rescaled `𝔻̂` tends to `0` in a core chart).** Copy of
`bcs4_dT_tendsto_zero` (`BlowupCoreSplit4.lean`, proof there) WITHOUT the `τ₀` term, with
`dhatComp_natural` (`s = ρ(x_n)⁻¹`) in place of `dT_natural_map`; the main term is controlled by (A8)
(`S.atlas` at `p = 0`) and the `C^{0,α}_{δ;1}` norms of `𝔻(V,u)`, `d*V♭`, which tend to `0` (`P.hD`). -/
theorem cpc_dh_tendsto_zero (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl)
    (hκ : Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl)) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) :
    Tendsto (coreDH S P φs t₀ y) atTop (𝓝 0) := by
  have hκ0 : κl ≠ 0 := (S.ht.1.trans_le hκl).ne'
  obtain ⟨hc0, hcinv⟩ := bcs1_coreChart_zero S t₀ y
  obtain ⟨P0, hP0⟩ : ∃ P0 : Alt 3, P0 =
      chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) 0 := ⟨_, rfl⟩
  have hpos0 : IsPositive P0 := by rw [hP0]; exact bcs3_reading_pos H.Yc hκ0 hcinv
  obtain ⟨Λ, hΛ, η, hη, hframe⟩ := bcs4b_frame_bound hpos0
  have hc₀ := H.G.c₀_pos
  have ht := S.ht.1
  set dm : ℝ := S.t / 2 with hdm
  have hdmpos : 0 < dm := half_pos ht
  have hδ0 : δ ≤ 0 := H.hδ0.le
  have hDφ := P.hD.comp hφs.tendsto_atTop
  have hfin : ∀ᶠ n in atTop, ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))))) < ⊤ :=
    hDφ.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have hEt : Tendsto (fun n => ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))))).toReal)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hDφ
    rw [ENNReal.toReal_zero] at h
    exact h
  have hεn : Tendsto (fun n => H.models.ε (i (φs n))) atTop (𝓝 0) :=
    H.models.hε.comp (hi.comp hφs.tendsto_atTop)
  have hB := bcs3_bg_conv H hi S hφs hκ t₀ y
  have hb2 : ∀ᶠ n in atTop, ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q)))
        (D (i (φs n))).φ 0 - P0‖ ≤ η / 2 := by
    filter_upwards [hB (η / 2) (half_pos hη)] with n hn
    rw [hP0]; exact (hn 0 (by simp)).1
  have hinside := hφs.tendsto_atTop.eventually (bcs1_eventually_inside H hi S t₀ y)
  have hsm : ∀ᶠ n in atTop, ContMDiff 𝓘₇ 𝓘₇ ∞
      (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) := by
    filter_upwards [hinside] with n hn
    have h := ((S.charts (φs n)).2.2 t₀ hn.1 y hn.2.1).1
    rw [S.hY (φs n)] at h
    exact h
  have hdE : ∀ᶠ n in atTop, dm ≤ (D (i (φs n))).ρ ((fun q => S.Ψ (φs n) (t₀ + tProj q)
      (H.models.chartY y (wProj q))) 0) / (D (i (φs n))).ρ (x (φs n)) := by
    filter_upwards [hinside, hεn.eventually (Iio_mem_nhds (half_pos ht))] with n hn he
    have h := ((S.charts (φs n)).2.2 t₀ hn.1 y hn.2.1).2.2 0 (by simp)
    rw [S.hY (φs n)] at h
    have hk := S.hκ (φs n)
    have hmx : S.t ≤ (S.m (φs n)).κ * max (H.Yc.ah.r (H.models.chartY y (wProj 0))) 1 := by
      calc S.t ≤ (S.m (φs n)).κ * 1 := by linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (ht.le.trans hk)
    have := (abs_le.1 h).1
    have he' : H.models.ε (i (φs n)) < S.t / 2 := he
    show S.t / 2 ≤ _
    linarith
  obtain ⟨εn, hεn'⟩ : ∃ εn : ℕ → ℝ≥0∞, εn = fun n =>
      ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))))) :=
    ⟨_, rfl⟩
  have hfin' : ∀ᶠ n in atTop, εn n < ⊤ := by rw [hεn']; exact hfin
  have hEt' : Tendsto (fun n => (εn n).toReal) atTop (𝓝 0) := by rw [hεn']; exact hEt
  have hn : ∀ᶠ n in atTop,
      ‖(coreDH S P φs t₀ y n).1‖ ≤ Λ ^ (0 + 1) * H.G.C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) ∧
      ‖(coreDH S P φs t₀ y n).2‖ ≤ Λ ^ 0 * H.G.C₀ ^ (((0 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) := by
    filter_upwards [hsm, hfin', hb2, hdE] with n hΦ hf hbn hdn'
    have hs := (D (i (φs n))).ρ_pos (x (φs n))
    have hup : ∀ v, ‖frame (((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
        chartReading (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q)))
          (D (i (φs n))).φ 0) v‖ ≤ Λ * ‖v‖ := fun v =>
      (hframe _ (lt_of_le_of_lt hbn (half_lt_self hη))).2 v
    have hposn : IsPositive (((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
        chartReading (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q)))
          (D (i (φs n))).φ 0) :=
      (hframe _ (lt_of_le_of_lt hbn (half_lt_self hη))).1
    have hinv0 := be_inv_of_pos (s := (D (i (φs n))).ρ (x (φs n))) (D (i (φs n))).φ hposn
    obtain ⟨r, hr, hball⟩ := bcs1_inv_nhds hΦ hinv0
    set Φ : E7 → (D (i (φs n))).M := fun q =>
      S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q)) with hΦdef
    have hnat := dhatComp_natural (D (i (φs n))).φ (D (i (φs n))).smooth
      (fun q => (D (i (φs n))).positive q) (flatφ (D (i (φs n))).φ (P.V (φs n)))
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) (P.smoothV (φs n))
      (TauCeti.isSmoothForm_ofFunction_iff.2 (P.smoothu (φs n))) (c := Φ) isOpen_ball
      hΦ.contMDiffOn hball (s := ((D (i (φs n))).ρ (x (φs n)))⁻¹) (inv_pos.2 hs) 0 (mem_ball_self hr)
    have hflat : coreDH S P φs t₀ y n = ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
        dhatComp (M := E7) (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading Φ (D (i (φs n))).φ q)
          (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ • chartReading Φ (flatφ (D (i (φs n))).φ (P.V (φs n))) q)
          (chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n)))) 0 := by
      have hrV : coreRdK S (fun m => flatφ (D (i m)).φ (P.V m)) (φs n) t₀ y =
          fun q => ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
            (((D (i (φs n))).ρ (x (φs n)))⁻¹ • chartReading Φ (flatφ (D (i (φs n))).φ (P.V (φs n))) q) := by
        funext q; simp only [coreRdK, rescReadK, smul_smul, pow_one]; rfl
      have hrU : coreRdK S (fun m => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u m)) (φs n) t₀ y =
          fun q => ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
            chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) q := by
        funext q; simp only [coreRdK, rescReadK, pow_zero, mul_one]; rfl
      unfold coreDH
      rw [hrV, hrU]
      exact cpcA_dhat_smul _ _ _ _ _
    have hN1 : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1
        (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) ≤ εn n := by
      rw [hεn']; exact le_self_add
    have hN2 : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1
        (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n))))) ≤ εn n := by
      rw [hεn']; exact le_add_self
    have b1 := be_shift_bound (H.G.atlas (i (φs n))) hc₀ hδ0 (x (φs n)) Φ 0 hΛ
      (hball 0 (mem_ball_self hr)) hup (k := 0) (j := 0)
      (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) hN1 hf.ne hdmpos hdn'
    have b2 := cpcA_shift0 (H.G.atlas (i (φs n))) hc₀ hδ0 (x (φs n)) Φ 0 hΛ
      (hball 0 (mem_ball_self hr)) hup
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))))
      hN2 hf.ne hdmpos hdn'
    have eA : (dhatComp (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n)))
        (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) (Φ 0)).1.compContinuousLinearMap
          (mfderiv 𝓘₇ 𝓘₇ Φ 0) =
        chartReading Φ (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) 0 := by
      rw [← diracForm_eq_dhatComp]; rfl
    have eB : (((D (i (φs n))).ρ (x (φs n)))⁻¹)⁻¹ • (dhatComp (D (i (φs n))).φ
        (flatφ (D (i (φs n))).φ (P.V (φs n)))
        (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n))) (Φ 0)).2.compContinuousLinearMap
          (mfderiv 𝓘₇ 𝓘₇ Φ 0) =
        (D (i (φs n))).ρ (x (φs n)) • chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇
          (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n))))) 0 := by
      rw [inv_inv]; rfl
    have hfst : (coreDH S P φs t₀ y n).1 = ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
        chartReading Φ (diracForm (D (i (φs n))).φ (P.V (φs n)) (P.u (φs n))) 0 := by
      rw [hflat, hnat]
      exact congrArg (fun a => ((D (i (φs n))).w δ (x (φs n)))⁻¹ • a) eA
    have hsnd : (coreDH S P φs t₀ y n).2 = ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
        ((D (i (φs n))).ρ (x (φs n)) • chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇
          (codiff1 (D (i (φs n))).φ (flatφ (D (i (φs n))).φ (P.V (φs n))))) 0) := by
      rw [hflat, hnat]
      exact congrArg (fun a => ((D (i (φs n))).w δ (x (φs n)))⁻¹ • a) eB
    refine ⟨?_, ?_⟩
    · rw [hfst]
      simpa only [pow_zero, one_smul] using b1
    · rw [hsnd]
      exact b2
  have hlim : ∀ K : ℝ, Tendsto (fun n => K * (dm ^ δ * dm⁻¹ * (εn n).toReal)) atTop (𝓝 0) :=
    fun K => by simpa using (hEt'.const_mul (dm ^ δ * dm⁻¹)).const_mul K
  have z1 : Tendsto (fun n => (coreDH S P φs t₀ y n).1) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.1) (hlim _)
  have z2 : Tendsto (fun n => (coreDH S P φs t₀ y n).2) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.2) (hlim _)
  exact z1.prodMk_nhds z2

/-- **Lemma (continuity of `𝔻̂` in `C¹` in a core chart).** Copy of
`bcs4_dT_tendsto_limit` with `pcs_jet`/`pcs_symbols` in place of `dTComponents_first_order`/`symDT`:
background jets converge (`bcs3_bg_conv`), reading jets converge (`hV`, `hU` at `p = 0`). -/
theorem cpc_dh_tendsto_limit (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζV : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 1}
    {ζu : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 0}
    (hζV : TauCeti.IsSmoothForm 𝓘₇ 1 ζV) (hζu : TauCeti.IsSmoothForm 𝓘₇ 1 ζu)
    (hV : CoreReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs ζV κl yl)
    (hU : CoreReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs ζu κl yl)
    (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    Tendsto (coreDH S P φs t₀ y) atTop
      (𝓝 (dhatComp (M := E7) (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl))
        (chartReading (coreChart H.models.chartY t₀ y) ζV)
        (chartReading (coreChart H.models.chartY t₀ y) ζu) 0)) := by
  have hκ0 : κl ≠ 0 := (S.ht.1.trans_le hκl).ne'
  obtain ⟨hc0, hcinv⟩ := bcs1_coreChart_zero S t₀ y
  have hcs := bcs1_coreChart_smooth S t₀ y
  have hf0 : ContDiff ℝ 2 (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl)) :=
    (bcs5_chartReading_smooth hcs (bcs3_phiNκ_smooth H.Yc κl)).of_le (by simp)
  have hg0 : ContDiff ℝ 1 (chartReading (coreChart H.models.chartY t₀ y) ζV) :=
    contDiff_chartReading _ hcs _ hζV
  have hh0 : ContDiff ℝ 1 (chartReading (coreChart H.models.chartY t₀ y) ζu) :=
    contDiff_chartReading _ hcs _ hζu
  have hpos : IsPositive (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) 0) :=
    bcs3_reading_pos H.Yc hκ0 hcinv
  obtain ⟨bg, hbg⟩ : ∃ bg : ℕ → E7 → Alt 3, bg = fun n q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
    chartReading (fun q' => S.Ψ (φs n) (t₀ + tProj q') (H.models.chartY y (wProj q')))
      (D (i (φs n))).φ q := ⟨_, rfl⟩
  have hsm : ∀ᶠ n in atTop, ContMDiff 𝓘₇ 𝓘₇ ∞
      (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) := by
    filter_upwards [hφs.tendsto_atTop.eventually (bcs1_eventually_inside H hi S t₀ y)] with n hn
    have h := ((S.charts (φs n)).2.2 t₀ hn.1 y hn.2.1).1
    rw [S.hY (φs n)] at h
    exact h
  have hbgn : ∀ᶠ n in atTop, ContDiff ℝ 2 (bg n) := by
    filter_upwards [hsm] with n hn
    rw [hbg]
    exact ((bcs5_chartReading_smooth hn (D (i (φs n))).smooth).const_smul _).of_le (by simp)
  have hvn : ∀ᶠ n in atTop, ContDiff ℝ 1
      (coreRdK S (fun m => flatφ (D (i m)).φ (P.V m)) (φs n) t₀ y) := by
    filter_upwards [hsm] with n hn
    exact rescReadK_contDiff (D (i (φs n))) δ _ 1 hn (P.smoothV (φs n))
  have hfn : ∀ᶠ n in atTop, ContDiff ℝ 1
      (coreRdK S (fun m => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u m)) (φs n) t₀ y) := by
    filter_upwards [hsm] with n hn
    exact rescReadK_contDiff (D (i (φs n))) δ _ 0 hn
      (TauCeti.isSmoothForm_ofFunction_iff.2 (P.smoothu (φs n)))
  have hB := bcs3_bg_conv H hi S hφs hV.1 t₀ y
  have h1 : Tendsto (fun n => bg n 0) atTop
      (𝓝 (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) 0)) := by
    apply bcs4_tendsto_of_eps
    intro ε hε
    filter_upwards [hB ε hε] with n hn
    rw [hbg]; exact (hn 0 (by simp)).1
  have h3 : Tendsto (fun n => fderiv ℝ (bg n) 0) atTop
      (𝓝 (fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl)) 0)) := by
    apply cpcA_tendsto_clm
    intro ε hε
    filter_upwards [hB ε hε] with n hn
    rw [hbg]; exact (hn 0 (by simp)).2
  have hC1 := hV.2.2 t₀ y
  have hC2 := hU.2.2 t₀ y
  have c1 : Tendsto (fun n => coreRdK S (fun m => flatφ (D (i m)).φ (P.V m)) (φs n) t₀ y 0) atTop
      (𝓝 (chartReading (coreChart H.models.chartY t₀ y) ζV 0)) := by
    apply bcs4_tendsto_of_eps
    intro ε hε
    filter_upwards [hC1 ε hε] with n hn
    exact (hn 0 (by simp)).1
  have c2 : Tendsto (fun n => fderiv ℝ
      (coreRdK S (fun m => flatφ (D (i m)).φ (P.V m)) (φs n) t₀ y) 0) atTop
      (𝓝 (fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) ζV) 0)) := by
    apply cpcA_tendsto_clm
    intro ε hε
    filter_upwards [hC1 ε hε] with n hn
    exact (hn 0 (by simp)).2
  have d1 : Tendsto (fun n => coreRdK S (fun m => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u m)) (φs n) t₀ y 0)
      atTop (𝓝 (chartReading (coreChart H.models.chartY t₀ y) ζu 0)) := by
    apply bcs4_tendsto_of_eps
    intro ε hε
    filter_upwards [hC2 ε hε] with n hn
    exact (hn 0 (by simp)).1
  have d2 : Tendsto (fun n => fderiv ℝ
      (coreRdK S (fun m => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u m)) (φs n) t₀ y) 0) atTop
      (𝓝 (fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) ζu) 0)) := by
    apply cpcA_tendsto_clm
    intro ε hε
    filter_upwards [hC2 ε hε] with n hn
    exact (hn 0 (by simp)).2
  have hfin := cpcA_dh_tendsto hf0 hpos hg0 hh0 hbgn hvn hfn h1 h3 c1 c2 d1 d2
  have hflat : coreDH S P φs t₀ y = fun n => dhatComp (M := E7) (bg n)
      (coreRdK S (fun m => flatφ (D (i m)).φ (P.V m)) (φs n) t₀ y)
      (coreRdK S (fun m => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u m)) (φs n) t₀ y) 0 := by
    rw [hbg]; rfl
  rw [hflat]
  exact hfin

/-- **Lemma (the core limit equation for pairs; assembly).** Copy of the proof
of `core_limit_equation'` (`BlowupCoreSplit4.lean`): for `q`, chart `c = c_q`; `tendsto_nhds_unique`
of the two lemmas above gives `dhatComp(c^*phiNκ, c^*ζV, c^*ζu)(0) = 0`; `dhatComp_natural` (`s = 1`,
`V` a ball of invertibility: `bcs1_inv_nhds`, `bcs1_coreChart_smooth`, `bcs1_coreChart_zero`;
`phiNκ` smooth and positive: `bcs3_phiNκ_smooth`, `bcs3_phiNκ_positive`) rewrites it as the pull-back
by the invertible `mfderiv c 0` of `dhatComp (phiNκ κl) ζV ζu (c 0)`, hence that vanishes
(`bcs4_comp_eq_zero`), and `c 0 = q`. -/
theorem cpc_equation (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζV : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 1}
    {ζu : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 0}
    (hζV : TauCeti.IsSmoothForm 𝓘₇ 1 ζV) (hζu : TauCeti.IsSmoothForm 𝓘₇ 1 ζu)
    (hV : CoreReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs ζV κl yl)
    (hU : CoreReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs ζu κl yl) :
    ∀ q, dhatComp (phiNκ H.Yc κl) ζV ζu q = 0 := by
  have hκ0 : κl ≠ 0 := (S.ht.1.trans_le hκl).ne'
  have hpos : ∀ q, IsPositive (atPoint (k := 3) (phiNκ H.Yc κl) q) :=
    fun q => bcs3_phiNκ_positive H.Yc hκ0 q
  intro q
  obtain ⟨hq0, hqinv⟩ := bcs1_coreChart_zero S q.1 q.2
  have hsm := bcs1_coreChart_smooth S q.1 q.2
  obtain ⟨r, hr, hball⟩ := bcs1_inv_nhds hsm hqinv
  have h0 : dhatComp (M := E7) (chartReading (coreChart H.models.chartY q.1 q.2) (phiNκ H.Yc κl))
      (chartReading (coreChart H.models.chartY q.1 q.2) ζV)
      (chartReading (coreChart H.models.chartY q.1 q.2) ζu) 0 = 0 :=
    tendsto_nhds_unique (cpc_dh_tendsto_limit H hi S P hφs hκl hζV hζu hV hU q.1 q.2)
      (cpc_dh_tendsto_zero H hi S P hφs hκl hV.1 q.1 q.2)
  have hnat := dhatComp_natural (phiNκ H.Yc κl) (bcs3_phiNκ_smooth H.Yc κl) hpos ζV ζu hζV hζu
    isOpen_ball (hsm.contMDiffOn) hball (s := 1) one_pos 0 (mem_ball_self hr)
  simp only [one_pow, one_smul, inv_one] at hnat
  rw [h0] at hnat
  obtain ⟨B, hB⟩ := hqinv
  rw [hq0] at hnat
  have h1 := congrArg Prod.fst hnat
  have h2 := congrArg Prod.snd hnat
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  rw [← hB] at h1 h2
  have e : (q.1, q.2) = q := rfl
  rw [e] at h1 h2
  exact Prod.ext (bcs4_comp_eq_zero _ B h1.symm) (bcs4_comp_eq_zero _ B h2.symm)

/-- **Lemma (decay and non-vanishing of the core limit pair).** Copy of
`bcs3_limit_decay`, `bcs3_limit_nonzero` (`BlowupCoreSplit3.lean`, helpers `bcs3d_*`) for the degree-1
and degree-0 readings: each reading is bounded by `w⁻¹ × formNorm ≤ C₀^{k/2} (ρ(Φ_n 0)/ρ(x_n))^δ`
(bound `≤ 1` from `P.bound`), whose limit is `(κl max(r,1))^δ`; non-vanishing: at the moving points
`p_n → 0` of the fixed chart `c_{(0,yl)}` with `c(p_n) = (0, y₀ n)`, `P.hx` gives
`w⁻¹(formNorm(V♭) + |u|) ≥ P.c > 0` along the sequence, and `bcs3_formNorm_limit` (applied to both
readings) passes it to the limit, so one of `ζV(0,yl)`, `ζu(0,yl)` is non-zero. -/
theorem cpc_props (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζV : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 1}
    {ζu : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 0}
    (hζV : TauCeti.IsSmoothForm 𝓘₇ 1 ζV) (hζu : TauCeti.IsSmoothForm 𝓘₇ 1 ζu)
    (hV : CoreReadConvK S (fun n => flatφ (D (i n)).φ (P.V n)) φs ζV κl yl)
    (hU : CoreReadConvK S (fun n => TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) φs ζu κl yl) :
    ∃ C : ℝ, (∀ q, formNorm (phiNκ H.Yc κl q) (ζV q) + formNorm (phiNκ H.Yc κl q) (ζu q) ≤
        C * (κl * max (H.Yc.ah.r q.2) 1) ^ δ) ∧
      (ζV ((0 : E3), yl) ≠ 0 ∨ ζu ((0 : E3), yl) ≠ 0) := by
  have hbV : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0 (flatφ (D (i n)).φ (P.V n)) ≤ 1 :=
    fun n => le_trans le_self_add (P.bound n)
  have hbU : ∀ n, (H.G.atlas (i n)).weightedNorm 1 δ 0
      (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u n)) ≤ 1 :=
    fun n => le_trans le_add_self (P.bound n)
  refine ⟨H.G.C₀ ^ (((1 : ℕ) : ℝ) / 2) + H.G.C₀ ^ (((0 : ℕ) : ℝ) / 2), fun q => ?_, ?_⟩
  · have h1 := cpcA_limit_decay H hi S _ hbV hφs hκl hV q
    have h2 := cpcA_limit_decay H hi S _ hbU hφs hκl hU q
    have hpos : 0 ≤ (κl * max (H.Yc.ah.r q.2) 1) ^ δ :=
      Real.rpow_nonneg (mul_nonneg (S.ht.1.le.trans hκl) (zero_le_one.trans (le_max_right _ _))) _
    calc _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  · obtain ⟨pn, hpn0, hpnΦ⟩ := cpcA_seq H S hV.2.1
    have l1 := cpcA_limit_at H hi S _ hφs hκl hζV hV hpn0
    have l2 := cpcA_limit_at H hi S _ hφs hκl hζu hU hpn0
    by_contra hcon
    push_neg at hcon
    obtain ⟨hz1, hz2⟩ := hcon
    obtain ⟨hc0, hinv⟩ := bcs1_coreChart_zero S 0 yl
    have hv1 : chartReading (coreChart H.models.chartY 0 yl) ζV 0 = 0 := by
      unfold chartReading
      have : coreChart H.models.chartY 0 yl 0 = ((0 : E3), yl) := hc0
      rw [this, hz1]
      ext v; rfl
    have hv2 : chartReading (coreChart H.models.chartY 0 yl) ζu 0 = 0 := by
      unfold chartReading
      have : coreChart H.models.chartY 0 yl 0 = ((0 : E3), yl) := hc0
      rw [this, hz2]
      ext v; rfl
    rw [hv1, cpcA_formNorm_zero] at l1
    rw [hv2, cpcA_formNorm_zero] at l2
    have hsum := l1.add l2
    rw [add_zero] at hsum
    have hge : P.c ≤ 0 := by
      refine ge_of_tendsto hsum ?_
      filter_upwards [hpnΦ] with n hn
      have h0 := P.hx (φs n)
      beta_reduce
      rw [hn]
      have e := bfD_formNorm_ofFunction ((D (i (φs n))).φ (x (φs n))) (P.u (φs n)) (x (φs n))
      have e2 : ((D (i (φs n))).w δ (x (φs n)))⁻¹ * formNorm ((D (i (φs n))).φ (x (φs n)))
          (TauCeti.RoughForm.ofFunction 𝓘₇ (P.u (φs n)) (x (φs n))) =
          ((D (i (φs n))).w δ (x (φs n)))⁻¹ * |P.u (φs n) (x (φs n))| :=
        congrArg (fun t => ((D (i (φs n))).w δ (x (φs n)))⁻¹ * t) e
      linarith
    exact absurd hge (not_le.2 P.c_pos)

set_option maxHeartbeats 800000 in
/-- **Lemma (core blow-up limit for pairs, `C¹` level, with local `C^{1,α}` readings; assembly).** Includes `LocC1HolderPair`.
Proof: `cpc_limit`, `cpc_holder_pair`, `cpc_equation`, `cpc_props`; `V q := pcSharp (phiNκ q) (ζV q)`,
`u q := ζu q ![]`; `flatφ (phiNκ) V = ζV` (`pcFlat_pcSharp`, `flatφ_eq_pcFlat`, `funext`),
`ofFunction u = ζu` (ext on 0-forms: `Fin 0 → E7` is a subsingleton); `ContMDiff 1 u` from
`isSmoothForm_ofFunction_iff`; `IsKernelDhat0` from `isKernelDhat0_iff_dhatComp`; decay:
`formNorm w (pcFlat w V) = ‖frame w V‖` (`formNorm` pulls back by `F⁻¹`: the 1-form `⟪F V, ·⟫`, whose
norm is `‖F V‖`) and `formNorm w (ofFunction u q) = |u q|`; non-vanishing: `V q = 0 → ζV q = 0`. -/
theorem core_pair_C1' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) :
    ∃ (κl : ℝ) (V : (p : E3 × H.Yc.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × H.Yc.ah.Y → ℝ) (C : ℝ),
      S.t ≤ κl ∧ κl ≤ 1 ∧ TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (phiNκ H.Yc κl) V) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u ∧
      LocC1HolderPair α (flatφ (phiNκ H.Yc κl) V) (TauCeti.RoughForm.ofFunction 𝓘₇ u) ∧
      IsKernelDhat0 (phiNκ H.Yc κl) V u ∧
      (∀ p, ‖(frame (phiNκ H.Yc κl p) : E7 ≃L[ℝ] E7) (V p)‖ + |u p| ≤
        C * (κl * max (H.Yc.ah.r p.2) 1) ^ δ) ∧
      ∃ p, V p ≠ 0 ∨ u p ≠ 0 := by
  obtain ⟨φs, κl, yl, ζV, ζu, hφs, hκt, hκ1, hζV, hζu, hV, hU⟩ := cpc_limit H hi S P
  have hH := cpc_holder_pair H hi S P hφs hζV hζu hV hU
  have hEq := cpc_equation H hi S P hφs hκt hζV hζu hV hU
  obtain ⟨C, hdec, hne⟩ := cpc_props H hi S P hφs hκt hζV hζu hV hU
  have hκpos : κl ≠ 0 := (S.ht.1.trans_le hκt).ne'
  set Vf : (p : E3 × H.Yc.ah.Y) → TangentSpace 𝓘₇ p :=
    fun p => pcSharp (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 1) ζV p) with hVf
  set uf : E3 × H.Yc.ah.Y → ℝ := fun p => atPoint (k := 0) ζu p ![] with huf
  have hflat : flatφ (phiNκ H.Yc κl) Vf = ζV := by
    funext p
    exact (flatφ_eq_pcFlat (phiNκ H.Yc κl) Vf p).trans
      (pcFlat_pcSharp (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 1) ζV p))
  have hfun : TauCeti.RoughForm.ofFunction 𝓘₇ uf = ζu := by
    funext p
    exact cpcA_alt0_ext rfl
  refine ⟨κl, Vf, uf, C, hκt, hκ1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hflat]; exact hζV
  · exact TauCeti.isSmoothForm_ofFunction_iff.1 (by rw [hfun]; exact hζu)
  · rw [hflat, hfun]; exact hH
  · rw [isKernelDhat0_iff_dhatComp, hflat, hfun]; exact hEq
  · intro p
    have h1 : formNorm (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 1) ζV p) +
        formNorm (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 0) ζu p) ≤
        C * (κl * max (H.Yc.ah.r p.2) 1) ^ δ := hdec p
    have e1 : formNorm (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 1) ζV p) =
        ‖(frame (atPoint (k := 3) (phiNκ H.Yc κl) p) : E7 ≃L[ℝ] E7) (Vf p)‖ :=
      cpcA_formNorm_sharp (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 1) ζV p)
    have hz : atPoint (k := 0) ζu p = atPoint (k := 0) (TauCeti.RoughForm.ofFunction 𝓘₇ uf) p := by
      rw [hfun]
    have e2 : formNorm (atPoint (k := 3) (phiNκ H.Yc κl) p) (atPoint (k := 0) ζu p) = |uf p| :=
      (congrArg (formNorm (atPoint (k := 3) (phiNκ H.Yc κl) p)) hz).trans
        (bfD_formNorm_ofFunction (atPoint (k := 3) (phiNκ H.Yc κl) p) uf p)
    rw [e1, e2] at h1
    exact h1
  · refine ⟨((0 : E3), yl), ?_⟩
    rcases hne with h | h
    · left
      intro hV0
      apply h
      have hp : ζV ((0 : E3), yl) = pcFlat (atPoint (k := 3) (phiNκ H.Yc κl) ((0 : E3), yl))
          (Vf ((0 : E3), yl)) :=
        (congrFun hflat ((0 : E3), yl)).symm.trans
          (flatφ_eq_pcFlat (phiNκ H.Yc κl) Vf ((0 : E3), yl))
      rw [hp, hV0]
      exact cpcA_pcFlat_zero _
    · right
      intro hu0
      apply h
      exact cpcA_alt0_ext hu0

set_option maxHeartbeats 800000 in
/-- **Lemma (regularity of the core kernel pairs).** Pair version of
`core_kernel_smooth'` (`BlowupCoreSplit5.lean`, proof there), with the `C^{1,α}` hypothesis
`LocC1HolderPair` (needed: `C¹ ⇒ C^{1,α}` for first-order systems is not
available). Proof: at `q`, the common chart `Φ` of `hH`, shrink `r` (`bcs1_inv_nhds`);
`isKernelDhat0_iff_dhatComp` and `dhatComp_natural` (`s = 1`) give `dhatComp(Φ^*phiNκ, Φ^*V♭, Φ^*u) = 0`
on `B(0,r)`; `bcs5_admissible` makes `Φ^*phiNκ` admissible on a smaller ball; `pair_linear_regularity`
gives `C^∞` readings near `0`; so `V♭` and `ofFunction u` are `C^∞` forms (`bcs2_isSmoothForm_of_charts`,
`m = ∞`), `u` is `C^∞` (`isSmoothForm_ofFunction_iff`), and `V = pcSharp (phiNκ) V♭` (`pcSharp_pcFlat`)
is a `C^∞` section (`pcSharp` smooth in `w` on positive forms by `fac_symGw_smooth`, `phiNκ` smooth and
positive; read the tangent bundle in the trivial charts of `E3 × Y`, `contMDiff_tangentBundle`-type
lemmas as in `SpacesFlat`/`AdmPair`). -/
theorem core_pair_smooth' (Y : CoreY) {κ : ℝ} (hκ : 0 < κ) (hα : 0 < α) (hα1 : α < 1)
    (V : (p : E3 × Y.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × Y.ah.Y → ℝ)
    (hV : TauCeti.IsSmoothForm 𝓘₇ 1 (flatφ (phiNκ Y κ) V)) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u)
    (hH : LocC1HolderPair α (flatφ (phiNκ Y κ) V) (TauCeti.RoughForm.ofFunction 𝓘₇ u))
    (hker : IsKernelDhat0 (phiNκ Y κ) V u) :
    ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞ (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u := by
  have hpos : ∀ q, IsPositive (atPoint (k := 3) (phiNκ Y κ) q) := fun q =>
    bcs3_phiNκ_positive Y hκ.ne' q
  have hsm1 := bcs3_phiNκ_smooth Y κ
  have hfu : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hdh := (isKernelDhat0_iff_dhatComp (phiNκ Y κ) V u).1 hker
  have key : ∀ q : E3 × Y.ah.Y, ∃ Φ : E7 → E3 × Y.ah.Y, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ Φ 0 = q ∧
      (mfderiv 𝓘₇ 𝓘₇ Φ 0).IsInvertible ∧ ∃ r > 0,
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartReading Φ (flatφ (phiNκ Y κ) V)) (ball 0 r) ∧
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u))
        (ball 0 r) := by
    intro q
    obtain ⟨Φ, hΦ, h0, hinv, r, hr, C, hcd1, hH1, hcd2, hH2⟩ := hH q
    obtain ⟨r1, hr1, hinv1⟩ := bcs1_inv_nhds hΦ hinv
    set r' := min r r1 with hr'
    have hr'pos : 0 < r' := lt_min hr hr1
    have hsub : ball (0 : E7) r' ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
    have hinvb : ∀ p ∈ ball (0 : E7) r', (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := fun p hp =>
      hinv1 p (by
        have := ball_subset_ball (min_le_right r r1) hp
        simpa using this)
    have hbgsm : ContDiff ℝ ∞ (chartReading Φ (phiNκ Y κ)) := bcs5_chartReading_smooth hΦ hsm1
    have hchart := dhatComp_natural (phiNκ Y κ) hsm1 hpos (flatφ (phiNκ Y κ) V)
      (TauCeti.RoughForm.ofFunction 𝓘₇ u) hV hfu (c := Φ) (V := ball 0 r') isOpen_ball
      hΦ.contMDiffOn hinvb (s := 1) one_pos
    have hbgpos : IsPositive (atPoint (k := 3) (chartReading Φ (phiNκ Y κ)) 0) :=
      bcs3_reading_pos Y hκ.ne' hinv
    obtain ⟨c₀, hc₀, hc₀r, C₀, hadm⟩ := bcs5_admissible hα1.le (chartReading Φ (phiNκ Y κ)) hr'pos
      (hbgsm.contDiffOn) hbgpos
    have hcb : ball (0 : E7) c₀ ⊆ ball 0 r' := ball_subset_ball hc₀r
    have heq : ∀ p ∈ ball (0 : E7) c₀, dhatComp (M := E7) (chartReading Φ (phiNκ Y κ))
        (chartReading Φ (flatφ (phiNκ Y κ) V))
        (chartReading Φ (TauCeti.RoughForm.ofFunction 𝓘₇ u)) p = 0 := by
      intro p hp
      have h1 := hchart p (hcb hp)
      simp only [one_pow, one_smul, inv_one] at h1
      rw [h1, hdh (Φ p)]
      refine Prod.ext ?_ ?_ <;> (ext v; rfl)
    obtain ⟨r2, hr2, hsm⟩ := pair_linear_regularity hα hα1 hc₀ hadm
      (hcd1.mono (hcb.trans hsub)) (hcd2.mono (hcb.trans hsub))
      (hH1.mono (hcb.trans hsub)) (hH2.mono (hcb.trans hsub)) heq
    refine ⟨Φ, hΦ, h0, hinv, min r2 r', lt_min hr2 hr'pos, ?_, ?_⟩
    · exact hsm.1.mono (ball_subset_ball (min_le_left _ _))
    · exact hsm.2.mono (ball_subset_ball (min_le_left _ _))
  have hVinf : TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ (phiNκ Y κ) V) :=
    bcs2_isSmoothForm_of_charts (⊤ : ℕ∞) _ fun q => by
      obtain ⟨Φ, hΦ, h0, hinv, r, hr, h1, -⟩ := key q
      exact ⟨Φ, hΦ, h0, hinv, r, hr, h1⟩
  have huinf : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    bcs2_isSmoothForm_of_charts (⊤ : ℕ∞) _ fun q => by
      obtain ⟨Φ, hΦ, h0, hinv, r, hr, -, h2⟩ := key q
      exact ⟨Φ, hΦ, h0, hinv, r, hr, h2⟩
  refine ⟨?_, TauCeti.isSmoothForm_ofFunction_iff.1 huinf⟩
  have h := cpcA_sharp_smooth (phiNκ Y κ) hsm1 hpos (flatφ (phiNκ Y κ) V) hVinf
  have hVeq : (fun p => (⟨p, pcSharp (atPoint (k := 3) (phiNκ Y κ) p)
      (atPoint (k := 1) (flatφ (phiNκ Y κ) V) p)⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) =
      fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y)) := by
    funext p
    have : pcSharp (atPoint (k := 3) (phiNκ Y κ) p) (atPoint (k := 1) (flatφ (phiNκ Y κ) V) p) =
        V p := by
      rw [flatφ_eq_pcFlat]
      exact pcSharp_pcFlat _ _
    exact congrArg (fun X => (⟨p, X⟩ : TangentBundle 𝓘₇ (E3 × Y.ah.Y))) this
  rw [hVeq] at h
  exact h

/-- **Lemma on passing to the limit for pairs, core case (from `core_pair_C1'`, `core_pair_smooth'`,
`core_pair_rescale'`).** -/
theorem lem_passing_core_pair'' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) :
    ∃ (V : (p : E3 × H.Yc.ah.Y) → TangentSpace 𝓘₇ p) (u : E3 × H.Yc.ah.Y → ℝ) (C : ℝ),
      ContMDiff 𝓘₇ (𝓘(ℝ, E7)).tangent ∞
        (fun p => (⟨p, V p⟩ : TangentBundle 𝓘₇ (E3 × H.Yc.ah.Y))) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ IsKernelDhat0 (phiN H.Yc) V u ∧
      (∀ p, ‖(frame (phiN H.Yc p) : E7 ≃L[ℝ] E7) (V p)‖ + |u p| ≤
        C * (1 + H.Yc.ah.r p.2) ^ δ) ∧
      ∃ p, V p ≠ 0 ∨ u p ≠ 0 := by
  obtain ⟨κl, V, u, C, hκt, hκ1, hV1, hu1, hH, hker, hdec, hne⟩ := core_pair_C1' H hi S P
  have hκ : 0 < κl := S.ht.1.trans_le hκt
  obtain ⟨hVs, hus⟩ := core_pair_smooth' H.Yc hκ H.hα H.hα1 V u hV1 hu1 hH hker
  exact core_pair_rescale' H.Yc hκ hκ1 H.hδ0 V u hVs hus hker hdec hne

/-- **Core case of the uniform estimate for the gauge pairs `(V,u)` (from `lem_passing_core_pair''` and `prop_corevector`).** -/
theorem pair_core_absurd'' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (P : ContraPairs H i x) : False := by
  obtain ⟨V, u, C, hV, hu, hker, hdec, p, hp⟩ := lem_passing_core_pair'' H hi S P
  obtain ⟨hV0, hu0⟩ := prop_corevector H.Yc H.hδ0 V u hV hu hker hdec
  rcases hp with hp | hp
  · exact hp (hV0 p)
  · exact hp (hu0 p)

end Existence
end EinsteinSmallDiameter
