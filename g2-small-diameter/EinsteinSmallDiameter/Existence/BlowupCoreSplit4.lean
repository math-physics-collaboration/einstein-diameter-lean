import EinsteinSmallDiameter.Existence.BlowupCoreSplit3
import EinsteinSmallDiameter.Existence.BlowupEquation
import EinsteinSmallDiameter.Existence.BlowupCoreSplit4Aux1
import EinsteinSmallDiameter.Existence.BlowupCoreSplit4Aux2

/-!
# Core blow-up, split 4: the limit equation

At `q ∈ ℝ³ × Y`, in the centred chart `c_q`, the `𝒟_𝖳`-components of the rescaled readings at `0`
(background `ρ⁻³(Ψ_n ∘ c_q)^*φ`) tend both to the components of `(c_q^*phiNκ κl, c_q^*ζ)` at `0`
(`bcs4_dT_tendsto_limit`, continuity) and to `0` (`bcs4_dT_tendsto_zero`, smallness of `𝒟_𝖳η`); by
naturality (`bcs4_dT_chart`, generic) the components of `(phiNκ κl, ζ)` vanish at `q`, and
`bcs4_isKernel_iff_dT` (generic) turns this into `IsKernelDT0`.
The generic lemmas `bcs4_isKernel_iff_dT`, `bcs4_dT_chart` are reused for `core_kernel_smooth'` and
`core_kernel_rescale'` (`BlowupCoreSplit5.lean`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- **Lemma (generic).** For a background `φ` positive everywhere, the vanishing of the three
`𝒟_𝖳`-components (`dTComponents`) at every point is equivalent to `IsKernelDT0 φ ζ`.
Proof: first components agree; second: `fderiv ℝ Theta (φ y) (ζ y) = starφ (φ y) _ (opSφ (φ y) (ζ y))`
for every `y` (`fderiv_Theta_eq_star_opS`, positivity), so the two forms inside `mextDeriv` are equal
(`funext`); third: as in the proof of `dTComponents_const_eq_zero` (`BlowupEquation.lean`):
`gaugeForm φ ω x = 0` iff `gaugeFun φ ω x Z = 0` for all `Z` (`gaugeForm` is `∑ᵢ gaugeFun … eᵢ • dxⁱ`,
`LocalScaledDefs.lean`; `gaugeFun` linear in `Z`, `csn_gaugeFun_add` and the smul lemma). -/
theorem bcs4_isKernel_iff_dT {N : Type} [TopologicalSpace N] [ChartedSpace E7 N]
    [IsManifold 𝓘₇ ∞ N] (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hpos : ∀ q, IsPositive (φ q)) :
    (∀ q, dTComponents φ ζ q = 0) ↔ IsKernelDT0 φ ζ := by
  have hS : (fun y => (fderiv ℝ Theta (φ y) (ζ y) : Alt 4)) =
      fun y => starφ (φ y) three_add_four (opSφ (φ y) (ζ y)) := by
    funext y; exact fderiv_Theta_eq_star_opS (hpos y) (ζ y)
  constructor
  · intro h
    refine ⟨fun q => ?_, fun q => ?_, fun q Z => ?_⟩
    · have := congrArg Prod.fst (h q)
      simpa [dTComponents] using this
    · have := congrArg (fun t => t.2.1) (h q)
      simp only [dTComponents, Prod.snd_zero, Prod.fst_zero] at this
      rw [← hS]; exact this
    · have h3 := congrArg (fun t => t.2.2) (h q)
      simp only [dTComponents, Prod.snd_zero] at h3
      have h4 : (atPoint (k := 1) (gaugeForm φ (fun y => opTφ (φ y) (ζ y))) q : Alt 1) ![Z] = 0 := by
        rw [h3]; rfl
      have h5 := csn_gaugeForm_apply φ (fun y => opTφ (φ y) (ζ y)) q ![Z]
      simp only [Matrix.cons_val_zero] at h5
      rw [← h5]; exact h4
  · rintro ⟨h1, h2, h3⟩ q
    refine Prod.ext (h1 q) (Prod.ext ?_ ?_)
    · show atPoint (k := 5) (TauCeti.mextDeriv (fun y => (fderiv ℝ Theta (φ y) (ζ y) : Alt 4))) q = 0
      rw [hS]; exact h2 q
    · show atPoint (k := 1) (gaugeForm φ (fun y => opTφ (φ y) (ζ y))) q = 0
      ext v
      have h5 := csn_gaugeForm_apply φ (fun y => opTφ (φ y) (ζ y)) q v
      have h6 : (atPoint (k := 1) (gaugeForm φ (fun y => opTφ (φ y) (ζ y))) q : Alt 1) v =
          gaugeFun φ (fun y => opTφ (φ y) (ζ y)) q (v 0) := h5
      rw [h6, h3 q]; rfl

/-- **Lemma (generic naturality of `𝒟_𝖳`).** For a smooth positive background `φ` and a `C¹`
form `ζ` on `N`, and a map `c : ℝ⁷ → N` smooth with invertible differential on the open `V`: at
`p ∈ V`, the components of the readings are the pull-backs by `mfderiv c p` of the components at `c p`.
Proof: copy `be_dT_natural_map` (`BlowupEquationAux.lean`) with `M.M` replaced by `N`, `s = 1`, no `τ₀`
term: first component `chartReading_mextDeriv`; second via `csn_isSmoothForm_dTheta` and pointwise
naturality of `fderiv Θ` (`csn_tr_pullAlt`/`Theta_pullAlt`); third: naturality of `codiff3`, `inner2φ`,
`inner3φ`, `ι_Z` under the pointwise equivalences (`csn_inner2φ_pullAlt`, `csn_inner3φ_pullAlt`,
`csn_starφ_pullAlt`, `csn_opTφ_pullAlt`). (`[T2Space N]` is needed by `csn_isSmoothForm_*`; automatic for `E3 × Y`.)
`ContMDiffOn` on `V` suffices because every quantity at `p`
depends only on the germs at `p` (if the copy needs global smoothness, first prove the case
`ContMDiff c` and reduce by `bcs1_exists_chart`-type cut-offs). -/
theorem bcs4_dT_chart {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] [IsManifold 𝓘₇ ∞ N]
    [T2Space N]
    (φ ζ : TauCeti.RoughForm 𝓘₇ N ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ q, IsPositive (φ q)) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) {c : E7 → N}
    {V : Set E7} (hV : IsOpen V) (hc : ContMDiffOn 𝓘₇ 𝓘₇ ∞ c V)
    (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ c p).IsInvertible) :
    ∀ p ∈ V, dTComponents (M := E7) (chartReading c φ) (chartReading c ζ) p =
      ((dTComponents φ ζ (c p)).1.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p),
        (dTComponents φ ζ (c p)).2.1.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p),
        (dTComponents φ ζ (c p)).2.2.compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ c p)) := by
  intro p hp
  have h := bcs4a_dT_scaled φ ζ hφ (fun x => hpos x) hζ hV hc hinv (c := 1) one_ne_zero p hp
  simp only [one_pow, one_smul] at h
  exact h

/-- The `𝒟_𝖳`-components at `0` of the rescaled reading in the core chart `(t₀, y)` of the member
`φs n`, with background the rescaled reading of `φ` (core analogue of `flatDT`). -/
noncomputable def coreDT {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : CoreSeq H i x) (F : ContraForms H i x) (φs : ℕ → ℕ) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) (n : ℕ) : Alt 4 × Alt 5 × Alt 1 :=
  dTComponents (M := E7)
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (fun q' => S.Ψ (φs n) (t₀ + tProj q') (H.models.chartY y (wProj q'))) (D (i (φs n))).φ q)
    (coreRdK S F.η (φs n) t₀ y) 0

/-- An `ε`-closeness statement for every `ε > 0` gives convergence (helper of `bcs4_dT_tendsto_limit`). -/
theorem bcs4_tendsto_of_eps {E : Type*} [NormedAddCommGroup E] {f : ℕ → E} {g : E}
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ‖f n - g‖ ≤ ε) : Tendsto f atTop (𝓝 g) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h (ε / 2) (half_pos hε)] with n hn
  rw [dist_eq_norm]
  linarith

set_option maxHeartbeats 800000 in
/-- **Lemma (continuity of `𝒟_𝖳` in `C¹`).** `coreDT … t₀ y n → dTComponents(c^*phiNκ κl, c^*ζ)(0)`.
Proof: copy `flat_dT_tendsto_limit` (`BlowupEquation.lean`): by `dTComponents_first_order`
(`ChartSystemSymbol.lean`; backgrounds `C²` and positive near `0`, readings `C¹` near `0`) each side
is a continuous function (`symDT_smooth`, continuity of `symBDT` in its arguments near positive `w`)
of the 1-jets at `0`; the jets converge: background by `bcs3_bg_conv` (value and derivative at `0`),
form by `hconv` (chart `(t₀, y)`, `p = 0 ∈ closedBall 0 (1/8)`). Limit background positive at `0`
(`bcs3_reading_pos`, `bcs1_coreChart_zero`), `C^∞` (`bcs3_phiNκ_smooth`, `bcs1_coreChart_smooth`);
limit reading `C¹` (`hζ`). -/
theorem bcs4_dT_tendsto_limit (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConv S F φs ζ κl yl) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : H.Yc.ah.Y) :
    Tendsto (coreDT S F φs t₀ y) atTop
      (𝓝 (dTComponents (M := E7) (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl))
        (chartReading (coreChart H.models.chartY t₀ y) ζ) 0)) := by
  have hκ0 : κl ≠ 0 := (S.ht.1.trans_le hκl).ne'
  obtain ⟨hc0, hcinv⟩ := bcs1_coreChart_zero S t₀ y
  have hcs := bcs1_coreChart_smooth S t₀ y
  have hf0 : ContDiff ℝ 1 (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl)) :=
    contDiff_chartReading _ hcs _ ((bcs3_phiNκ_smooth H.Yc κl).of_le (by simp))
  have hg0 : ContDiff ℝ 1 (chartReading (coreChart H.models.chartY t₀ y) ζ) :=
    contDiff_chartReading _ hcs _ hζ
  have hpos : IsPositive (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) 0) :=
    bcs3_reading_pos H.Yc hκ0 hcinv
  obtain ⟨bg, hbg⟩ : ∃ bg : ℕ → E7 → Alt 3, bg = fun n q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
    chartReading (fun q' => S.Ψ (φs n) (t₀ + tProj q') (H.models.chartY y (wProj q')))
      (D (i (φs n))).φ q := ⟨_, rfl⟩
  obtain ⟨zt, hzt⟩ : ∃ zt : ℕ → E7 → Alt 3, zt = fun n => rescRead (D (i (φs n))) δ (x (φs n))
    (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (F.η (φs n)) := ⟨_, rfl⟩
  have hsm : ∀ᶠ n in atTop, ContMDiff 𝓘₇ 𝓘₇ ∞
      (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) := by
    filter_upwards [hφs.tendsto_atTop.eventually (bcs1_eventually_inside H hi S t₀ y)] with n hn
    have h := ((S.charts (φs n)).2.2 t₀ hn.1 y hn.2.1).1
    rw [S.hY (φs n)] at h
    exact h
  have hdb : ∀ᶠ n in atTop, DifferentiableAt ℝ (bg n) 0 := by
    filter_upwards [hsm] with n hn
    rw [hbg]
    exact ((contDiff_chartReading _ hn _ ((D (i (φs n))).smooth.of_le (by simp))).const_smul _).differentiable
      (by simp) _
  have hdz : ∀ᶠ n in atTop, DifferentiableAt ℝ (zt n) 0 := by
    filter_upwards [hsm] with n hn
    rw [hzt]
    exact (rescRead_contDiff _ δ _ hn (F.smooth (φs n))).differentiable (by simp) _
  have hB := bcs3_bg_conv H hi S hφs hconv.1 t₀ y
  have h1 : Tendsto (fun n => bg n 0) atTop
      (𝓝 (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) 0)) :=
    by
      apply bcs4_tendsto_of_eps
      intro ε hε
      filter_upwards [hB ε hε] with n hn
      rw [hbg]; exact (hn 0 (by simp)).1
  have h3 : Tendsto (fun n => fderiv ℝ (bg n) 0) atTop
      (𝓝 (fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl)) 0)) :=
    be_tendsto_clm fun ε hε => by
      filter_upwards [hB ε hε] with n hn
      rw [hbg]; exact (hn 0 (by simp)).2
  have hC := hconv.2.2 t₀ y
  have h2 : Tendsto (fun n => zt n 0) atTop (𝓝 (chartReading (coreChart H.models.chartY t₀ y) ζ 0)) :=
    by
      apply bcs4_tendsto_of_eps
      intro ε hε
      filter_upwards [hC ε hε] with n hn
      rw [hzt]; exact (hn 0 (by simp)).1
  have h4 : Tendsto (fun n => fderiv ℝ (zt n) 0) atTop
      (𝓝 (fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) ζ) 0)) :=
    be_tendsto_clm fun ε hε => by
      filter_upwards [hC ε hε] with n hn
      rw [hzt]; exact (hn 0 (by simp)).2
  have hfin := be_dT_tendsto hpos (hf0.differentiable (by simp) _) (hg0.differentiable (by simp) _)
    hdb hdz h1 h2 h3 h4
  have hflat : coreDT S F φs t₀ y = fun n => dTComponents (M := E7) (bg n) (zt n) 0 := by
    rw [hbg, hzt]; rfl
  rw [hflat]
  exact hfin

set_option maxHeartbeats 800000 in
/-- **Lemma (the readings of `𝒟_𝖳 η` vanish in the limit).** `coreDT … t₀ y n → 0`.
Proof: copy `flat_dT_tendsto_zero` (`BlowupEquation.lean`) with the core data: eventually the chart is
inside the model (`bcs1_eventually_inside`), `Φ_n = Ψ_{φs n} ∘ c_{t₀,y}` is smooth (`S.charts`) with
invertible differential near `0` (positivity of the background, `bcs3_bg_conv` + `bcs3_reading_pos`,
then `be_inv_of_pos`); linearity of `dTComponents` in the form; `dT_natural_map` (`s = ρ(x_n)`);
the `τ₀` term: `|ρ(x_n) τ₀| ≤ |τ₀| L_b → 0` (`H.scales`, `hi`) times bounded readings
(`bcs2_bounded_one`); the main term: (A8) `S.atlas` at `p = 0` with `r = S.t ≤ κ` gives `Φ_n = Φ_z ∘ τ`
near `0`, `‖Dτ‖ ≤ CA t`, and the atlas readings of `Pη`, `dΘ'η`, `𝔤*(𝖳η)` at `τ 0 = 0` are bounded by
`w(z) ρ(z)⁻¹ ×` the three `C^{0,α}_{δ;1}` norms, which tend to `0` (`F.hD`); `w(z)/w(x_n)` and
`ρ(z)/ρ(x_n)` stay bounded (weight clause of `S.charts` at `p = 0`: ratio → `κl max(r y, 1)`). -/
theorem bcs4_dT_tendsto_zero (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl)
    (hκ : Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl)) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) :
    Tendsto (coreDT S F φs t₀ y) atTop (𝓝 0) := by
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
  have hDφ := F.hD.comp hφs.tendsto_atTop
  have hfin : ∀ᶠ n in atTop, ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).P (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).dThetaPrime (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).gaugeT (F.η (φs n)))) < ⊤ :=
    hDφ.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have hEt : Tendsto (fun n => ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).P (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).dThetaPrime (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).gaugeT (F.η (φs n)))).toReal) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hDφ
    rw [ENNReal.toReal_zero] at h
    exact h
  have hτ : Tendsto (fun n => |(D (i (φs n))).τ₀| * (D (i (φs n))).Lb) atTop (𝓝 0) :=
    H.scales.τ₀_Lb.comp (hi.comp hφs.tendsto_atTop)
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
  -- bound of the `τ₀`-term
  obtain ⟨CG, hCG0, hCG⟩ : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ a b : Alt 3, ‖a - P0‖ ≤ η / 2 →
      ‖b‖ ≤ Λ ^ 3 * H.G.C₀ ^ ((3 : ℝ) / 2) * dm ^ δ → ‖(fderiv ℝ Theta a b : Alt 4)‖ ≤ CG := by
    set Kc : Set (Alt 3 × Alt 3) := closedBall P0 (η / 2) ×ˢ
      closedBall (0 : Alt 3) (Λ ^ 3 * H.G.C₀ ^ ((3 : ℝ) / 2) * dm ^ δ) with hKc
    have hKcomp : IsCompact Kc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hsub : Kc ⊆ {p : Alt 3 × Alt 3 | IsPositive p.1} := by
      intro p hp
      have : ‖p.1 - P0‖ < η := by
        have := (mem_closedBall_iff_norm.1 (mem_prod.1 hp).1)
        linarith
      exact (hframe p.1 this).1
    obtain ⟨C, hC⟩ := hKcomp.exists_bound_of_continuousOn
      (csn_contDiffOn_fderivTheta.continuousOn.mono hsub)
    refine ⟨max C 0, le_max_right _ _, fun a b ha hb => (hC (a, b) ⟨?_, ?_⟩).trans (le_max_left _ _)⟩
    · exact mem_closedBall_iff_norm.2 ha
    · exact mem_closedBall_zero_iff.2 hb
  obtain ⟨εn, hεn'⟩ : ∃ εn : ℕ → ℝ≥0∞, εn = fun n =>
      ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).P (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).dThetaPrime (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).gaugeT (F.η (φs n)))) := ⟨_, rfl⟩
  have hfin' : ∀ᶠ n in atTop, εn n < ⊤ := by rw [hεn']; exact hfin
  have hEt' : Tendsto (fun n => (εn n).toReal) atTop (𝓝 0) := by rw [hεn']; exact hEt
  have hn : ∀ᶠ n in atTop,
      ‖(coreDT S F φs t₀ y n).1‖ ≤ Λ ^ (3 + 1) * H.G.C₀ ^ (((3 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) + |(D (i (φs n))).τ₀| * (D (i (φs n))).ρ (x (φs n)) * CG ∧
      ‖(coreDT S F φs t₀ y n).2.1‖ ≤ Λ ^ (4 + 1) * H.G.C₀ ^ (((4 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) ∧
      ‖(coreDT S F φs t₀ y n).2.2‖ ≤ Λ ^ (0 + 1) * H.G.C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) *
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
    have hflat : coreDT S F φs t₀ y n = ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
        dTComponents (M := E7) (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
          chartReading (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q)))
            (D (i (φs n))).φ q)
          (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
          chartReading (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q)))
            (F.η (φs n)) q) 0 := by
      have hrd : coreRdK S F.η (φs n) t₀ y = fun q => ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
          (((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading
            (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (F.η (φs n)) q) := by
        funext q; simp only [coreRdK, rescReadK, smul_smul]
      unfold coreDT
      rw [hrd]
      exact be_dT_smul _ _ _ _
    rw [hflat]
    have hP : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).P (F.η (φs n))) ≤ εn n := by
      rw [hεn']; exact le_self_add.trans le_self_add
    have hdT : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).dThetaPrime (F.η (φs n))) ≤ εn n := by
      rw [hεn']; exact le_add_self.trans le_self_add
    have hg : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).gaugeT (F.η (φs n))) ≤ εn n := by
      rw [hεn']; exact le_add_self
    exact bcs4b_zero_step (D (i (φs n))) (H.G.atlas (i (φs n))) hc₀ hδ0 (x (φs n)) P0 hΦ
      isOpen_ball (mem_ball_self hr) hball hΛ hup
      (F.η (φs n)) (F.smooth (φs n)) hf.ne hP hdT hg (F.bound (φs n)) hdmpos hdn' hCG0 hCG hbn
  have hlim : ∀ K : ℝ, Tendsto (fun n => K * (dm ^ δ * dm⁻¹ * (εn n).toReal)) atTop (𝓝 0) := fun K => by
    simpa using (hEt'.const_mul (dm ^ δ * dm⁻¹)).const_mul K
  have hτ' : Tendsto (fun n => |(D (i (φs n))).τ₀| * (D (i (φs n))).Lb * CG) atTop (𝓝 0) := by
    simpa using hτ.mul_const CG
  have z1 : Tendsto (fun n => (coreDT S F φs t₀ y n).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => Λ ^ (3 + 1) * H.G.C₀ ^ (((3 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) + |(D (i (φs n))).τ₀| * (D (i (φs n))).Lb * CG) ?_ ?_
    · filter_upwards [hn] with n h
      refine h.1.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((D (i (φs n))).ρ_le_Lb _) (abs_nonneg _)) hCG0
    · simpa using (hlim _).add hτ'
  have z2 : Tendsto (fun n => (coreDT S F φs t₀ y n).2.1) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.2.1) (hlim _)
  have z3 : Tendsto (fun n => (coreDT S F φs t₀ y n).2.2) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.2.2) (hlim _)
  exact z1.prodMk_nhds (z2.prodMk_nhds z3)

/-- Pulling back an alternating form by an equivalence is injective (helper of `core_limit_equation'`). -/
theorem bcs4_comp_eq_zero {k : ℕ} (a : Alt k) (B : E7 ≃L[ℝ] E7)
    (h : a.compContinuousLinearMap (B : E7 →L[ℝ] E7) = 0) : a = 0 := by
  ext v
  have := congrArg (fun f : Alt k => f (fun i => B.symm (v i))) h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply] at this
  have e : (⇑(B : E7 →L[ℝ] E7) ∘ fun i => B.symm (v i)) = v := by funext i; simp
  rw [e] at this
  simpa using this

/-- **Lemma (assembly: the core limit equation).** Same statement as `core_limit_equation`.
Proof: `bcs4_isKernel_iff_dT` (`phiNκ κl` positive: `bcs3_phiNκ_positive`, `κl ≥ t > 0`); for `q`,
chart `c = c_q` (`t₀ = q.1`, `y = q.2`): `tendsto_nhds_unique` of `bcs4_dT_tendsto_limit` and
`bcs4_dT_tendsto_zero` (`hconv.1` for `κ_n → κl`) gives `dTComponents (c^*phiNκ, c^*ζ)(0) = 0`;
`bcs4_dT_chart` at `p = 0` with `V` a ball of invertibility (`bcs1_inv_nhds`, `bcs1_coreChart_smooth`,
`bcs1_coreChart_zero`) rewrites it as the pull-back by the invertible `mfderiv c 0` of
`dTComponents (phiNκ κl) ζ (c 0)`, hence that vanishes (`compContinuousLinearMap` by an equivalence is
injective), and `c 0 = q`. -/
theorem core_limit_equation' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {κl : ℝ} (hκl : S.t ≤ κl) {yl : H.Yc.ah.Y}
    {ζ : TauCeti.RoughForm 𝓘₇ (E3 × H.Yc.ah.Y) ℝ 3} (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    (hconv : CoreReadConv S F φs ζ κl yl) : IsKernelDT0 (phiNκ H.Yc κl) ζ := by
  have hκ0 : κl ≠ 0 := (S.ht.1.trans_le hκl).ne'
  have hpos : ∀ q, IsPositive (phiNκ H.Yc κl q) := fun q => bcs3_phiNκ_positive H.Yc hκ0 q
  refine (bcs4_isKernel_iff_dT (phiNκ H.Yc κl) ζ hpos).1 fun q => ?_
  obtain ⟨hq0, hqinv⟩ := bcs1_coreChart_zero S q.1 q.2
  have hsm := bcs1_coreChart_smooth S q.1 q.2
  obtain ⟨r, hr, hball⟩ := bcs1_inv_nhds hsm hqinv
  have h0 : dTComponents (M := E7) (chartReading (coreChart H.models.chartY q.1 q.2) (phiNκ H.Yc κl))
      (chartReading (coreChart H.models.chartY q.1 q.2) ζ) 0 = 0 :=
    tendsto_nhds_unique (bcs4_dT_tendsto_limit H hi S F hφs hκl hζ hconv q.1 q.2)
      (bcs4_dT_tendsto_zero H hi S F hφs hκl hconv.1 q.1 q.2)
  have hnat := bcs4_dT_chart (phiNκ H.Yc κl) ζ (bcs3_phiNκ_smooth H.Yc κl) hpos hζ isOpen_ball
    (hsm.contMDiffOn) hball 0 (mem_ball_self hr)
  rw [h0] at hnat
  obtain ⟨B, hB⟩ := hqinv
  rw [hq0] at hnat
  have h1 := congrArg Prod.fst hnat
  have h2 := congrArg (fun t => t.2.1) hnat
  have h3 := congrArg (fun t => t.2.2) hnat
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  rw [← hB] at h1 h2 h3
  have e : (q.1, q.2) = q := rfl
  rw [e] at h1 h2 h3
  exact Prod.ext (bcs4_comp_eq_zero _ B h1.symm) (Prod.ext (bcs4_comp_eq_zero _ B h2.symm)
    (bcs4_comp_eq_zero _ B h3.symm))

end Existence
end EinsteinSmallDiameter
