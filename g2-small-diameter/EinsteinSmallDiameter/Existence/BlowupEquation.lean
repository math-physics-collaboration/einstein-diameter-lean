import EinsteinSmallDiameter.Existence.BlowupFlat
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.BlowupEquationAux
import EinsteinSmallDiameter.Existence.BlowupEquationAux2
import EinsteinSmallDiameter.Existence.BlowupEquationAux3
import EinsteinSmallDiameter.Existence.BlowupEquationAux4
import EinsteinSmallDiameter.Existence.BlowupEquationAux5
import EinsteinSmallDiameter.Existence.BlowupReadings

/-!
# Decomposition of `flat_limit_equation`

`flatDT S F φs y n` is the triple `dTComponents` (`ChartSystemAuxNat2.lean`: `dζ`, `d(DΘ_ω ζ)`,
`𝔤*_ω(𝖳_ω ζ)`) of the rescaled reading at the FIXED centre `y` of the `n`-th model, for the background
`ω = s⁻³Ψ^*φ`. `flat_limit_equation'` (same statement as `flat_limit_equation`) is derived from:
* `flat_dT_tendsto_limit` — `flatDT → dTComponents (φ₀, u)` (continuity, from `FlatReadConv` and (B1'));
* `flat_dT_tendsto_zero` — `flatDT → 0` (naturality `dT_natural_map` and the smallness of `𝒟_𝖳η`);
* `dTComponents_const_eq_zero` — for the constant `φ₀`, `dTComponents = 0` is the three equations.
Sub-lemmas of `flat_dT_tendsto_zero`: `dT_natural_map`, `flatChart_invertible`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- The `𝒟_𝖳`-components of the rescaled reading at the fixed centre `y` of the model `φs n`, with
background the rescaled reading of `φ`. -/
noncomputable def flatDT {H : L2Hyps D α δ} {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) (F : ContraForms H i x) (φs : ℕ → ℕ) (y : E7) (n : ℕ) :
    Alt 4 × Alt 5 × Alt 1 :=
  dTComponents (M := E7)
    (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ q)
    (rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) y) (F.η (φs n))) y

/-- **Lemma (naturality of `𝒟_𝖳` in an arbitrary local diffeomorphism).** Same statement as
`csn_dT_natural` (`ChartSystemAuxNat2.lean`) for an arbitrary smooth map `Φ : ℝ⁷ → M`, a constant
`s > 0` in place of `ρ(x)`, on an open set `V` where `mfderiv Φ` is invertible.
Proof: copy the proof of `csn_dT_natural`, replacing `A.chart x`, `ball 0 c₀`, `A.isInvertible`,
`ρ(x)` by `Φ`, `V`, `hinv`, `s`. -/
theorem dT_natural_map (M : G2Datum) {Φ : E7 → M.M} (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {V : Set E7}
    (hV : IsOpen V) (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {s : ℝ} (hs : 0 < s)
    (ζ : TauCeti.RoughForm 𝓘₇ M.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) :
    ∀ p ∈ V,
      (s⁻¹ ^ 3 • chartReading Φ (M.P ζ) p, s⁻¹ ^ 4 • chartReading Φ (M.dThetaPrime ζ) p,
        chartReading Φ (M.gaugeT ζ) p) =
      dTComponents (M := E7) (fun q => s⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => s⁻¹ ^ 3 • chartReading Φ ζ q) p -
        ((M.τ₀ * s) • (fderiv ℝ Theta (s⁻¹ ^ 3 • chartReading Φ M.φ p)
          (s⁻¹ ^ 3 • chartReading Φ ζ p) : Alt 4), 0, 0) :=
  be_dT_natural_map M hΦ hV hinv hs ζ hζ

/-- **Lemma (model charts are local diffeomorphisms).** Eventually, for every admissible centre `v`,
`mfderiv (Ψ_n v)` is invertible on `B(v, rad v)`. Proof: (B1') gives
`‖s⁻³(Ψ v)^*φ − φ₀‖ ≤ e_n → 0` pointwise on the ball; positive forms form an open set containing `φ₀`
(`IsPositive`, openness from `G2Frame.lean`/`frame` continuity), so the reading is positive for
`e_n` small; a pull-back `pullAlt B φ` of a positive form by a non-invertible `B` is not positive
(it is degenerate: `ι_v` of it vanishes for `v ∈ ker B`), hence `B = mfderiv (Ψ v) p` is invertible
(finite dimension). -/
theorem flatChart_invertible (H : L2Hyps D α δ) {i : ℕ → ℕ} {x : ∀ n, (D (i n)).M}
    (S : FlatSeq H i x) :
    ∀ᶠ n in atTop, ∀ v ∈ (S.m n).Adm (S.R n), ∀ p ∈ ball v ((S.m n).rad v),
      (mfderiv 𝓘₇ 𝓘₇ (S.Ψ n v) p).IsInvertible := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_setOf_isPositive stdPhi
    ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  filter_upwards [S.he.eventually (Iio_mem_nhds hε)] with n hn
  intro v hv p hp
  obtain ⟨-, h2, -⟩ := S.charts n
  have hb := (h2 v hv).1
  have h1 := be_norm_le_holderENormOn_one (α := α) (fun p => ((D (i n)).ρ (x n))⁻¹ ^ 3 •
    chartReading (S.Ψ n v) (D (i n)).φ p - stdPhi) hp
  have h3 : ENNReal.ofReal ‖((D (i n)).ρ (x n))⁻¹ ^ 3 • chartReading (S.Ψ n v) (D (i n)).φ p - stdPhi‖
      < ENNReal.ofReal ε := lt_of_le_of_lt (h1.trans hb) ((ENNReal.ofReal_lt_ofReal_iff hε).2 hn)
  rw [ENNReal.ofReal_lt_ofReal_iff hε] at h3
  have hpos : IsPositive (((D (i n)).ρ (x n))⁻¹ ^ 3 • chartReading (S.Ψ n v) (D (i n)).φ p) := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact h3
  exact be_inv_of_pos (s := (D (i n)).ρ (x n)) _ hpos

set_option maxHeartbeats 800000 in
/-- **Lemma (the readings of `𝒟_𝖳 η` vanish in the limit).** For `y ∉ L`, `flatDT … y n → 0`.
Proof plan. Eventually `y` is admissible (`flat_centres_adm` of `BlowupReadings.lean` with `{y}`) and
`Ψ_n y` is a local diffeomorphism on `B(y, rad y)` (`flatChart_invertible`). `dTComponents` is linear in
the form (`mextDeriv` linear; `fderiv Θ` linear; `gaugeFun` linear: `csn_gaugeFun_add` and smul
lemmas), so with `W = w(x)⁻¹`, `s = ρ(x)`: `flatDT = W · dTComponents (s⁻³Ψ^*φ, s⁻³Ψ^*η)` at `y`, and by
`dT_natural_map` this is `W·(s⁻³Ψ^*Pη, s⁻⁴Ψ^*dΘ'η, Ψ^*𝔤*(𝖳η))(y) + W·(sτ₀ Θ'(…), 0, 0)`. The last term:
`|sτ₀| ≤ |τ₀| L_b → 0` (`H.scales.τ₀_Lb`, `hi`) times a bounded factor (readings bounded:
`flat_readings_bounded`; `fderiv Θ` continuous near `φ₀`). The first: by (A8) (`S.atlas`) at `p = y`,
`Ψ_y = Φ_z ∘ τ` near `y` with `τ y = 0`, `‖Dτ‖ ≤ CA r`, so each component is a pull-back by `Dτ(y)` of the
atlas reading at `0`, which is bounded by `w(z) ρ(z)^{-1}` × (the three `C^{0,α}_{δ;1}` norms) times
powers of `ρ(z)/s` (`ρ(z)/s → dInf(y) ∈ (0,∞)`); `W w(z) → dInf(y)^δ`; the norms tend to `0` (`F.hD`).
The factor `ρ(z)^{-1}` against `s⁻⁴·s³`: track the powers (`k = 4, 5, 1`; weight `m = 1`).
-/
theorem flat_dT_tendsto_zero (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, Tendsto (flatDT S F φs y) atTop (𝓝 0) := by
  intro y hy
  obtain ⟨d, hd, hdL, hev⟩ := be_adm_point H S hφs hL hdist hy
  have hHe := S.he.comp hφs.tendsto_atTop
  obtain ⟨Λ, hΛ, η, hη, hframe⟩ := be_frame_bound
  have hc₀ := H.G.c₀_pos
  have hd1 : 0 < min d 1 := lt_min hd one_pos
  set dm : ℝ := min d 1 / 2 with hdm
  have hdmpos : 0 < dm := half_pos hd1
  have hδ0 : δ ≤ 0 := H.hδ0.le
  -- eventual facts
  have hinvE := hφs.tendsto_atTop.eventually (flatChart_invertible H S)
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
  have hmax : Tendsto (fun n => max (S.e (φs n)) 0) atTop (𝓝 0) := by
    simpa using hHe.max (tendsto_const_nhds (x := (0 : ℝ)))
  have hrad : ∀ n, d ≤ infDist y (S.m (φs n)).L → 0 < (S.m (φs n)).rad y := fun n hdn => by
    unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hbb : ∀ᶠ n in atTop, ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ y - stdPhi‖ ≤ max (S.e (φs n)) 0 := by
    filter_upwards [hev] with n hn
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hrad n hdn
    obtain ⟨-, h2, -⟩ := S.charts (φs n)
    exact be_ofReal_le_max ((be_norm_le_holderENormOn_one (α := α) (fun p =>
      ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ p - stdPhi)
      (mem_ball_self hr)).trans (h2 y hadm).1)
  have hbb2 : ∀ᶠ n in atTop, ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
      chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ y - stdPhi‖ ≤ η / 2 := by
    filter_upwards [hbb, hmax.eventually (Iio_mem_nhds (half_pos hη))] with n h1 h2
    exact h1.trans h2.le
  have hdE : ∀ᶠ n in atTop, dm ≤ (D (i (φs n))).ρ (S.Ψ (φs n) y y) / (D (i (φs n))).ρ (x (φs n)) := by
    filter_upwards [hev, hHe.eventually (Iio_mem_nhds hdmpos)] with n hn he
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hrad n hdn
    obtain ⟨-, h2, -⟩ := S.charts (φs n)
    have hb := (h2 y hadm).2 y (mem_ball_self hr)
    have hdinf : min d 1 ≤ (S.m (φs n)).dInf y := by
      unfold FlatModel.dInf
      cases hc : (S.m (φs n)).cap with
      | none =>
        show min d 1 ≤ infDist y (S.m (φs n)).L
        exact (min_le_left _ _).trans hdn
      | some c =>
        show min d 1 ≤ min (infDist y (S.m (φs n)).L) c
        exact le_min ((min_le_left _ _).trans hdn) ((min_le_right _ _).trans ((S.m (φs n)).cap_ge c hc))
    have he' : S.e (φs n) < dm := he
    have := (abs_le.1 hb).1
    linarith
  -- bound of the `τ₀`-term
  obtain ⟨CG, hCG0, hCG⟩ : ∃ CG : ℝ, 0 ≤ CG ∧ ∀ a b : Alt 3, ‖a - stdPhi‖ ≤ η / 2 →
      ‖b‖ ≤ Λ ^ 3 * H.G.C₀ ^ ((3 : ℝ) / 2) * dm ^ δ → ‖(fderiv ℝ Theta a b : Alt 4)‖ ≤ CG := by
    set Kc : Set (Alt 3 × Alt 3) := closedBall stdPhi (η / 2) ×ˢ
      closedBall (0 : Alt 3) (Λ ^ 3 * H.G.C₀ ^ ((3 : ℝ) / 2) * dm ^ δ) with hKc
    have hKcomp : IsCompact Kc := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    have hsub : Kc ⊆ {p : Alt 3 × Alt 3 | IsPositive p.1} := by
      intro p hp
      have : ‖p.1 - stdPhi‖ < η := by
        have := (mem_closedBall_iff_norm.1 (mem_prod.1 hp).1)
        linarith
      exact (hframe p.1 this).1
    obtain ⟨C, hC⟩ := hKcomp.exists_bound_of_continuousOn
      (csn_contDiffOn_fderivTheta.continuousOn.mono hsub)
    refine ⟨max C 0, le_max_right _ _, fun a b ha hb => (hC (a, b) ⟨?_, ?_⟩).trans (le_max_left _ _)⟩
    · exact mem_closedBall_iff_norm.2 ha
    · exact mem_closedBall_zero_iff.2 hb
  obtain ⟨εn, hεn⟩ : ∃ εn : ℕ → ℝ≥0∞, εn = fun n =>
      ((H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).P (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).dThetaPrime (F.η (φs n))) +
      (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).gaugeT (F.η (φs n)))) := ⟨_, rfl⟩
  have hfin' : ∀ᶠ n in atTop, εn n < ⊤ := by rw [hεn]; exact hfin
  have hEt' : Tendsto (fun n => (εn n).toReal) atTop (𝓝 0) := by rw [hεn]; exact hEt
  have hn : ∀ᶠ n in atTop,
      ‖(flatDT S F φs y n).1‖ ≤ Λ ^ (3 + 1) * H.G.C₀ ^ (((3 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) + |(D (i (φs n))).τ₀| * (D (i (φs n))).ρ (x (φs n)) * CG ∧
      ‖(flatDT S F φs y n).2.1‖ ≤ Λ ^ (4 + 1) * H.G.C₀ ^ (((4 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) ∧
      ‖(flatDT S F φs y n).2.2‖ ≤ Λ ^ (0 + 1) * H.G.C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) := by
    filter_upwards [hev, hinvE, hfin', hbb2, hdE] with n hn hinv hf hb2 hdn'
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hrad n hdn
    have hs := (D (i (φs n))).ρ_pos (x (φs n))
    have hinvy := hinv y hadm y (mem_ball_self hr)
    have hup : ∀ v, ‖frame (((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
        chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ y) v‖ ≤ Λ * ‖v‖ := fun v =>
      (hframe _ (lt_of_le_of_lt hb2 (half_lt_self hη))).2 v
    have hnat := dT_natural_map (D (i (φs n))) ((S.charts (φs n)).1 y) isOpen_ball
      (fun p hp => hinv y hadm p hp) hs (F.η (φs n)) (F.smooth (φs n)) y (mem_ball_self hr)
    have hflat : flatDT S F φs y n = ((D (i (φs n))).w δ (x (φs n)))⁻¹ •
        dTComponents (M := E7) (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
          chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ q)
          (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
          chartReading (S.Ψ (φs n) y) (F.η (φs n)) q) y := by
      unfold flatDT
      have : rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) y) (F.η (φs n)) =
          fun q => ((D (i (φs n))).w δ (x (φs n)))⁻¹ • (((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
            chartReading (S.Ψ (φs n) y) (F.η (φs n)) q) := by
        funext q; simp only [rescRead, smul_smul]
      rw [this]
      exact be_dT_smul _ _ _ _
    rw [hflat]
    have hP : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).P (F.η (φs n))) ≤ εn n := by
      rw [hεn]; exact le_self_add.trans le_self_add
    have hdT : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).dThetaPrime (F.η (φs n))) ≤ εn n := by
      rw [hεn]; exact le_add_self.trans le_self_add
    have hg : (H.G.atlas (i (φs n))).weightedNorm 0 δ 1 ((D (i (φs n))).gaugeT (F.η (φs n))) ≤ εn n := by
      rw [hεn]; exact le_add_self
    exact be_zero_step (D (i (φs n))) (H.G.atlas (i (φs n))) hc₀ hδ0 (x (φs n))
      ((S.charts (φs n)).1 y) isOpen_ball (mem_ball_self hr) (fun p hp => hinv y hadm p hp) hΛ hup
      (F.η (φs n)) (F.smooth (φs n)) hf.ne hP hdT hg (F.bound (φs n)) hdmpos hdn' hCG0 hCG hb2
  have hlim : ∀ K : ℝ, Tendsto (fun n => K * (dm ^ δ * dm⁻¹ * (εn n).toReal)) atTop (𝓝 0) := fun K => by
    simpa using (hEt'.const_mul (dm ^ δ * dm⁻¹)).const_mul K
  have hτ' : Tendsto (fun n => |(D (i (φs n))).τ₀| * (D (i (φs n))).Lb * CG) atTop (𝓝 0) := by
    simpa using hτ.mul_const CG
  have z1 : Tendsto (fun n => (flatDT S F φs y n).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n => Λ ^ (3 + 1) * H.G.C₀ ^ (((3 + 1 : ℕ) : ℝ) / 2) *
        (dm ^ δ * dm⁻¹ * (εn n).toReal) + |(D (i (φs n))).τ₀| * (D (i (φs n))).Lb * CG) ?_ ?_
    · filter_upwards [hn] with n h
      refine h.1.trans (add_le_add le_rfl ?_)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((D (i (φs n))).ρ_le_Lb _) (abs_nonneg _)) hCG0
    · simpa using (hlim _).add hτ'
  have z2 : Tendsto (fun n => (flatDT S F φs y n).2.1) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.2.1) (hlim _)
  have z3 : Tendsto (fun n => (flatDT S F φs y n).2.2) atTop (𝓝 0) :=
    squeeze_zero_norm' (hn.mono fun n h => h.2.2) (hlim _)
  exact z1.prodMk_nhds (z2.prodMk_nhds z3)

set_option maxHeartbeats 800000 in
/-- **Lemma (continuity of `𝒟_𝖳` in `C¹`).** For `y ∉ L`, `flatDT … y n → dTComponents (φ₀, u)(y)`.
Proof plan. On a ball `B = B(y, r)` with `closedBall y r ⊆ Lᶜ`: `FlatReadConv` (centre `y`, compact
`closedBall y (r/2)`) gives `rescRead … → u` and `D rescRead → Du` uniformly on `B(y, r/2)`;
(B1') gives `s⁻³Ψ^*φ → φ₀` with first derivatives (`holderENormOn 1 α ≤ e_n`). On `E7` (model space)
`mextDeriv` at `y` of a form `C¹` near `y` is the alternation of `fderiv` at `y`
(`TauCeti` model-space lemma, as used in `chartReading_mextDeriv`); `fderiv Θ ω ζ`, `opTφ ω ζ`,
`inner2φ`, `inner3φ`, `starφ` are `C¹` jointly in `(ω, ζ)` near positive `ω` (`csn_contDiffOn_fderivTheta`,
`csn_contDiffOn_opTφ`, `csn_contDiffOn_starφ`), so each component at `y` is a continuous function of
`(ω(y), Dω(y), ζ(y), Dζ(y))`; the arguments converge. `u` is `C¹` near `y` (`hu`). -/
theorem flat_dT_tendsto_limit (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (hu : ContDiffOn ℝ 1 (fun p => atPoint u p) Lᶜ) (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, Tendsto (flatDT S F φs y) atTop
      (𝓝 (dTComponents (M := E7) (fun _ => stdPhi) u y)) := by
  intro y hy
  obtain ⟨d, hd, hdL, hev⟩ := be_adm_point H S hφs hL hdist hy
  have hHe := S.he.comp hφs.tendsto_atTop
  have hradpos : ∀ n, d ≤ infDist y (S.m (φs n)).L → 0 < (S.m (φs n)).rad y := by
    intro n hdn; unfold FlatModel.rad; exact lt_min one_pos (by linarith)
  have hw : ∀ n, 0 < (D (i (φs n))).w δ (x (φs n)) := fun n => by
    unfold G2Datum.w
    exact Real.rpow_pos_of_pos (div_pos ((D (i (φs n))).ρ_pos _)
      ((D (i (φs n))).gs_pos.trans (((D (i (φs n))).gs_lt).trans (D (i (φs n))).LT_lt))) _
  obtain ⟨bg, hbg⟩ : ∃ bg : ℕ → E7 → Alt 3, bg = fun n q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
    chartReading (S.Ψ (φs n) y) (D (i (φs n))).φ q := ⟨_, rfl⟩
  obtain ⟨zt, hzt⟩ : ∃ zt : ℕ → E7 → Alt 3, zt = fun n => rescRead (D (i (φs n))) δ (x (φs n))
    (S.Ψ (φs n) y) (F.η (φs n)) := ⟨_, rfl⟩
  have hdz : ∀ n, DifferentiableAt ℝ (zt n) y := fun n => by
    rw [hzt]
    exact
    ((rescRead_contDiff _ δ _ ((S.charts (φs n)).1 y) (F.smooth (φs n))).contDiffAt).differentiableAt
      (by simp)
  have hdb : ∀ n, DifferentiableAt ℝ (bg n) y := fun n => by
    have h1 := rescRead_contDiff (D (i (φs n))) δ (x (φs n)) ((S.charts (φs n)).1 y)
      ((D (i (φs n))).smooth.of_le (by simp))
    have h2 : bg n = fun q => ((D (i (φs n))).w δ (x (φs n))) •
        rescRead (D (i (φs n))) δ (x (φs n)) (S.Ψ (φs n) y) (D (i (φs n))).φ q := by
      rw [hbg]
      funext q
      simp only [rescRead, smul_smul]
      rw [mul_inv_cancel_left₀ (hw n).ne']
    rw [h2]
    exact ((h1.const_smul _).contDiffAt).differentiableAt (by simp)
  have hb : ∀ᶠ n in atTop, ‖bg n y - stdPhi‖ ≤ max (S.e (φs n)) 0 ∧
      ‖fderiv ℝ (bg n) y‖ ≤ max (S.e (φs n)) 0 := by
    filter_upwards [hev] with n hn
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hradpos n hdn
    obtain ⟨-, h2, -⟩ := S.charts (φs n)
    have hB : holderENormOn 1 α (ball y ((S.m (φs n)).rad y)) (fun p => bg n p - stdPhi) ≤
        ENNReal.ofReal (S.e (φs n)) := by rw [hbg]; exact (h2 y hadm).1
    have hyb : y ∈ ball y ((S.m (φs n)).rad y) := mem_ball_self hr
    have e1 : fderiv ℝ (fun p => bg n p - stdPhi) y = fderiv ℝ (bg n) y := fderiv_sub_const _
    refine ⟨be_ofReal_le_max ((be_norm_le_holderENormOn_one (α := α)
      (fun p => bg n p - stdPhi) hyb).trans hB), ?_⟩
    have := be_ofReal_le_max ((be_norm_fderiv_le_holderENormOn_one (α := α)
      (fun p => bg n p - stdPhi) hyb).trans hB)
    rwa [e1] at this
  have hmax : Tendsto (fun n => max (S.e (φs n)) 0) atTop (𝓝 0) := by
    simpa using hHe.max (tendsto_const_nhds (x := (0 : ℝ)))
  have h1 : Tendsto (fun n => bg n y) atTop (𝓝 stdPhi) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (hb.mono fun n h => h.1) hmax)
  have e0 : fderiv ℝ (fun _ : E7 => (stdPhi : Alt 3)) y = 0 := by simp
  have h3 : Tendsto (fun n => fderiv ℝ (bg n) y) atTop (𝓝 (fderiv ℝ (fun _ : E7 => (stdPhi : Alt 3)) y)) := by
    rw [e0]
    refine be_tendsto_clm fun e he => ?_
    filter_upwards [hb, hmax.eventually (Iio_mem_nhds he)] with n h1 h2
    have e1 : fderiv ℝ (bg n) y - 0 = fderiv ℝ (bg n) y := by ext v; simp
    rw [e1]
    exact h1.2.trans h2.le
  obtain ⟨u', hu'⟩ : ∃ u' : E7 → Alt 3, u' = fun p => atPoint u p := ⟨_, rfl⟩
  have hz : ∀ e > 0, ∀ᶠ n in atTop, ‖zt n y - u' y‖ ≤ e ∧
      ‖fderiv ℝ (zt n) y - fderiv ℝ u' y‖ ≤ e := by
    intro e he
    filter_upwards [hconv {y} isCompact_singleton (singleton_subset_iff.2 hy) e he, hev] with n hc hn
    obtain ⟨hadm, hdn, -⟩ := hn
    have hr := hradpos n hdn
    rw [hzt, hu']
    exact hc y hadm y ⟨mem_ball_self (half_pos hr), rfl⟩
  have h2 : Tendsto (fun n => zt n y) atTop (𝓝 (u' y)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
    · exact Eventually.of_forall fun n => lt_of_lt_of_le ha (norm_nonneg _)
    · exact (hz (a / 2) (half_pos ha)).mono fun n h => by linarith [h.1]
  have h4 : Tendsto (fun n => fderiv ℝ (zt n) y) atTop (𝓝 (fderiv ℝ u' y)) :=
    be_tendsto_clm fun e he => (hz e he).mono fun n h => h.2
  have hg0 : DifferentiableAt ℝ u' y := by
    rw [hu']
    exact (hu.contDiffAt (hL.isOpen_compl.mem_nhds hy)).differentiableAt (by simp)
  have hpos : IsPositive ((fun _ : E7 => (stdPhi : Alt 3)) y) :=
    ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have hflat : flatDT S F φs y = fun n => dTComponents (M := E7) (bg n) (zt n) y := by
    rw [hbg, hzt]; rfl
  rw [hflat]
  have hfin := be_dT_tendsto (f0 := fun _ => stdPhi) (g0 := u') hpos (differentiableAt_const _) hg0
    (Eventually.of_forall hdb) (Eventually.of_forall hdz) h1 h2 h3 h4
  rw [hu'] at hfin
  exact hfin

/-- **Lemma (the three equations for the constant background).** If `dTComponents (φ₀, u)(y) = 0`
then `du = 0`, `d(∗₀𝖲₀u) = 0` and `gaugeFun (φ₀, 𝖳₀u)(y, Z) = 0` for all `Z` at `y`.
Proof: first component directly; second: `fderiv Θ stdPhi = starφ stdPhi ∘ opSφ stdPhi`
(`fderiv_Theta_eq_star_opS` with `IsPositive stdPhi`), `funext` inside `mextDeriv`; third:
`gaugeForm φ ζ y = ∑ᵢ gaugeFun φ ζ y eᵢ • dxⁱ` (`LocalScaledDefs.lean`) vanishes iff all
`gaugeFun … eᵢ = 0` (evaluate on `eⱼ`), and `gaugeFun` is linear in `Z` (`csn_gaugeFun_add`, smul).
-/
theorem dTComponents_const_eq_zero (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (y : E7)
    (h : dTComponents (M := E7) (fun _ => stdPhi) u y = 0) :
    atPoint (k := 4) (TauCeti.mextDeriv u) y = 0 ∧
      atPoint (k := 5) (TauCeti.mextDeriv
        (fun z => starφ stdPhi three_add_four (opSφ stdPhi (u z)))) y = 0 ∧
      ∀ Z, gaugeFun (fun _ => stdPhi) (fun z => opTφ stdPhi (u z)) y Z = 0 := by
  have hpos : IsPositive stdPhi := ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun t => t.2.1) h
  have h3 := congrArg (fun t => t.2.2) h
  simp only [dTComponents, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  refine ⟨h1, ?_, fun Z => ?_⟩
  · rw [← h2]
    congr 2
    funext z
    exact (fderiv_Theta_eq_star_opS hpos (u z)).symm
  · have h4 : (atPoint (k := 1) (gaugeForm (fun _ => stdPhi) (fun z => opTφ stdPhi (u z))) y : Alt 1) ![Z] = 0 := by
      rw [h3]; rfl
    have h5 := csn_gaugeForm_apply (fun _ => stdPhi) (fun z => opTφ stdPhi (u z)) y ![Z]
    simp only [Matrix.cons_val_zero] at h5
    rw [← h5]; exact h4

/-- **`flat_limit_equation`, proved from the lemmas of this file.** -/
theorem flat_limit_equation' (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : FlatSeq H i x) (F : ContraForms H i x) {φs : ℕ → ℕ}
    (hφs : StrictMono φs) {L : Set E7} (hL : IsClosed L) {u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (hu : ContDiffOn ℝ 1 (fun p => atPoint u p) Lᶜ) (hconv : FlatReadConv S F φs L u)
    (hdist : TendstoLocallyUniformly (fun n (p : E7) => infDist p (S.m (φs n)).L)
      (fun p => infDist p L) atTop) :
    ∀ y ∈ Lᶜ, atPoint (k := 4) (TauCeti.mextDeriv u) y = 0 ∧
      atPoint (k := 5) (TauCeti.mextDeriv
        (fun z => starφ stdPhi three_add_four (opSφ stdPhi (u z)))) y = 0 ∧
      ∀ Z, gaugeFun (fun _ => stdPhi) (fun z => opTφ stdPhi (u z)) y Z = 0 := by
  intro y hy
  exact dTComponents_const_eq_zero u y (tendsto_nhds_unique
    (flat_dT_tendsto_limit H hi S F hφs hL hu hconv hdist y hy)
    (flat_dT_tendsto_zero H hi S F hφs hL hdist y hy))

end Existence
end EinsteinSmallDiameter
