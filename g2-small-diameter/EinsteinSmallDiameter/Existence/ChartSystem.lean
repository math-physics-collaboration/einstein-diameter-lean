import EinsteinSmallDiameter.Existence.LocalScaledDefs
import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.ChartSystemAuxSym
import EinsteinSmallDiameter.Existence.ChartSystemAuxAdm
import EinsteinSmallDiameter.Existence.ChartSystemAuxNL
import EinsteinSmallDiameter.Existence.ChartSystemAuxLin2
import EinsteinSmallDiameter.Existence.ThetaSmooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity

/-!
# Shared chart-expression layer for `𝒟_𝖳` (linear) and the nearly parallel system (quasilinear)

Consumers:
`dt_chart_system'` (`LocalScaledParts.lean`, linear, uniform `C^{1,α}` bounds) and
`quasilinear_chart_system` (`Regularity.lean`). Both are derived from the two lemmas below plus the
naturality of chart readings:

* `chart_symbol_system` (MODEL SPACE, no manifold): fixed coordinates `cf : Λ³ ≃ ℝ³⁵`,
  `cg : Λ⁴ × Λ⁵ × Λ¹ ≃ ℝ⁶³` and POINTWISE symbol maps `symA ω j`, `symK ω j`, `symG ω` of the
  positive 3-form `ω`, smooth on the open set of positive forms, with the exact Dirac factor, uniform
  bounds and ellipticity on the compact admissible sets (`isCompact_admissible`), and the identity
  expressing the three components `(dζ, d(DΘ_ω ζ), 𝔤*_ω(𝖳_ω ζ))` of `𝒟_{𝖳,ω}` on the model space as
  `∑ⱼ symA(ω(p)) j ∂ⱼ(cf ζ) + symB(ω(p), Dω(p)) (cf ζ)` with `symB` smooth.
* `chartReading_dT_natural` (naturality): the chart readings by a local diffeomorphism `Φ` of the
  three components on `M` are the model-space components of the readings, and the ρ-scaling
  `ω ↦ λ³ω, ζ ↦ λ³ζ` multiplies them by `λ³, λ⁴, 1` (homogeneity).
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "V35" => EuclideanSpace ℝ (Fin 35)
local notation "W63" => EuclideanSpace ℝ (Fin 63)
local notation "R7" => EuclideanSpace ℝ (Fin 7)

/-- On the model space the chart reading of a form in the chart at any point is the form. -/
theorem chartSystem_model_inChartAt (k : ℕ) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ k) (x z : E7) :
    TauCeti.RoughForm.inChartAt v x z = v z := by
  ext w
  rw [TauCeti.RoughForm.inChartAt_apply]
  simp
  rfl

/-- The chart reading of a `C¹` form by a scale chart is `C¹` on `E7`. -/
theorem chartReading_contDiff (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (x : D.M) :
    ContDiff ℝ 1 (chartReading (A.chart x) η) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η) :=
    hη.mpullback ((A.smooth x).of_le (by simp))
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading (A.chart x) η) z = chartReading (A.chart x) η := by
    funext w; exact chartSystem_model_inChartAt k (chartReading (A.chart x) η) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

/-- **Lemma (pointwise symbol of `𝒟_𝖳` and its Dirac factor, on the model space).**
There are coordinates `cf, cg` and maps `symA, symK, symG` of `ω ∈ Λ³` such that:
smooth on positive forms; exact factor `KᵢAⱼ + KⱼAᵢ = 2Gᵢⱼ Id`, `G` symmetric, at every positive `ω`;
on every admissible set `{C⁻¹ ≤ g_ω ≤ C}` (compact, `isCompact_admissible`) uniform bounds
`‖A‖, ‖K‖ ≤ Λ` and `Λ⁻¹ ≤ G ≤ Λ`; and a smooth zero-order part `symB(ω, Dω)` such that for every
`C²` background `ω` positive on an open `U ⊆ E7` and every `C¹` form `ζ` on `U`:
`cg(dTComponents ω ζ p) = ∑ⱼ symA(ω p) j (∂ⱼ(cf ∘ ζ)(p)) + symB(ω p, Dω p)(cf (ζ p))`.
Proof plan: `symA ω j := cg ∘ σ_ω(eⱼ) ∘ cf⁻¹` where `σ_ω(ξ)ζ = (ξ∧ζ, ξ∧DΘ_ω ζ, −ι_{ξ♯}`-type gauge
symbol (from `gaugeFun`: `Z ↦ ⟨ι_Zω, −∗_ω(ξ ∧ ∗_ω 𝖳_ω ζ)⟩_ω`)), `symK` := transport of `dTFactor`
by `frame ω` (frame independent by `G2Frame.lean`, hence smooth via `exists_local_frame`),
`symG ω := (gᵢⱼ)⁻¹` of `ω`; the factor identity is the transport of `dT_dirac_factor` (G₂-equivariance
of the tables, `Theta_pullAlt`, `pullAlt` equivariance of `opTφ`, `starφ`, `inner2φ`); the identity
for `dTComponents` is the Leibniz/chain rule for `mextDeriv` on the model space (`TauCeti` coordinate
formula, `fderiv_Theta_eq_star_opS`), `symB` collecting the terms with `Dω`. -/
theorem chart_symbol_system :
    ∃ (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
      (symA : Alt 3 → Fin 7 → (V35 →L[ℝ] W63)) (symK : Alt 3 → Fin 7 → (W63 →L[ℝ] V35))
      (symG : Alt 3 → Matrix (Fin 7) (Fin 7) ℝ)
      (symB : Alt 3 → (E7 →L[ℝ] Alt 3) → (V35 →L[ℝ] W63)),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w}) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun w => symK w j) {w | IsPositive w}) ∧
      (∀ i j, ContDiffOn ℝ ∞ (fun w => symG w i j) {w | IsPositive w}) ∧
      ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => symB q.1 q.2)
        ({w | IsPositive w} ×ˢ univ) ∧
      (∀ w, IsPositive w → ∀ i j, (symK w i).comp (symA w j) + (symK w j).comp (symA w i) =
        (2 * symG w i j) • ContinuousLinearMap.id ℝ V35) ∧
      (∀ w, IsPositive w → ∀ i j, symG w i j = symG w j i) ∧
      (∀ C : ℝ, ∃ Λ : ℝ, 0 < Λ ∧ ∀ w : Alt 3, IsPositive w →
        (∀ v : E7, C⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C * ‖v‖ ^ 2) →
        (∀ j, ‖symA w j‖ ≤ Λ ∧ ‖symK w j‖ ≤ Λ) ∧
        ∀ ξ : Fin 7 → ℝ, Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, symG w i j * ξ i * ξ j ∧
          ∑ i, ∑ j, symG w i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
      ∀ (U : Set E7) (bg ζ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3), IsOpen U →
        ContDiffOn ℝ 2 (fun p : E7 => atPoint (k := 3) bg p) U → (∀ p ∈ U, IsPositive (atPoint (k := 3) bg p)) →
        ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) U → ∀ p ∈ U,
        cg (dTComponents bg ζ p) =
          ∑ j, symA (atPoint (k := 3) bg p) j (pd (fun q : EuclideanSpace ℝ (Fin 7) => cf (atPoint (k := 3) ζ (show E7 from q))) j p) +
            symB (atPoint (k := 3) bg p) (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) (cf (atPoint (k := 3) ζ p)) := by
  exact csas_chart_symbol_system

/-- **Lemma (naturality and scaling of the three components under chart readings).** For a datum,
a scale atlas, a `C¹` form `ζ` on `M` and `x`, on `B_{c₀}` the readings of the three components are
the model-space components of the readings, and with `φ̃ = ρ(x)⁻³Φ_x^*φ`, `ζ̃ = ρ(x)⁻³Φ_x^*ζ`:
`ρ(x)⁻³ Φ_x^*(Pζ) = (dTComponents φ̃ ζ̃).1 - τ₀ρ(x) DΘ_φ̃ ζ̃` (`Pζ = dζ - τ₀DΘ_φζ`;
`Φ^*(DΘ_φ ζ) = ρ⁴ DΘ_φ̃ ζ̃` by naturality and homogeneity of `Θ`), `ρ(x)⁻⁴ Φ_x^*(d(DΘ_φ ζ)) = (…).2.1`,
`Φ_x^*(𝔤*_φ(𝖳_φζ)) = (…).2.2` (i.e. the factors `ρ^{-k}·ρ^{1}` of the weighted norm
`C^{0,α}_{δ;1}` of a `k`-form, `k = 4, 5, 1`; scaling check: under `ω ↦ λ³ω`, `ζ ↦ λ³ζ`, `dζ` scales by
`λ³`, `d(DΘ_ω ζ)` by `λ⁴`, `𝔤*_ω(𝖳_ωζ)` by `λ⁰`).
Proof plan: `chartReading_mextDeriv` (exterior derivative commutes with pullback by the smooth
chart), `Theta_pullAlt` and its derivative (naturality of `DΘ`), `pullAlt`-equivariance of `opTφ`,
`starφ`, `inner2φ`, `inner3φ` (GaugeOperators: `altInner3_pullAlt_of_isometry`, `pullAlt_iotaPsi`) for
`gaugeForm`, using that `DΦ_x(p)` is invertible on the ball (`A.isInvertible`); scaling: `Θ(λ³ω) = λ⁴Θ(ω)`,
`DΘ_{λ³ω} = λ DΘ_ω`, `𝖳_{λ³ω} = 𝖳_ω`, the metric of `λ³ω` is `λ²g_ω`. -/
theorem chartReading_dT_natural (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (ζ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ) (x : D.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) (D.P ζ) p,
        (D.ρ x)⁻¹ ^ 4 • chartReading (A.chart x) (D.dThetaPrime ζ) p,
        chartReading (A.chart x) (D.gaugeT ζ) p) =
      dTComponents (M := E7) (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ q) p -
        ((D.τ₀ * D.ρ x) • (fderiv ℝ Theta ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ p)
          ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) ζ p) : Alt 4), 0, 0) := by
  exact csn_dT_natural D A ζ hζ x


/- `AdmissibleBg` (admissible background on the chart ball) is defined in `ChartSystemAuxAdm.lean`. -/

/-- Chart reading of a `C^∞` form by a scale chart is `C^∞` on `E7`. -/
theorem csAux_chartReading_contDiff_top (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    {k : ℕ} (η : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (x : D.M) :
    ContDiff ℝ ∞ (chartReading (A.chart x) η) := by
  have hpull : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η) :=
    hη.mpullback (A.smooth x)
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  have h := hpull.contDiffWithinAt_inChartAt_self z
  rw [hmp] at h
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading (A.chart x) η) z = chartReading (A.chart x) η := by
    funext w; exact chartSystem_model_inChartAt k (chartReading (A.chart x) η) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

theorem csAux_pullAlt_smul {k : ℕ} (c : ℝ) (B : E7 →L[ℝ] E7) (w : Alt k) :
    pullAlt (c • B) w = c ^ k • pullAlt B w := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply]
  have := w.toMultilinearMap.map_smul_univ (fun _ => c) (fun i => B (v i))
  simpa [smul_eq_mul, Finset.prod_const] using this

theorem csAux_rho_pos (D : G2Datum) (x : D.M) : 0 < D.ρ x := by
  unfold G2Datum.ρ
  refine lt_min (lt_max_of_lt_right D.gs_pos) (by linarith [D.gs_pos, D.gs_lt, D.LT_lt])

theorem csAux_isPositive_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) :
    IsPositive (pullAlt (B : E7 →L[ℝ] E7) w) := by
  obtain ⟨A, hA⟩ := hw
  subst hA
  exact ⟨B.trans A, by rw [← pullAlt_comp]; rfl⟩

theorem csAux_isPositive_smul {w : Alt 3} (hw : IsPositive w) {c : ℝ} (hc : c ≠ 0) :
    IsPositive (c ^ 3 • w) := by
  obtain ⟨A, hA⟩ := hw
  subst hA
  refine ⟨(ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)).trans A, ?_⟩
  have h1 : (((ContinuousLinearEquiv.smulLeft (Units.mk0 c hc)).trans A : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      (A : E7 →L[ℝ] E7).comp (c • ContinuousLinearMap.id ℝ E7) := by
    ext v; simp
  rw [h1, pullAlt_comp, csAux_pullAlt_smul, pullAlt_id]

/-- **Lemma CS0 (the scaled reading of `φ` is admissible).** `φ̃ = ρ(x)⁻³Φ_x^*φ` satisfies
`AdmissibleBg`. Proof: smoothness from `A.smooth x`, `D.smooth` and `IsSmoothForm.mpullback` (as in
`chartReading_scaled_hc1`); positivity: `chartReading` at `p` is `pullAlt (DΦ_x p)` of a positive
form with `DΦ_x p` invertible (`A.isInvertible`), and `λ⁻³·(pullAlt B φ₀-form)` is positive
(`pullAlt` by `λ^{-1}·id`); bound and metric: `A.form_bound x`, `A.metric_equiv x`. -/
theorem scaledReading_phi_admissible (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0}
    (A : ScaleAtlas D c₀ C₀ α) (x : D.M) :
    AdmissibleBg c₀ C₀ α (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q) := by
  refine ⟨?_, ?_, A.form_bound x, A.metric_equiv x⟩
  · exact ((csAux_chartReading_contDiff_top D A D.φ D.smooth x).const_smul _).contDiffOn
  · intro p hp
    obtain ⟨B0, hB⟩ := A.isInvertible x p hp
    let B : E7 ≃L[ℝ] E7 := B0
    have h1 : chartReading (A.chart x) D.φ p =
        pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) D.φ (A.chart x p)) := by
      unfold chartReading pullAlt
      rw [← hB]; rfl
    show IsPositive ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ p)
    rw [h1]
    exact csAux_isPositive_smul (csAux_isPositive_pullAlt (D.positive (A.chart x p)) B)
      (inv_ne_zero (csAux_rho_pos D x).ne')

/-- **Lemma CS1 (linear model system, uniform).** Given `c₀ > 0, C₀, α` there are `Λ > 0`,
coordinates `cf, cg` and a smooth symbol `symA` such that for every admissible background `bg`,
every `C¹` form `ζ` on `B(0,c₀)` and every `|τ| ≤ 1`, on `B(0,c₀)`:
`∑ⱼ Aⱼ ∂ⱼ(cf ζ) + B (cf ζ) = cg(dTComponents bg ζ - (τ DΘ_bg ζ, 0, 0))` with `Aⱼ(p) = symA(bg p) j`,
Dirac factor `K`, metric `g`, all bounds of `dt_chart_system'` with constant `Λ`.
Proof: `chart_symbol_system` (pointwise `symA, symK, symG, symB`) composed with `bg`;
`B(p) = symB(bg p, Dbg p) - τ cg∘(DΘ_{bg p}, 0, 0)∘cf⁻¹`; bounds: `bg(B)` lies in the compact admissible
set `isCompact_admissible C₀`, a compact neighbourhood of it inside the positive forms, `C¹` bounds of
`symA, symK, symB` there; `C^{1,α}` of `symA ∘ bg` from `holderENormOn_one_comp` and the `C^{2,α}` bound
of `bg`; `[B]_α` likewise (`DΘ` smooth, `contDiffOn_Theta`). -/
theorem model_linear_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α ≤ 1) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ (cf : Alt 3 ≃L[ℝ] V35) (cg : (Alt 4 × Alt 5 × Alt 1) ≃L[ℝ] W63)
      (symA : Alt 3 → Fin 7 → (V35 →L[ℝ] W63)),
      (∀ j, ContDiffOn ℝ ∞ (fun w => symA w j) {w | IsPositive w}) ∧ ‖(cg : (Alt 4 × Alt 5 × Alt 1) →L[ℝ] W63)‖ ≤ Λ ∧
      ∀ (bg ζ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (τ : ℝ), AdmissibleBg c₀ C₀ α bg →
      ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ζ p) (ball 0 c₀) → |τ| ≤ 1 →
      ∃ (Ah : Fin 7 → R7 → (V35 →L[ℝ] W63)) (Kh : Fin 7 → R7 → (W63 →L[ℝ] V35))
        (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ) (Bh : R7 → (V35 →L[ℝ] W63)),
        (∀ j, ∀ p ∈ ball (0 : R7) c₀, Ah j p = symA (atPoint (k := 3) bg (show E7 from p)) j) ∧
        (∀ j, ContDiffOn ℝ ∞ (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ ∞ (Kh i) (ball 0 c₀)) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ Λ ∧ ‖Kh j p‖ ≤ Λ ∧
          ‖fderiv ℝ (Ah j) p‖ ≤ Λ ∧ ‖fderiv ℝ (Kh j) p‖ ≤ Λ ∧ ‖Bh p‖ ≤ Λ) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Ah j)) (ball 0 c₀)) ∧
        (∀ j, HolderOnWith Λ.toNNReal α (fderiv ℝ (Kh j)) (ball 0 c₀)) ∧
        HolderOnWith Λ.toNNReal α Bh (ball 0 c₀) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
          (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
        (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ,
          Λ⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
            ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ Λ * ∑ i, ξ i ^ 2) ∧
        ∀ p ∈ ball (0 : R7) c₀,
          ∑ j, Ah j p (pd (fun q : R7 => cf (atPoint (k := 3) ζ (show E7 from q))) j p) +
              Bh p (cf (atPoint (k := 3) ζ (show E7 from p))) =
            cg (dTComponents bg ζ p -
              (τ • (fderiv ℝ Theta (atPoint (k := 3) bg p) (atPoint (k := 3) ζ p) : Alt 4), 0, 0)) := by
  exact cslin_model_linear_system hc₀ hα hα1

/-- **Lemma CS3 (quasilinear model system).** There are `cf` and, for every `Cu`, constants
`C_E ≥ 1`, `r_E > 0` such that: for an admissible background `bg`, `τ ≠ 0`, and a `C¹` form `ũ` on
`B(0,c₀)` with `‖ũ‖ ≤ Cu·s`, `s ≤ r_E`, solving on the ball the model equations
`d(bg + ũ) = τ Θ(bg + ũ)` and `𝔤*_bg(𝖳_bg ũ) = 0`, the coordinates `u = cf ũ` satisfy the
quasilinear system of `quasilinear_chart_system` (same conclusion, with `C_E`, `r_E`).
Proof: rows 1 = first component; rows 2: `d(Θ(bg+ũ)) = τ⁻¹ d d(bg+ũ) = 0` (`Θ(bg+ũ) = τ⁻¹d(bg+ũ)` is
`C¹`, so `d d = 0` classically/weakly, `HasWeakExtDerivOn.weak_zero`), expanded by the chain rule
(`contDiffOn_Theta`); `Ê(p,w) = cg∘(0, ∑ⱼ eʲ∧(DΘ_{bg p + w} - DΘ_{bg p})(·), 0)∘cf⁻¹` in the
`j`-th slot, Lipschitz in `w` with constant uniform on a compact neighbourhood of the admissible set
(`isCompact_admissible`, `quadratic_estimate`-type argument for `DΘ`); `A, K, g` from
`chart_symbol_system` at `bg`; `B̂, f̂` collect the terms in `(p, w)` (they contain `τ` and `Dbg`).
ORDER: `C_E` from `C₀`, `Cu` and the Lipschitz constant on a FIXED compact neighbourhood, then
`r_E`. -/
theorem model_nonlinear_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) :
    ∃ cf : Alt 3 ≃L[ℝ] V35, ∀ Cu : ℝ, ∃ CE rE : ℝ, 1 ≤ CE ∧ 0 < rE ∧
    ∀ (bg ũ : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (τ s : ℝ), AdmissibleBg c₀ C₀ α bg → τ ≠ 0 →
    ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) ũ p) (ball 0 c₀) →
    (∀ p ∈ ball (0 : E7) c₀, ‖atPoint (k := 3) ũ p‖ ≤ Cu * s) → 0 ≤ s → s ≤ rE →
    (∀ p ∈ ball (0 : E7) c₀, atPoint (k := 4) (TauCeti.mextDeriv (fun y => bg y + ũ y)) p =
      τ • Theta (atPoint (k := 3) bg p + atPoint (k := 3) ũ p)) →
    (∀ p ∈ ball (0 : E7) c₀, (dTComponents bg ũ p).2.2 = 0) →
    ∃ (Ah : Fin 7 → R7 → (V35 →L[ℝ] W63)) (Kh : Fin 7 → R7 → (W63 →L[ℝ] V35))
      (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ) (Eh : Fin 7 → R7 → V35 → (V35 →L[ℝ] W63))
      (Bh : R7 → V35 → (V35 →L[ℝ] W63)) (fh : R7 → V35 → W63),
      let u : R7 → V35 := fun q => cf (atPoint (k := 3) ũ (show E7 from q))
      (∀ j, ContDiffOn ℝ ∞ (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ ∞ (Kh i) (ball 0 c₀)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ CE ∧ ‖Kh j p‖ ≤ CE) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
        (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, CE⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ CE * ∑ i, ξ i ^ 2) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun q : R7 × V35 => Eh j q.1 q.2) (ball 0 c₀ ×ˢ ball 0 (CE * rE))) ∧
      ContDiffOn ℝ ∞ (fun q : R7 × V35 => Bh q.1 q.2) (ball 0 c₀ ×ˢ ball 0 (CE * rE)) ∧
      ContDiffOn ℝ ∞ (fun q : R7 × V35 => fh q.1 q.2) (ball 0 c₀ ×ˢ ball 0 (CE * rE)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j w, ‖w‖ < CE * rE → ‖Eh j p w‖ ≤ CE * ‖w‖) ∧
      (∀ p ∈ ball (0 : R7) c₀, ‖u p‖ ≤ CE * s ∧ ‖u p‖ < CE * rE) ∧
      ∀ p ∈ ball (0 : R7) c₀,
        ∑ j, (Ah j p + Eh j p (u p)) (pd u j p) + Bh p (u p) (u p) = fh p (u p) := by
  exact csnl_model_nonlinear_system hc₀

/-- **CS4 (naturality of the nonlinear equation, the gauge condition and the pointwise norm;
`csn_nonlinear_natural`).** For a `C¹` form `η` with `φ + η` positive, `d(φ+η) = τ₀Θ(φ+η)` and
`𝔤*_φ(𝖳_φη) = 0` on `M`, the scaled readings `φ̃, ũ = ρ(x)⁻³Φ_x^*(φ, η)` satisfy on `B(0,c₀)`:
`d(φ̃+ũ) = τ₀ρ(x) Θ(φ̃+ũ)`, `(dTComponents φ̃ ũ).2.2 = 0`, and
`‖ũ(p)‖ ≤ C₀^{3/2} formNorm(φ(Φ_x p), η(Φ_x p))`. (The hypothesis `hpos` is needed:
`Θ` has the junk value `ψ₀` at non-positive forms.) -/
theorem chartReading_nonlinear_natural' (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0}
    (A : ScaleAtlas D c₀ C₀ α) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hpos : ∀ x, IsPositive (D.φ x + η x))
    (heq : ∀ x, atPoint (k := 4)
      (TauCeti.mextDeriv (fun y => D.φ y + η y)) x = D.τ₀ • Theta (D.φ x + η x))
    (hgauge : GaugeCondT D.φ η) (x : D.M) :
    ∀ p ∈ ball (0 : E7) c₀,
      atPoint (k := 4) (TauCeti.mextDeriv (M := E7)
        (fun y => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ y +
          (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η y)) p =
        (D.τ₀ * D.ρ x) • Theta ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ p +
          (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p) ∧
      (dTComponents (M := E7) (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
        (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η q) p).2.2 = 0 ∧
      ‖(D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p‖ ≤
        C₀ ^ ((3 : ℝ) / 2) * formNorm (D.φ (A.chart x p)) (atPoint η (A.chart x p)) :=
  csn_nonlinear_natural D A η hη hpos heq hgauge x


private theorem csAux_holder_smul_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ≥0)
    (s : Set E7) (f : E7 → X) (r : ℝ) :
    eHolderNorm α (s.domRestrict (fun p => r • f p)) ≤ ‖r‖ₑ * eHolderNorm α (s.domRestrict f) := by
  refine holder_domRestrict_le fun x hx y hy => ?_
  rw [edist_smul₀]
  calc _ = ‖r‖ₑ * edist (f x) (f y) := by rw [ENNReal.smul_def]; rfl
    _ ≤ _ := by
      rw [mul_assoc]; exact mul_le_mul' le_rfl (edist_le_holder_domRestrict f hx hy)

private theorem csAux_enorm_triple {X Y Z : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z] (u : X × Y × Z) : ‖u‖ₑ ≤ ‖u.1‖ₑ + ‖u.2.1‖ₑ + ‖u.2.2‖ₑ := by
  have h1 : ‖u‖ₑ = max ‖u.1‖ₑ ‖u.2‖ₑ := by
    show ((‖u‖₊ : ℝ≥0) : ℝ≥0∞) = _
    rw [Prod.nnnorm_def]; exact ENNReal.coe_max _ _
  have h2 : ‖u.2‖ₑ = max ‖u.2.1‖ₑ ‖u.2.2‖ₑ := by
    show ((‖u.2‖₊ : ℝ≥0) : ℝ≥0∞) = _
    rw [Prod.nnnorm_def]; exact ENNReal.coe_max _ _
  rw [h1, h2, max_le_iff, max_le_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact (le_self_add).trans le_self_add
  · exact (le_add_self : ‖u.2.1‖ₑ ≤ ‖u.1‖ₑ + ‖u.2.1‖ₑ).trans le_self_add
  · exact le_add_self

/-- **Lemma (bookkeeping): `C^{0,α}` norm of a linear image of a triple.** For a continuous linear
`L : X × Y × Z → W` and maps `a, b, c` on `s`:
`holderENormOn 0 α s (L ∘ (a, b, c)) ≤ ‖L‖ₑ (holderENormOn 0 α s a + holderENormOn 0 α s b + holderENormOn 0 α s c)`.
Proof: `holderENormOn_zero_eq` (HolderBall.lean), `‖(x,y,z)‖ ≤ ‖x‖+‖y‖+‖z‖` (sup norm), sup and Hölder
parts separately (`holder_domRestrict_le`, `edist_le_holder_domRestrict`). -/
theorem holderENormOn_zero_clm_triple {X Y Z W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : (X × Y × Z) →L[ℝ] W) (α : ℝ≥0) (s : Set E7)
    (a : E7 → X) (b : E7 → Y) (c : E7 → Z) :
    holderENormOn 0 α s (fun p => L (a p, b p, c p)) ≤
      ‖L‖ₑ * (holderENormOn 0 α s a + holderENormOn 0 α s b + holderENormOn 0 α s c) := by
  have hL : ∀ u : X × Y × Z, ‖L u‖ₑ ≤ ‖L‖ₑ * ‖u‖ₑ := fun u => by
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (L.le_opNorm u)
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq, holderENormOn_zero_eq]
  generalize hA : (⨆ x ∈ s, ‖a x‖ₑ) = A
  generalize hB' : (⨆ x ∈ s, ‖b x‖ₑ) = B
  generalize hC : (⨆ x ∈ s, ‖c x‖ₑ) = C
  generalize hHa : eHolderNorm α (s.domRestrict a) = Ha
  generalize hHb : eHolderNorm α (s.domRestrict b) = Hb
  generalize hHc : eHolderNorm α (s.domRestrict c) = Hc
  have h1 : (⨆ x ∈ s, ‖L (a x, b x, c x)‖ₑ) ≤ ‖L‖ₑ * (A + B + C) := by
    refine iSup₂_le fun x hx => ?_
    calc _ ≤ ‖L‖ₑ * ‖(a x, b x, c x)‖ₑ := hL _
      _ ≤ ‖L‖ₑ * (‖a x‖ₑ + ‖b x‖ₑ + ‖c x‖ₑ) := mul_le_mul' le_rfl (csAux_enorm_triple _)
      _ ≤ _ := by
        refine mul_le_mul' le_rfl ?_
        rw [← hA, ← hB', ← hC]
        gcongr
        · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖a x‖ₑ) x hx
        · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖b x‖ₑ) x hx
        · exact le_iSup₂ (f := fun x (_ : x ∈ s) => ‖c x‖ₑ) x hx
  have h2 : eHolderNorm α (s.domRestrict (fun p => L (a p, b p, c p))) ≤ ‖L‖ₑ * (Ha + Hb + Hc) := by
    refine holder_domRestrict_le fun x hx y hy => ?_
    have e1 : edist (L (a x, b x, c x)) (L (a y, b y, c y)) ≤ ‖L‖ₑ * edist (a x, b x, c x) (a y, b y, c y) := by
      rw [edist_eq_enorm_sub, edist_eq_enorm_sub, ← map_sub]
      exact hL _
    have e2 : edist (a x, b x, c x) (a y, b y, c y) ≤ edist (a x) (a y) + edist (b x) (b y) + edist (c x) (c y) := by
      simp only [Prod.edist_eq, max_le_iff]
      refine ⟨?_, ?_, ?_⟩
      · calc _ ≤ edist (a x) (a y) + edist (b x) (b y) := le_self_add
          _ ≤ _ := le_self_add
      · calc _ ≤ edist (a x) (a y) + edist (b x) (b y) := le_add_self
          _ ≤ _ := le_self_add
      · exact le_add_self
    have ea := edist_le_holder_domRestrict (α := α) a hx hy
    have eb := edist_le_holder_domRestrict (α := α) b hx hy
    have ec := edist_le_holder_domRestrict (α := α) c hx hy
    rw [hHa] at ea; rw [hHb] at eb; rw [hHc] at ec
    calc _ ≤ _ := e1
      _ ≤ ‖L‖ₑ * (Ha * edist x y ^ (α : ℝ) + Hb * edist x y ^ (α : ℝ) + Hc * edist x y ^ (α : ℝ)) :=
          mul_le_mul' le_rfl (e2.trans (add_le_add (add_le_add ea eb) ec))
      _ = _ := by rw [← add_mul, ← add_mul, mul_assoc]
  calc _ ≤ ‖L‖ₑ * (A + B + C) + ‖L‖ₑ * (Ha + Hb + Hc) := add_le_add h1 h2
    _ = _ := by rw [← mul_add]; congr 1; ring

/-- **Lemma (bookkeeping): homogeneity of `holderENormOn 0`.**
`holderENormOn 0 α s (fun p => r • f p) = ‖r‖ₑ * holderENormOn 0 α s f`. Proof: `holderENormOn_zero_eq`,
`enorm_smul`, `ENNReal.mul_iSup`, `eHolderNorm_smul`-type identity (or two inequalities via
`holder_domRestrict_le`). -/
theorem holderENormOn_zero_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (α : ℝ≥0)
    (s : Set E7) (f : E7 → X) (r : ℝ) :
    holderENormOn 0 α s (fun p => r • f p) = ‖r‖ₑ * holderENormOn 0 α s f := by
  rw [holderENormOn_zero_eq, holderENormOn_zero_eq, mul_add]
  congr 1
  · simp_rw [enorm_smul]
    rw [ENNReal.mul_iSup]
    exact iSup_congr fun x => by rw [ENNReal.mul_iSup]
  · apply le_antisymm (csAux_holder_smul_le α s f r)
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    have h := csAux_holder_smul_le α s (fun p => r • f p) r⁻¹
    simp only [smul_smul, inv_mul_cancel₀ hr, one_smul] at h
    have h2 : ‖r‖ₑ * eHolderNorm α (s.domRestrict f) ≤ ‖r‖ₑ * (‖r⁻¹‖ₑ * eHolderNorm α (s.domRestrict fun p => r • f p)) :=
      mul_le_mul' le_rfl h
    rw [← mul_assoc, ← enorm_mul, mul_inv_cancel₀ hr] at h2
    simpa using h2

end Existence
end EinsteinSmallDiameter
