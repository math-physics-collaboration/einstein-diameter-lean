import EinsteinSmallDiameter.Models.Hypotheses
import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.FlatLiouville
import EinsteinSmallDiameter.Existence.CoreLiouville
import EinsteinSmallDiameter.Existence.SymbolBridge
import EinsteinSmallDiameter.Existence.ChartSystemSymbol

/-!
# The models assumption in the threshold form used by the blow-up block

The L4 hypothesis `Models.HModelsApprox` (with `HKernel`, `HReduced`) is not sufficient for the
contradiction arguments of the uniform estimates (for three-forms and for the gauge pairs `(V,u)`). This file states the form `ModelAmendments`; it
IMPLIES `HModelsApprox` (`ModelAmendments.toHModelsApprox`).

**Threshold form.** For every `t ∈ (0,1]` every point has a *good* model whose parameters are bounded
in terms of `t` (core: `κ ≥ t`; flat: `N₀ ≤ Nc t`, cap, `dist(·,L)` and group representatives
`≤ Dc t`, rate (A7) `Cu t`) with error `ε i` at size `R i`, or a *coarse* uncapped flat model with
uniformly bounded parameters and error `ε i + η t` at size `min (R i) (S t)`, `η t → 0`, `S t → ∞`.

Amendments:
* (A1′) the threshold form (replaces `κ ≥ κ₀` and `cap ≤ D₀`; bounds `N₀`);
* (A2) one `Y`-atlas `chartY`, common to all core models (no bounds: the core blow-up argument is
  per chart);
* (A3) a fixed finite group `Fg ⊂ G₂` fixing no vector, `kb` an orthonormal basis of its invariant
  3-forms (`TypeVGroup`); type (v): `cap ≤ Dc t`, `dist(·,L) ≤ Dc t`;
* (A4) chart compatibility on model overlaps, `ChartCompat` (`τ` need not fix the point);
* (A5) transitions of the scale atlas (`AtlasTransitions`, in `UniformEstimates.lean`);
* (A6) type (v): every `A ∈ Fg` is the linear part of an allowed map with `‖b‖ ≤ Dc t`;
* (A7) uncapped models: `dist(·, L)` unbounded at a uniform linear rate;
* (A8) model charts are `C^{2,α}`-compatible with the scale atlas (`FlatAtlasCompat`, `CoreAtlasCompat`).

Proved: `flat_bridge`, `core_bridge`, `FlatCharts.mono`, `CoreCharts.mono`,
`FlatApproxC.toFlatApprox`, `ModelAmendments.toHModelsApprox`.
The limit objects are built in
`BlowupDeleted.lean` without a limit `FlatModel`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- (A3) data for type (v): a fixed finite group of linear isometries fixing `φ₀`, with no non-zero
fixed vector, and an orthonormal basis `kb` of its invariant 3-forms. -/
structure TypeVGroup (kb : Fin 7 → Alt 3) where
  Fg : Finset (E7 ≃ₗᵢ[ℝ] E7)
  fix_phi : ∀ A ∈ Fg, pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) stdPhi = stdPhi
  noFixed : ∀ u : E7, (∀ A ∈ Fg, A u = u) → u = 0
  kb_inv : ∀ A ∈ Fg, ∀ a, pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) (kb a) = kb a
  kb_orth : ∀ a b, altInner3 (kb a) (kb b) = if a = b then 1 else 0
  kb_span : ∀ c : Alt 3, (∀ A ∈ Fg, pullAlt (A.toContinuousLinearEquiv : E7 →L[ℝ] E7) c = c) →
    c ∈ Submodule.span ℝ (Set.range kb)

/-- **(A4), chart compatibility on model overlaps (B5')**, for a given chart family: for admissible
`v, w` and `p ∈ B(v, rad v/2) ∩ B(w, rad w/2)` there is a transition `τ` with `Ψ_w ∘ τ = Ψ_v` on
`B(p, min(rad v, rad w)/4)` and `‖τ − id‖_{C²} ≤ ε` there. (`τ p = p` is not demanded: it fails for the concrete charts by up to the circle mesh `2πg_s/s`.
`τ` must also be `C²` on the ball: `holderENormOn` uses `iteratedFDeriv`, which is
`0` where `τ` is not differentiable, so without this clause the bound would be vacuous; the same clause
is part of (B4') of `FlatCharts`, (A8) and (A5) `AtlasTransitions`.)
Used to glue the chart limits to ONE field on `ℝ⁷ ∖ L`. -/
def ChartCompat {X : Type*} (Ψ : E7 → E7 → X) (m : FlatModel) (R ε : ℝ) : Prop :=
  ∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2) ∩ ball w (m.rad w / 2),
    ∃ τ : E7 → E7, (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), Ψ w (τ p') = Ψ v p') ∧
      holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - p') ≤
        ENNReal.ofReal ε ∧ ContDiffOn ℝ 2 τ (ball p (min (m.rad v) (m.rad w) / 4))

/-- The clauses (B1')–(B4'), (K) of L4's `FlatApprox` for an EXPLICIT chart family `Ψ` (the body of
`FlatApprox`; `FlatApprox` is `∃ Ψ, FlatCharts … Ψ`). -/
def FlatCharts (D : G2Datum) (α : ℝ≥0) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (kb : Fin 7 → Alt 3) (K : ℝ → ℝ) (x : D.M) (m : FlatModel) (R ε : ℝ)
    (Ψ : E7 → E7 → D.M) : Prop :=
    (∀ v, ContMDiff 𝓘₇ 𝓘₇ ∞ (Ψ v)) ∧
    (∀ v ∈ m.Adm R,
      holderENormOn 1 α (ball v (m.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading (Ψ v) D.φ p - stdPhi) ≤ ENNReal.ofReal ε ∧
        ∀ p ∈ ball v (m.rad v), |D.ρ (Ψ v p) / D.ρ x - m.dInf p| ≤ ε) ∧
    ((0 : E7) ∈ m.Adm R ∧ Ψ 0 0 = x) ∧
    (∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), ∀ q ∈ ball w (m.rad w / 2),
      Ψ v p = Ψ w q → ∃ g ∈ m.allowed, ∃ τ : E7 → E7, τ p = q ∧
        (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), Ψ w (τ p') = Ψ v p') ∧
        holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε) ∧
    (∀ v ∈ m.Adm R, ∀ g ∈ m.allowed, g.toFun v ∈ m.Adm R → ‖g.toFun v - v‖ ≤ R →
      ∃ τ : E7 → E7, (∀ p' ∈ ball v (m.rad v / 2), Ψ (g.toFun v) (τ p') = Ψ v p') ∧
        holderENormOn 2 0 (ball v (m.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
        ContDiffOn ℝ 2 τ (ball v (m.rad v / 2))) ∧
    (m.cap.isSome →
      (∀ v ∈ m.Adm R, ∀ a, holderENormOn 1 0 (ball v (m.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading (Ψ v) (κ a) p - kb a) ≤ ENNReal.ofReal ε) ∧
      ∀ d ∈ m.cap, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, K σ * d ≤ R → ∀ z : D.M, σ * D.Lb ≤ D.ρ z →
        ∃ v ∈ m.Adm R, ‖v‖ ≤ K σ * d ∧ z ∈ Ψ v '' ball v (m.rad v / 2))

/-- `FlatCharts` is monotone in the error. -/
theorem FlatCharts.mono {D : G2Datum} {α : ℝ≥0} {κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3}
    {kb : Fin 7 → Alt 3} {K : ℝ → ℝ} {x : D.M} {m : FlatModel} {R ε ε' : ℝ} {Ψ : E7 → E7 → D.M}
    (hε : ε ≤ ε') (h : FlatCharts D α κ kb K x m R ε Ψ) : FlatCharts D α κ kb K x m R ε' Ψ := by
  have hE : ENNReal.ofReal ε ≤ ENNReal.ofReal ε' := ENNReal.ofReal_le_ofReal hε
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, fun v hv => ⟨(h2 v hv).1.trans hE, fun p hp => ((h2 v hv).2 p hp).trans hε⟩, h3,
    fun v hv w hw p hp q hq he => ?_, fun v hv g hg hgv hgR => ?_, fun hc => ?_⟩
  · obtain ⟨g, hg, τ, h1, h2, h3⟩ := h4 v hv w hw p hp q hq he
    exact ⟨g, hg, τ, h1, h2, h3.trans hE⟩
  · obtain ⟨τ, h1, h2, h3⟩ := h5 v hv g hg hgv hgR
    exact ⟨τ, h1, h2.trans hE, h3⟩
  · exact ⟨fun v hv a => ((h6 hc).1 v hv a).trans hE, (h6 hc).2⟩

/-- `ChartCompat` is monotone in the error. -/
theorem ChartCompat.mono {X : Type*} {Ψ : E7 → E7 → X} {m : FlatModel} {R ε ε' : ℝ}
    (hε : ε ≤ ε') (h : ChartCompat Ψ m R ε) : ChartCompat Ψ m R ε' := by
  intro v hv w hw p hp
  obtain ⟨τ, h1, h2, h3⟩ := h v hv w hw p hp
  exact ⟨τ, h1, h2.trans (ENNReal.ofReal_le_ofReal hε), h3⟩

/-- An explicit chart family satisfying `FlatCharts` witnesses L4's `FlatApprox`. -/
theorem FlatCharts.toFlatApprox {D : G2Datum} {α : ℝ≥0} {κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3}
    {kb : Fin 7 → Alt 3} {K : ℝ → ℝ} {x : D.M} {m : FlatModel} {R ε : ℝ} {Ψ : E7 → E7 → D.M}
    (h : FlatCharts D α κ kb K x m R ε Ψ) : FlatApprox D α κ kb K x m R ε := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨Ψ, h1, h2, h3, h4, fun v hv g hg hgv hgR => ?_, h6⟩
  obtain ⟨τ, k1, k2, -⟩ := h5 v hv g hg hgv hgR
  exact ⟨τ, k1, k2⟩

/-- `FlatApprox` with the compatibility clause (A4) for the SAME charts. -/
def FlatApproxC (D : G2Datum) (α : ℝ≥0) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (kb : Fin 7 → Alt 3) (K : ℝ → ℝ) (x : D.M) (m : FlatModel) (R ε : ℝ) : Prop :=
  ∃ Ψ : E7 → E7 → D.M,
    (∀ v, ContMDiff 𝓘₇ 𝓘₇ ∞ (Ψ v)) ∧
    (∀ v ∈ m.Adm R,
      holderENormOn 1 α (ball v (m.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading (Ψ v) D.φ p - stdPhi) ≤ ENNReal.ofReal ε ∧
        ∀ p ∈ ball v (m.rad v), |D.ρ (Ψ v p) / D.ρ x - m.dInf p| ≤ ε) ∧
    ((0 : E7) ∈ m.Adm R ∧ Ψ 0 0 = x) ∧
    (∀ v ∈ m.Adm R, ∀ w ∈ m.Adm R, ∀ p ∈ ball v (m.rad v / 2), ∀ q ∈ ball w (m.rad w / 2),
      Ψ v p = Ψ w q → ∃ g ∈ m.allowed, ∃ τ : E7 → E7, τ p = q ∧
        (∀ p' ∈ ball p (min (m.rad v) (m.rad w) / 4), Ψ w (τ p') = Ψ v p') ∧
        holderENormOn 2 0 (ball p (min (m.rad v) (m.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε) ∧
    (∀ v ∈ m.Adm R, ∀ g ∈ m.allowed, g.toFun v ∈ m.Adm R → ‖g.toFun v - v‖ ≤ R →
      ∃ τ : E7 → E7, (∀ p' ∈ ball v (m.rad v / 2), Ψ (g.toFun v) (τ p') = Ψ v p') ∧
        holderENormOn 2 0 (ball v (m.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε) ∧
    (m.cap.isSome →
      (∀ v ∈ m.Adm R, ∀ a, holderENormOn 1 0 (ball v (m.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading (Ψ v) (κ a) p - kb a) ≤ ENNReal.ofReal ε) ∧
      ∀ d ∈ m.cap, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, K σ * d ≤ R → ∀ z : D.M, σ * D.Lb ≤ D.ρ z →
        ∃ v ∈ m.Adm R, ‖v‖ ≤ K σ * d ∧ z ∈ Ψ v '' ball v (m.rad v / 2)) ∧
    ChartCompat Ψ m R ε

/-- The clause (A4) implies L4's. -/
theorem FlatApproxC.toFlatApprox {D : G2Datum} {α : ℝ≥0} {κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3}
    {kb : Fin 7 → Alt 3} {K : ℝ → ℝ} {x : D.M} {m : FlatModel} {R ε : ℝ}
    (h : FlatApproxC D α κ kb K x m R ε) : FlatApprox D α κ kb K x m R ε := by
  obtain ⟨Ψ, h1, h2, h3, h4, h5, h6, -⟩ := h
  exact ⟨Ψ, h1, h2, h3, h4, h5, h6⟩

/-- **(A8), flat: model charts vs. the scale atlas.** For `r > 0`, every admissible centre `v` with
`rad v ≥ r` and every `p ∈ B(v, rad v/2)`, with `z = Ψ_v p`: a transition `τ` with `τ p = 0`,
`Φ_z ∘ τ = Ψ_v` on `B(p, r₂ r)`, `τ(B(p, r₂ r)) ⊆ B_{c₀}` and `‖τ‖_{C^{2,α}(B(p, r₂ r))} ≤ CA r`.
`τ` is required to be `C²` on that ball (otherwise the `C^{2,α}` bound, built on `iteratedFDeriv`, is
vacuous). Needed to bound the model-chart readings of `η` by `‖η‖_{C^{1,α}_δ}`, which is measured in the
atlas charts. -/
def FlatAtlasCompat {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (Ψ : E7 → E7 → D.M) (m : FlatModel) (R : ℝ) (r₂ CA : ℝ → ℝ) : Prop :=
  ∀ r > 0, ∀ v ∈ m.Adm R, r ≤ m.rad v → ∀ p ∈ ball v (m.rad v / 2), ∃ τ : E7 → E7, τ p = 0 ∧
    (∀ q ∈ ball p (r₂ r), τ q ∈ ball (0 : E7) c₀ ∧ A.chart (Ψ v p) (τ q) = Ψ v q) ∧
    holderENormOn 2 α (ball p (r₂ r)) τ ≤ ENNReal.ofReal (CA r) ∧ ContDiffOn ℝ 2 τ (ball p (r₂ r))

/-- The body of L4's `CoreApprox` for EXPLICIT `Ψ, y₀` (`CoreApprox` is `∃ Ψ y₀, CoreCharts … Ψ y₀`). -/
def CoreCharts (D : G2Datum) (α : ℝ≥0) (AH : AtiyahHitchinData) (x : D.M) (m : CoreModel AH)
    (R ε : ℝ) (Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M) (y₀ : AH.Y) : Prop :=
  Ψ 0 y₀ = x ∧ AH.r y₀ ≤ R ∧
    ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : AH.Y, AH.r y ≤ R →
      let Φ : E7 → D.M := fun p ↦ Ψ (t₀ + tProj p) (m.chartY y (wProj p))
      ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧
      holderENormOn 1 α (ball 0 (1 / 2))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ p - coreReading m y p) ≤ ENNReal.ofReal ε ∧
      ∀ p ∈ ball (0 : E7) (1 / 2),
        |D.ρ (Φ p) / D.ρ x - m.κ * max (AH.r (m.chartY y (wProj p))) 1| ≤ ε

/-- Explicit core charts witness L4's `CoreApprox`. -/
theorem CoreCharts.toCoreApprox {D : G2Datum} {α : ℝ≥0} {AH : AtiyahHitchinData} {x : D.M}
    {m : CoreModel AH} {R ε : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M} {y₀ : AH.Y}
    (h : CoreCharts D α AH x m R ε Ψ y₀) : CoreApprox D α AH x m R ε := ⟨Ψ, y₀, h⟩

/-- `CoreCharts` is monotone in the error. -/
theorem CoreCharts.mono {D : G2Datum} {α : ℝ≥0} {AH : AtiyahHitchinData} {x : D.M}
    {m : CoreModel AH} {R ε ε' : ℝ} {Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M} {y₀ : AH.Y}
    (hε : ε ≤ ε') (h : CoreCharts D α AH x m R ε Ψ y₀) : CoreCharts D α AH x m R ε' Ψ y₀ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, fun t₀ ht₀ y hy => ?_⟩
  obtain ⟨k1, k2, k3⟩ := h3 t₀ ht₀ y hy
  exact ⟨k1, k2.trans (ENNReal.ofReal_le_ofReal hε), fun p hp => (k3 p hp).trans hε⟩

/-- **(A8), core.** For `r > 0` with `r ≤ κ`, every core chart `Φ_{t₀,y}` (`‖t₀‖ ≤ R`, `r_Y(y) ≤ R`) and
`p ∈ B(0, 1/4)`: a transition `τ` with `τ p = 0`, `Φ_{Φ_{t₀,y} p} ∘ τ = Φ_{t₀,y}` on `B(p, r₂ r)`
(atlas chart on the left), `τ(B(p, r₂ r)) ⊆ B_{c₀}`, `‖τ‖_{C^{2,α}} ≤ CA r`. -/
def CoreAtlasCompat {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    {AH : AtiyahHitchinData} (Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M) (m : CoreModel AH)
    (R : ℝ) (r₂ CA : ℝ → ℝ) : Prop :=
  ∀ r > 0, r ≤ m.κ → ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : AH.Y, AH.r y ≤ R →
    ∀ p ∈ ball (0 : E7) (1 / 4), ∃ τ : E7 → E7, τ p = 0 ∧
      (∀ q ∈ ball p (r₂ r), τ q ∈ ball (0 : E7) c₀ ∧
        A.chart (Ψ (t₀ + tProj p) (m.chartY y (wProj p))) (τ q) =
          Ψ (t₀ + tProj q) (m.chartY y (wProj q))) ∧
      holderENormOn 2 α (ball p (r₂ r)) τ ≤ ENNReal.ofReal (CA r) ∧
        ContDiffOn ℝ 2 τ (ball p (r₂ r))

/-- **Parameter bounds of a flat model** (A1′ for `N₀`, A3, A6, A7): `N₀ ≤ N`; if capped: `cap ≤ Dm`,
`dist(·, L) ≤ Dm` and (A6) every `A ∈ Fg` is the linear part of an allowed map with `‖b‖ ≤ Dm`;
if uncapped (A7): for every `T ≥ 0` a point `p` with `‖p‖ ≤ Cu (T + 1)` and `dist(p, L) ≥ T`. -/
def FlatGood {kb : Fin 7 → Alt 3} (grp : TypeVGroup kb) (N : ℕ) (Dm Cu : ℝ) (m : FlatModel) :
    Prop :=
  m.N₀ ≤ N ∧
    (∀ d ∈ m.cap, d ≤ Dm ∧ (∀ p, infDist p m.L ≤ Dm) ∧
      ∀ A ∈ grp.Fg, ∃ g ∈ m.allowed, g.A = A ∧ ‖g.b‖ ≤ Dm) ∧
    (m.cap = none → ∀ T : ℝ, 0 ≤ T → ∃ p : E7, ‖p‖ ≤ Cu * (T + 1) ∧ T ≤ infDist p m.L)

/-- **A good core model at threshold `t`** (alternative 1 of `ModelAmendments.model`): `κ ≥ t`, the
common atlas `chartY` (A2), explicit charts with `CoreCharts` and (A8). -/
def GoodCore (D : G2Datum) (α : ℝ≥0) (AH : AtiyahHitchinData) {c₀ C₀ : ℝ}
    (A : ScaleAtlas D c₀ C₀ α) (chartY : AH.Y → E4 → AH.Y) (r₂ CA : ℝ → ℝ) (t : ℝ) (x : D.M)
    (R ε : ℝ) : Prop :=
  ∃ (m : CoreModel AH) (Ψ : EuclideanSpace ℝ (Fin 3) → AH.Y → D.M) (y₀ : AH.Y),
    t ≤ m.κ ∧ m.chartY = chartY ∧ CoreCharts D α AH x m R ε Ψ y₀ ∧ CoreAtlasCompat A Ψ m R r₂ CA

/-- **A flat model with explicit charts and parameter bounds** (alternatives 2, 3 of
`ModelAmendments.model`): a flat model `m` satisfying `P`, charts `Ψ` with `FlatCharts`, (A4), (A8) and
`FlatGood grp N Dm Cu m`. -/
def FlatAt (D : G2Datum) (α : ℝ≥0) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) {kb : Fin 7 → Alt 3}
    (K : ℝ → ℝ) {c₀ C₀ : ℝ} (A : ScaleAtlas D c₀ C₀ α) (grp : TypeVGroup kb) (r₂ CA : ℝ → ℝ)
    (N : ℕ) (Dm Cu : ℝ) (P : FlatModel → Prop) (x : D.M) (R ε : ℝ) : Prop :=
  ∃ (m : FlatModel) (Ψ : E7 → E7 → D.M), P m ∧ FlatCharts D α κ kb K x m R ε Ψ ∧
    ChartCompat Ψ m R ε ∧ FlatAtlasCompat A Ψ m R r₂ CA ∧ FlatGood grp N Dm Cu m

/-- **The models assumption in threshold form, with the amendments (A1′)–(A4), (A6)–(A8)** ((A5) is
`AtlasTransitions`). For every threshold `t ∈ (0,1]`, every point of every member has a good core
model (`κ ≥ t`), a good flat model (bounds `Nc t`, `Dc t`, `Cu t`; error `ε i`, size `R i`), or a coarse
uncapped flat model (bounds `Ncoarse`, `Cucoarse`; error `ε i + η t`, size `min (R i) (S t)`).
Implies L4's `HModelsApprox` (`toHModelsApprox`). -/
structure ModelAmendments (D : ℕ → G2Datum) (α : ℝ≥0) (AH : AtiyahHitchinData)
    (κ : ∀ i, Fin 7 → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3) (kb : Fin 7 → Alt 3) (K : ℝ → ℝ)
    (G : HGeometry D α) where
  R : ℕ → ℝ
  ε : ℕ → ℝ
  hR : Tendsto R atTop atTop
  hε : Tendsto ε atTop (𝓝 0)
  /-- (A1′) the extra error of coarse models, `η t → 0` as `t → 0⁺`. -/
  η : ℝ → ℝ
  η_nonneg : ∀ t, 0 ≤ η t
  hη : Tendsto η (𝓝[>] 0) (𝓝 0)
  /-- (A1′) the size of coarse models, `S t → ∞` as `t → 0⁺`. -/
  S : ℝ → ℝ
  hS : Tendsto S (𝓝[>] 0) atTop
  /-- (A1′), (A3), (A6), (A7): parameter bounds of good flat models at threshold `t`. -/
  Nc : ℝ → ℕ
  Dc : ℝ → ℝ
  Cu : ℝ → ℝ
  /-- Uniform parameter bounds of coarse models. -/
  Ncoarse : ℕ
  Cucoarse : ℝ
  /-- (A2): one `Y`-atlas, common to all core models (`GoodCore … chartY …`). Its charts are smooth
  local diffeomorphisms at `0` with `chartY y 0 = y` (the fields of `CoreModel`); nothing else is
  required. There is no field bounding `mfderiv (chartY y) p`, `p ∈ B(0,1)`, in the manifold charts `chartAt`
  of `Y`: it cannot be supplied for an
  arbitrary `AtiyahHitchinData`, whose `chartAt` may rescale by unbounded factors near a point. -/
  chartY : AH.Y → E4 → AH.Y
  /-- (A3) -/
  grp : TypeVGroup kb
  /-- (A8) constants. -/
  r₂ : ℝ → ℝ
  r₂_pos : ∀ r > 0, 0 < r₂ r
  CA : ℝ → ℝ
  /-- The model of each point at each threshold. -/
  model : ∀ t ∈ Ioc (0 : ℝ) 1, ∀ i (x : (D i).M),
    GoodCore (D i) α AH (G.atlas i) chartY r₂ CA t x (R i) (ε i) ∨
    FlatAt (D i) α (κ i) K (G.atlas i) grp r₂ CA (Nc t) (Dc t) (Cu t) (fun _ => True) x
      (R i) (ε i) ∨
    FlatAt (D i) α (κ i) K (G.atlas i) grp r₂ CA Ncoarse 0 Cucoarse (fun m => m.cap = none) x
      (min (R i) (S t)) (ε i + η t)

/-- The increasing triples `a < b < c` of `Fin 7` in lexicographic order (35 of them): the
coordinates of `Λ³` used by the tables of `DTSymbolData.lean`. -/
def incTriples : List (Fin 3 → Fin 7) :=
  (List.finRange 7).flatMap fun a => (List.finRange 7).flatMap fun b =>
    (List.finRange 7).filterMap fun c => if a < b ∧ b < c then some ![a, b, c] else none

/-- The `n`-th increasing triple. -/
def incTriple (n : Fin 35) : Fin 3 → Fin 7 := incTriples.getD n ![0, 0, 0]

/-- The coefficients of a 3-form field on `ℝ⁷` on the increasing triples, as a map
`ℝ⁷ → ℝ³⁵` (domain `EuclideanSpace ℝ (Fin 7)`, the same space as `E7`). -/
noncomputable def coefOf (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) :
    EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 35) :=
  fun y => WithLp.toLp 2 (fun n => atPoint u (show E7 from y) (fun r => E7.e (incTriple n r)))

section FlatBridgeProof
open G2 E7

theorem fb_inc : ∀ n : Fin 35, incTriple n = fun r => sbIdx3.t n r := by decide

theorem fb_coef (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) :
    coefOf u = fun y => sbCf (atPoint (k := 3) u y) := by
  funext y; ext n
  show atPoint u y (fun r => E7.e (incTriple n r)) = _
  rw [fb_inc]; rfl

theorem fb_phi1_zero (w : Alt 3) (a : Alt 3) : csymPhi1 w 0 a = 0 := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · show csymAlt4 ((fderiv ℝ (fun w' => csymTh w' a) w).comp 0) = 0
    simp
  · show csymVec1 (fun i => csymGc w
        (csymAlt4 ((fderiv ℝ (fun w' => csymS1 w' a) w).comp 0)) (csymAlt3 0) (csymTz w a) i) = 0
    simp only [ContinuousLinearMap.comp_zero, map_zero]
    unfold csymGc
    have h : ∀ i, csymGc w 0 0 (csymTz w a) i = 0 := by
      intro i
      unfold csymGc
      have h0 : (ContinuousAlternatingMap.curryLeft (0 : Alt 4)) (E7.e i) = 0 := by
        ext v; simp [ContinuousAlternatingMap.curryLeft_apply_apply]
      rw [h0, csym_inner3_zero_left]
      simp [csym_inner2_zero_right]
    exact (congrArg csymVec1 (funext h)).trans csymVec1_zero

theorem fb_symBDT_zero (a : Alt 3) : symBDT stdPhi 0 a = 0 := by
  have : symBDT stdPhi 0 a = csymSymBDT stdPhi 0 a := rfl
  rw [this, csym_symBDT_eq sb_isPos]
  exact fb_phi1_zero _ _

theorem fb_key {U : Set E7} (hU : IsOpen U) (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (hat : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) u p) U) {x : E7} (hx : x ∈ U) :
    dTComponents (M := E7) (fun _ => stdPhi) u x =
      ∑ j, symDT stdPhi j (fderiv ℝ (fun q : E7 => atPoint (k := 3) u q) x (EuclideanSpace.single j 1)) := by
  have h := dTComponents_first_order hU (fun _ : E7 => stdPhi) u
    (by exact contDiffOn_const) (fun p _ => sb_isPos) hat hx
  rw [h]
  have h0 : fderiv ℝ (fun q : E7 => atPoint (k := 3) (fun _ : E7 => stdPhi) q) x = 0 := by
    exact fderiv_const_apply _
  rw [h0]
  have := fb_symBDT_zero (atPoint (k := 3) u x)
  rw [show atPoint (k := 3) (fun _ : E7 => stdPhi) x = stdPhi from rfl, this, add_zero]

/-- Proof of `flat_bridge` (identical statement). -/
theorem fb_main (U : Set E7) (hU : IsOpen U) (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (hu : ContDiffOn ℝ 1 (coefOf u) U) :
    (∀ x ∈ U, atPoint (k := 4) (TauCeti.mextDeriv u) x = 0 ∧
      atPoint (k := 5) (TauCeti.mextDeriv
        (fun y => starφ stdPhi three_add_four (opSφ stdPhi (u y)))) x = 0 ∧
      ∀ Z, gaugeFun (fun _ => stdPhi) (fun y => opTφ stdPhi (u y)) x Z = 0) ↔
    ∀ x ∈ U, ∑ j, dTTable.opA (Pi.single j 1)
      (fderiv ℝ (coefOf u) x (EuclideanSpace.single j 1)) = 0 := by
  have hcf : coefOf u = fun y => sbCf (atPoint (k := 3) u y) := fb_coef u
  have hat : ContDiffOn ℝ 1 (fun p : E7 => atPoint (k := 3) u p) U := by
    have : (fun p : E7 => atPoint (k := 3) u p) = fun p => sbCf.symm (coefOf u p) := by
      funext p; rw [hcf]; simp
    rw [this]; exact sbCf.symm.contDiff.comp_contDiffOn hu
  have hder : ∀ (x : E7) (j : Fin 7), fderiv ℝ (coefOf u) x (EuclideanSpace.single j 1) =
      sbCf (fderiv ℝ (fun q : E7 => atPoint (k := 3) u q) x (EuclideanSpace.single j 1)) := by
    intro x j
    rw [hcf]
    have := sbCf.comp_fderiv (f := fun q : E7 => atPoint (k := 3) u q) (x := x)
    exact congrArg (fun L => L (EuclideanSpace.single j 1)) this
  have hrow : ∀ x ∈ U, sbCg (dTComponents (M := E7) (fun _ => stdPhi) u x) =
      ∑ j, dTTable.opA (Pi.single j 1) (fderiv ℝ (coefOf u) x (EuclideanSpace.single j 1)) := by
    intro x hx
    rw [fb_key hU u hat hx, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hder x j]
    have h := sb_symbol_coords j (sbCf (fderiv ℝ (fun q : E7 => atPoint (k := 3) u q) x (EuclideanSpace.single j 1)))
    rw [ContinuousLinearEquiv.symm_apply_apply] at h
    refine h.trans ?_
    have hM : (Matrix.of fun (m : Fin 63) (n : Fin 35) => ((dTSymbol j m n : ℚ) : ℝ)) =
        Matrix.of fun (m : Fin 63) (b : Fin 35) =>
          ∑ k, (Pi.single j (1:ℝ) : Fin 7 → ℝ) k * (dTTable.A k m b : ℝ) := by
      ext m b
      simp [dTTable, Pi.single_apply]
    rw [hM]
    rfl
  have hcomp : ∀ x, dTComponents (M := E7) (fun _ => stdPhi) u x = 0 ↔
      (atPoint (k := 4) (TauCeti.mextDeriv u) x = 0 ∧
      atPoint (k := 5) (TauCeti.mextDeriv
        (fun y => starφ stdPhi three_add_four (opSφ stdPhi (u y)))) x = 0 ∧
      ∀ Z, gaugeFun (fun _ => stdPhi) (fun y => opTφ stdPhi (u y)) x Z = 0) := by
    intro x
    have e2 : (fun y => (fderiv ℝ Theta stdPhi (u y) : Alt 4)) =
        fun y => starφ stdPhi three_add_four (opSφ stdPhi (u y)) := by
      funext y; exact fderiv_Theta_eq_star_opS sb_isPos _
    have hg : gaugeForm (fun _ : E7 => stdPhi) (fun y => opTφ stdPhi (u y)) x = 0 ↔
        ∀ Z, gaugeFun (fun _ => stdPhi) (fun y => opTφ stdPhi (u y)) x Z = 0 := by
      constructor
      · intro h Z
        have := csn_gaugeForm_apply (fun _ : E7 => stdPhi) (fun y => opTφ stdPhi (u y)) x (fun _ => Z)
        rw [h] at this
        exact this.symm
      · intro h
        exact ContinuousAlternatingMap.ext fun v =>
          ((csn_gaugeForm_apply _ _ x v).trans (h (v 0))).trans rfl
    unfold dTComponents
    simp only [Prod.mk_eq_zero]
    rw [e2]
    exact and_congr_right fun _ => and_congr_right fun _ => hg
  constructor
  · intro h x hx
    rw [← hrow x hx, (hcomp x).2 (h x hx), map_zero]
  · intro h x hx
    refine (hcomp x).1 ?_
    have := hrow x hx
    rw [h x hx] at this
    exact sbCg.injective (this.trans (map_zero sbCg).symm)

end FlatBridgeProof

/-- **Lemma (bridge, flat).** For the constant form `φ₀` on `ℝ⁷` (as a manifold modelled on itself)
and a 3-form `u`, `C¹` on an open set `U` (the blow-up limit is `C¹` only off `L`; only `u` near points of `U` enters), `IsKernelDT0` restricted to `U` is the table system of
`DTSymbolData.lean`: with `coef u p : Fin 35 → ℝ` the coefficients of `u p` on increasing triples,
`IsKernelDT0` holds on `U` iff `∑ⱼ A(eⱼ) ∂ⱼ(coef u) = 0` on `U` (`dTTable.opA`).
Proof: unfold `IsKernelDT0` for constant `φ` (frame = identity up to `G₂`, `starφ` = `∗₀`,
`opSφ = opS`, `opTφ = opT`, `codiff3 = -∗d∗`, `gaugeFun` with `dφ₀ = 0`); `mextDeriv` on the model
space is `extDeriv` (`chartReading_mextDeriv` with `Φ = id`); compare coefficient by coefficient with
the exact rational tables (they were computed from exactly these formulas) — a finite
check, `35 + 21 + 7` linear identities per direction `j`. -/
theorem flat_bridge (U : Set E7) (hU : IsOpen U) (u : TauCeti.RoughForm 𝓘₇ E7 ℝ 3)
    (hu : ContDiffOn ℝ 1 (coefOf u) U) :
    (∀ x ∈ U, atPoint (k := 4) (TauCeti.mextDeriv u) x = 0 ∧
      atPoint (k := 5) (TauCeti.mextDeriv
        (fun y => starφ stdPhi three_add_four (opSφ stdPhi (u y)))) x = 0 ∧
      ∀ Z, gaugeFun (fun _ => stdPhi) (fun y => opTφ stdPhi (u y)) x Z = 0) ↔
    ∀ x ∈ U, ∑ j, dTTable.opA (Pi.single j 1)
      (fderiv ℝ (coefOf u) x (EuclideanSpace.single j 1)) = 0 :=
  fb_main U hU u hu

section CoreBridgeAux

open ContinuousAlternatingMap

/-- Helper for `core_bridge`. -/
theorem e37_chart_symm (z : E7) :
    ((e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7)).toOpenPartialHomeomorph _).symm z = e37.symm z := by
  have h := Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv (h := (e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7))) (x := e37.symm z)
  simpa using h

/-- Helper for `core_bridge`. -/
theorem wedge3_apply (a b c : E7 [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 3 → E7) :
    (wedge (wedge a b) c : Alt 3) v = a ![v 0] * (b ![v 1] * c ![v 2] - b ![v 2] * c ![v 1])
      - a ![v 1] * (b ![v 0] * c ![v 2] - b ![v 2] * c ![v 0])
      + a ![v 2] * (b ![v 0] * c ![v 1] - b ![v 1] * c ![v 0]) := by
  have h := curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (wedge a b) c (v 0) (fun i : Fin 2 => v i.succ)
  simp at h
  have h3 : ∀ (φ ψ : E7 [⋀^Fin 1]→L[ℝ] ℝ) (w : Fin 2 → E7),
      pairedWedge (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ).continuous₂ φ ψ w
        = φ ![w 0] * ψ ![w 1] - φ ![w 1] * ψ ![w 0] := by
    intro φ ψ w
    have := wedge_apply_one_one φ ψ (w 0) (w 1)
    rw [wedge_def] at this
    convert this using 2
    ext i; fin_cases i <;> rfl
  rw [h3] at h
  have hv : (Matrix.vecCons (v 0) fun i : Fin 2 => v i.succ) = v := by
    ext i; fin_cases i <;> rfl
  have h2 : ∀ w, ((wedge a b).curryLeft (v 0)) ![w] = a ![v 0] * b ![w] - a ![w] * b ![v 0] := by
    intro w
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    have := wedge_apply_one_one a b (v 0) w
    convert this using 2
  have h4 := wedge_apply_one_one a b (v 1) (v 2)
  rw [hv] at h
  rw [wedge_def (wedge a b) c, h]
  have h5 : ((wedge a b) fun i : Fin 2 => v i.succ) = a ![v 1] * b ![v 2] - a ![v 2] * b ![v 1] := by
    rw [← h4]; congr 1; ext i; fin_cases i <;> rfl
  rw [h5, h2, h2]
  simp [Fin.succ_zero_eq_one]
  ring

/-- Helper for `core_bridge`. -/
theorem mfderiv_coordFn (Y : CoreY) (q : E3 × Y.ah.Y) (i : Fin 3) (u : E7) :
    mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : E3 × Y.ah.Y => q.1 i) q u = (e37.symm u).1 i := by
  have hc : ContinuousAt (fun q : E3 × Y.ah.Y => q.1 i) q := by fun_prop
  have h : HasMFDerivAt 𝓘₇ 𝓘(ℝ, ℝ) (fun q : E3 × Y.ah.Y => q.1 i) q
      ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4))) := by
    refine ⟨hc, ?_⟩
    have hw : writtenInExtChartAt 𝓘₇ 𝓘(ℝ, ℝ) q (fun q : E3 × Y.ah.Y => q.1 i) =
        fun z => (e37.symm z).1 i := by
      funext z
      simp only [writtenInExtChartAt, Function.comp]
      have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
      erw [e37_chart_symm]
      rfl
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ, hw]
    exact ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp ((ContinuousLinearMap.fst ℝ E3 E4).comp
      (e37.symm : E7 →L[ℝ] E3 × E4))).hasFDerivAt
  rw [h.mfderiv]
  rfl

/-- Helper for `core_bridge`. -/
theorem mfderiv_sndCore (Y : CoreY) (q : E3 × Y.ah.Y) (u : E7) :
    mfderiv 𝓘₇ 𝓘(ℝ, E4) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) q u = (e37.symm u).2 := by
  have hc : ContinuousAt (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) q := by fun_prop
  have h : HasMFDerivAt 𝓘₇ 𝓘(ℝ, E4) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) q
      ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) := by
    refine ⟨hc, ?_⟩
    have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) q
    have hw : ∀ z : E7, writtenInExtChartAt 𝓘₇ 𝓘(ℝ, E4) q (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) z =
        extChartAt 𝓘(ℝ, E4) q.2 ((chartAt E4 q.2).symm (e37.symm z).2) := by
      intro z
      simp only [writtenInExtChartAt, Function.comp]
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
      erw [e37_chart_symm]
      rfl
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have hq0 : extChartAt 𝓘₇ q q = e37 (q.1, chartAt E4 q.2 q.2) := by
      rw [hq]
      simp [chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
    have hg : HasFDerivAt (fun z : E7 => (e37.symm z).2)
        ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)) (extChartAt 𝓘₇ q q) :=
      ((ContinuousLinearMap.snd ℝ E3 E4).comp (e37.symm : E7 →L[ℝ] E3 × E4)).hasFDerivAt
    have hopen : IsOpen {z : E7 | (e37.symm z).2 ∈ (chartAt E4 q.2).target} :=
      (chartAt E4 q.2).open_target.preimage (by fun_prop)
    have hmem : extChartAt 𝓘₇ q q ∈ {z : E7 | (e37.symm z).2 ∈ (chartAt E4 q.2).target} := by
      simp only [mem_ofPred_eq, hq0, ContinuousLinearEquiv.symm_apply_apply]
      exact (chartAt E4 q.2).map_source (mem_chart_source E4 q.2)
    refine (hg.congr_of_eventuallyEq ?_)
    filter_upwards [hopen.mem_nhds hmem] with z hz
    rw [hw z]
    simp [extChartAt]
    exact (chartAt E4 q.2).right_inv hz
  rw [h.mfderiv]
  rfl

/-- Helper for `core_bridge`. -/
theorem mfderiv_coreChart (Y : CoreY) (m : CoreModel Y.ah) (y : Y.ah.Y) (p w : E7) :
    mfderiv 𝓘₇ 𝓘₇ (fun q : E7 => ((tProj q : E3), m.chartY y (wProj q))) p w =
      e37 (tProj w, (show E4 →L[ℝ] E4 from mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p)) (wProj w)) := by
  set M : E4 →L[ℝ] E4 := mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p) with hM
  set Φ : E7 → E3 × Y.ah.Y := fun q : E7 => ((tProj q : E3), m.chartY y (wProj q)) with hΦ
  have hsm : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p) :=
    ((m.chartY_smooth y).mdifferentiableAt (by simp))
  have hcont : ContinuousAt Φ p := by
    have h1 : Continuous (m.chartY y) := (m.chartY_smooth y).continuous
    have : Continuous Φ := by
      refine Continuous.prodMk tProj.continuous (h1.comp wProj.continuous)
    exact this.continuousAt
  have hMd : HasFDerivAt (fun v : E4 => chartAt E4 (m.chartY y (wProj p)) (m.chartY y v)) M (wProj p) := by
    have h := hsm.hasMFDerivAt
    obtain ⟨-, h2⟩ := h
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at h2
    have h3 : (↑(chartAt E4 (m.chartY y (wProj p))) ∘ m.chartY y) = (fun v : E4 => chartAt E4 (m.chartY y (wProj p)) (m.chartY y v)) := rfl
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, extChartAt, PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id, id_eq] at h2
    exact h2
  have hq := extChartAt_comp (I := 𝓘₇) (H' := ModelProd E3 E4) (M' := E3 × Y.ah.Y) (H := E7) (Φ p)
  have hw : ∀ z : E7, writtenInExtChartAt 𝓘₇ 𝓘₇ p Φ z =
      e37 (tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z))) := by
    intro z
    simp only [writtenInExtChartAt, Function.comp]
    rw [hq]
    simp [hΦ, chartedSpace_E34, Topology.IsOpenEmbedding.singletonChartedSpace, extChartAt_model_space_eq_id]
  let L : E7 →L[ℝ] E7 := (e37 : E3 × E4 →L[ℝ] E7).comp (tProj.prod (M.comp wProj))
  have hL : HasFDerivAt (fun z : E7 => e37 (tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z)))) L p := by
    have h1 : HasFDerivAt (fun z : E7 => (tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z))))
        (tProj.prod (M.comp wProj)) p :=
      tProj.hasFDerivAt.prodMk (hMd.comp p wProj.hasFDerivAt)
    exact (e37 : E3 × E4 →L[ℝ] E7).hasFDerivAt.comp p h1
  have hmf : HasMFDerivAt 𝓘₇ 𝓘₇ Φ p L := by
    refine ⟨hcont, ?_⟩
    rw [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ]
    have : writtenInExtChartAt 𝓘₇ 𝓘₇ p Φ = fun z : E7 => e37 (tProj z, chartAt E4 (m.chartY y (wProj p)) (m.chartY y (wProj z))) := funext hw
    rw [this]
    exact hL
  rw [hmf.mfderiv]
  rfl


/-- Helper for `core_bridge`. -/
theorem tProj_apply' (w : E7) (i : Fin 3) : (tProj w) i = E7.coord (![1, 2, 3] i) w := by
  simp [tProj]

/-- Helper for `core_bridge`. -/
theorem elemForm_one' (c : Fin 7) (v : Fin 1 → E7) : elemForm (k := 1) ![c] v = E7.coord c (v 0) := by
  simp [elemForm, coordTuple, Matrix.det_unique]

/-- **Lemma (bridge, core).** The core reading of `CoreModel` with scale `κ` is the reading of
`φ_N` of `CoreLiouville.lean` (with `Wᵢ` replaced by `κ²Wᵢ`) in the chart
`p ↦ (tProj p, chartY y (wProj p))` of `E3 × Y`; equivalently, after the dilation by `κ⁻¹` of the
`ℝ³` factor and the global rescaling `φ ↦ κ⁻³φ`, it is the reading of `φ_N` itself. So limits on
core models are `𝒟_{𝖳,0}`-solutions for `phiN` (after rescaling), to which `prop_core` applies
(the decay hypothesis is invariant under the rescaling up to constants depending on `κ₀`).
Stated as: the two readings agree at every `p` (index conventions of `Models/Hypotheses.lean`:
`ℝ³ ↔ e¹,e²,e³`, `Y ↔ e⁰,e⁴,e⁵,e⁶`), for `κ = 1`. -/
theorem core_bridge (Y : CoreY) (m : CoreModel Y.ah) (hm : m.κ = 1) (y : Y.ah.Y) (p : E7) :
    coreReading m y p = chartReading (fun q : E7 => ((tProj q : E3), m.chartY y (wProj q)))
      (phiN Y) p := by
  set Φ : E7 → E3 × Y.ah.Y := fun q : E7 => ((tProj q : E3), m.chartY y (wProj q)) with hΦ
  set M : E4 →L[ℝ] E4 := mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (m.chartY y) (wProj p) with hM
  have hD : ∀ w, mfderiv 𝓘₇ 𝓘₇ Φ p w = e37 (tProj w, M (wProj w)) := fun w => mfderiv_coreChart Y m y p w
  have hΦp : Φ p = (tProj p, m.chartY y (wProj p)) := rfl
  -- the three `dx` forms
  have P1 : ∀ i : Fin 3, (atPoint (dxN Y i) (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) =
      elemForm (k := 1) ![![1, 2, 3] i] := by
    intro i
    ext v
    have hv : (fun j : Fin 1 => mfderiv 𝓘₇ 𝓘₇ Φ p (v j)) = ![mfderiv 𝓘₇ 𝓘₇ Φ p (v 0)] := by
      funext j; fin_cases j; rfl
    show TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction (F := ℝ) 𝓘₇ (fun q : E3 × Y.ah.Y => q.1 i)) (Φ p)
      (fun j => mfderiv 𝓘₇ 𝓘₇ Φ p (v j)) = _
    rw [hv, TauCeti.mextDeriv_ofFunction_apply]
    have h1 : ∀ w : E7, mfderiv 𝓘₇ 𝓘(ℝ, ℝ) (fun q : E3 × Y.ah.Y => q.1 i) (Φ p)
        (mfderiv 𝓘₇ 𝓘₇ Φ p w) = tProj w i := by
      intro w
      refine (mfderiv_coordFn Y (Φ p) i (mfderiv 𝓘₇ 𝓘₇ Φ p w)).trans ?_
      erw [hD w]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    refine (h1 (v 0)).trans ?_
    exact (tProj_apply' (v 0) i).trans (elemForm_one' _ v).symm
  have P2 : ∀ i : Fin 3, (atPoint (WN Y i) (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p) =
      ((Y.ah.W i).val (m.chartY y (wProj p))).compContinuousLinearMap (M.comp wProj) := by
    intro i
    ext v
    have h2 : ∀ w : E7, mfderiv 𝓘₇ 𝓘(ℝ, E4) (Prod.snd : E3 × Y.ah.Y → Y.ah.Y) (Φ p)
        (mfderiv 𝓘₇ 𝓘₇ Φ p w) = M (wProj w) := by
      intro w
      refine (mfderiv_sndCore Y (Φ p) (mfderiv 𝓘₇ 𝓘₇ Φ p w)).trans ?_
      erw [hD w]
      rw [ContinuousLinearEquiv.symm_apply_apply]
    show TauCeti.mpullback 𝓘₇ 𝓘(ℝ, E4) Prod.snd (Y.ah.W i).val (Φ p)
      (fun j => mfderiv 𝓘₇ 𝓘₇ Φ p (v j)) = ((Y.ah.W i).val (m.chartY y (wProj p)))
      (fun j => M (wProj (v j)))
    rw [TauCeti.mpullback_apply]
    congr 1
    funext j
    exact h2 (v j)
  have P3 : elemForm ![1, 2, 3] = (wedge (wedge (elemForm (k := 1) ![1]) (elemForm (k := 1) ![2]))
      (elemForm (k := 1) ![3]) : Alt 3) := by
    ext v
    rw [wedge3_apply, elemForm_apply3]
    simp only [elemForm_one', Matrix.cons_val_zero]
    ring
  set D : E7 →L[ℝ] E7 := mfderiv 𝓘₇ 𝓘₇ Φ p with hDdef
  have Pw : ∀ (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (b : E7 [⋀^Fin 2]→L[ℝ] ℝ),
      (wedge a b : Alt 3).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have Pw2 : ∀ (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (b : E7 [⋀^Fin 1]→L[ℝ] ℝ),
      (wedge a b : E7 [⋀^Fin 2]→L[ℝ] ℝ).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have hphi : phiN Y (Φ p) = (wedge (wedge (atPoint (dxN Y 0) (Φ p)) (atPoint (dxN Y 1) (Φ p)))
      (atPoint (dxN Y 2) (Φ p)) : Alt 3) +
      ∑ i, (wedge (atPoint (dxN Y i) (Φ p)) (atPoint (WN Y i) (Φ p)) : Alt 3) := rfl
  have hcr : chartReading Φ (phiN Y) p = (phiN Y (Φ p)).compContinuousLinearMap D := rfl
  have Pg : ∀ {k l : ℕ} (a : E7 [⋀^Fin k]→L[ℝ] ℝ) (b : E7 [⋀^Fin l]→L[ℝ] ℝ),
      (wedge a b).compContinuousLinearMap D =
        wedge (a.compContinuousLinearMap D) (b.compContinuousLinearMap D) :=
    fun a b => (wedge_compContinuousLinearMap D a b).symm
  have hadd : ∀ (a b : Alt 3), (a + b).compContinuousLinearMap D =
      a.compContinuousLinearMap D + b.compContinuousLinearMap D :=
    fun a b => map_add (ContinuousAlternatingMap.compContinuousLinearMapₗ D) a b
  have hsum : ∀ (f : Fin 3 → Alt 3), (∑ i, f i).compContinuousLinearMap D =
      ∑ i, (f i).compContinuousLinearMap D :=
    fun f => map_sum (ContinuousAlternatingMap.compContinuousLinearMapₗ D) f _
  have e0 : (atPoint (dxN Y 0) (Φ p)).compContinuousLinearMap D = elemForm (k := 1) ![1] := P1 0
  have e1 : (atPoint (dxN Y 1) (Φ p)).compContinuousLinearMap D = elemForm (k := 1) ![2] := P1 1
  have e2 : (atPoint (dxN Y 2) (Φ p)).compContinuousLinearMap D = elemForm (k := 1) ![3] := P1 2
  rw [hcr, hphi]
  erw [hadd, hsum]
  unfold coreReading
  rw [hm]
  congr 1
  · rw [Pg, Pg, e0, e1, e2, ← P3]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pg]
    erw [P1 i, P2 i]
    simp
    rfl

end CoreBridgeAux

/-- **The threshold form implies L4's `HModelsApprox`.** For member `i` choose a threshold
`tᵢ ∈ (0,1]` with `S tᵢ ≥ R i` and `η tᵢ ≤ 1/(i+1)`; then all three alternatives give models of
error `ε i + η tᵢ → 0` at size `R i`. -/
theorem ModelAmendments.toHModelsApprox {D : ℕ → G2Datum} {α : ℝ≥0} {AH : AtiyahHitchinData}
    {κ : ∀ i, Fin 7 → TauCeti.RoughForm 𝓘₇ (D i).M ℝ 3} {kb : Fin 7 → Alt 3} {K : ℝ → ℝ}
    {G : HGeometry D α} (H : ModelAmendments D α AH κ kb K G) : HModelsApprox D α AH κ kb K := by
  have hex : ∀ i : ℕ, ∃ t ∈ Ioc (0 : ℝ) 1, H.R i ≤ H.S t ∧ H.η t ≤ 1 / ((i : ℝ) + 1) := by
    intro i
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), H.R i ≤ H.S t := H.hS.eventually (eventually_ge_atTop _)
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), H.η t < 1 / ((i : ℝ) + 1) :=
      H.hη.eventually (gt_mem_nhds (by positivity))
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((h1.and h2).and h3).exists
    exact ⟨t, ht3, ht1, ht2.le⟩
  choose t ht hRS hηt using hex
  refine ⟨H.R, fun i => H.ε i + H.η (t i), H.hR, ?_, fun i x => ?_⟩
  · have h0 : Tendsto (fun i => H.η (t i)) atTop (𝓝 0) :=
      squeeze_zero (fun i => H.η_nonneg _) hηt tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using H.hε.add h0
  · rcases H.model (t i) (ht i) i x with hc | hf | hf
    · obtain ⟨m, Ψ, y₀, -, -, hch, -⟩ := hc
      exact Or.inr ⟨m, (hch.mono (le_add_of_nonneg_right (H.η_nonneg _))).toCoreApprox⟩
    · obtain ⟨m, Ψ, -, hch, -⟩ := hf
      exact Or.inl ⟨m, (hch.mono (le_add_of_nonneg_right (H.η_nonneg _))).toFlatApprox⟩
    · obtain ⟨m, Ψ, -, hch, -⟩ := hf
      rw [min_eq_left (hRS i)] at hch
      exact Or.inl ⟨m, hch.toFlatApprox⟩

end Existence
end EinsteinSmallDiameter
