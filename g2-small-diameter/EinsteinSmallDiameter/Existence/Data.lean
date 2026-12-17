import EinsteinSmallDiameter.Existence.Pointwise
import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The data of the abstract existence theorem

One member of the sequence ("a datum"): a closed
connected 7-manifold `M`, a smooth positive 3-form `φ`, a constant `τ₀ ≠ 0`, lengths
`g_s < L_T < L_b`, a continuous radius function `r ≥ 0`; derived: `ρ = min{max{r, g_s}, L_b}` and
the weight `w_δ = (ρ / L_b)^δ`.

The weighted norms are defined *through charts only*: a tensor is pulled back by
the charts `Φ_x : B_{c₀}(0) ⊂ ℝ⁷ → M` of the bounded-geometry assumption, rescaled, and measured with the ordinary
Euclidean `C^{k,α}` norm on the ball. No Hölder space of sections of a bundle is needed.

Conventions: `ℝ≥0∞`-valued norms (so that "finite" is part of a statement, never a junk value).
-/

open scoped ContDiff Manifold NNReal ENNReal
open Bundle Metric

namespace EinsteinSmallDiameter
namespace Existence

/-- The model with corners of all manifolds here: `ℝ⁷` itself, no boundary. -/
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- A closed connected smooth 7-manifold (no metric). -/
structure SevenManifold where
  /-- The underlying type. -/
  M : Type
  [top : TopologicalSpace M]
  [charted : ChartedSpace E7 M]
  [isManifold : IsManifold 𝓘₇ ∞ M]
  [t2 : T2Space M]
  [compact : CompactSpace M]
  [connected : ConnectedSpace M]

attribute [instance] SevenManifold.top SevenManifold.charted SevenManifold.isManifold
  SevenManifold.t2 SevenManifold.compact SevenManifold.connected

/-- One datum of the sequence: manifold, smooth positive
3-form `φ`, nonzero constant `τ₀`, lengths `g_s < L_T < L_b`, continuous `r ≥ 0`. -/
structure G2Datum extends SevenManifold where
  /-- The `G₂`-structure `φ`. -/
  φ : TauCeti.RoughForm 𝓘₇ M ℝ 3
  smooth : TauCeti.IsSmoothForm 𝓘₇ ∞ φ
  positive : ∀ x, IsPositive (φ x)
  /-- The constant `τ₀` of the equation `dφ = τ₀ ∗φ`. -/
  τ₀ : ℝ
  τ₀_ne : τ₀ ≠ 0
  gs : ℝ
  LT : ℝ
  Lb : ℝ
  gs_pos : 0 < gs
  gs_lt : gs < LT
  LT_lt : LT < Lb
  /-- The radius function (not required to be a distance). -/
  r : M → ℝ
  r_cont : Continuous r
  r_nonneg : ∀ x, 0 ≤ r x

/-- The value at `x` of a rough `k`-form, seen as an element of `Λᵏ(ℝ⁷)*` (the tangent space of a
manifold modelled on `𝓘(ℝ, E7)` is `E7` by definition; this is the identity map). -/
def atPoint {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (x : M) : Alt k := u x

namespace G2Datum

variable (D : G2Datum)

/-- `ρ = min{max{r, g_s}, L_b}`. -/
noncomputable def ρ (x : D.M) : ℝ := min (max (D.r x) D.gs) D.Lb

/-- The weight `w_δ = (ρ / L_b)^δ`. -/
noncomputable def w (δ : ℝ) (x : D.M) : ℝ := (D.ρ x / D.Lb) ^ δ

/-- The torsion `T₁(φ) = dφ - τ₀ Θ(φ)`, with `d` the
exterior derivative of Tau Ceti and `Θ` pointwise. -/
noncomputable def T₁ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4 :=
  fun x => atPoint (k := 4) (TauCeti.mextDeriv D.φ) x - D.τ₀ • Theta (D.φ x)

end G2Datum

/-- The `C^{k,α}` norm of a map `f : ℝ⁷ → F` on a set `s` (intended: an open ball), valued in
`ℝ≥0∞`: `∑_{j ≤ k} sup_s ‖D^j f‖ + [D^k f]_{α; s}`, the Hölder seminorm taken over all pairs of
points of `s`. Meaningful when `f` is `C^k` on a
neighbourhood of `s`. -/
noncomputable def holderENormOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (α : ℝ≥0) (s : Set E7) (f : E7 → F) : ℝ≥0∞ :=
  (∑ j ∈ Finset.range (k + 1), ⨆ x ∈ s, ‖iteratedFDeriv ℝ j f x‖ₑ) +
    eHolderNorm α (s.domRestrict (iteratedFDeriv ℝ k f))

/-- The reading of a `k`-form `u` on `M` in a map `Φ : ℝ⁷ → M`: the pull-back
`(Φ^*u)_p = u_{Φ p} ∘ (DΦ_p)^{⊗k}`, as a map `ℝ⁷ → Λᵏ(ℝ⁷)*`. -/
noncomputable def chartReading {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ}
    (Φ : E7 → M) (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (p : E7) : Alt k :=
  (u (Φ p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ p)

/-- The bounded-geometry atlas at scale `ρ` of the bounded-geometry assumption, with constants `c₀ ∈ (0,1)`, `C₀`, exponent `α`:
for every `x` a smooth map `Φ_x : ℝ⁷ → M` with `Φ_x(0) = x`, a local diffeomorphism on
`B = B_{c₀}(0)`, such that (1) `‖ρ(x)^{-3} Φ_x^*φ‖_{C^{2,α}(B)} ≤ C₀`; (2) the metric of
`ρ(x)^{-3}Φ_x^*φ` is between `C₀⁻¹ g_eucl` and `C₀ g_eucl` on `B`; (3) `ρ(x)/2 ≤ ρ ≤ 2ρ(x)` on
`Φ_x(B)`.

Conventions: (a) `Φ_x` is required to be smooth on all of `ℝ⁷` (only its
restriction to `B` matters; any chart can be cut off outside `B`); (b) the clause
"`Φ_x(B)` contains the `g`-ball of radius `c₀ρ(x)/C₀`" is not included because the distance of
`g_φ` is not available here; it is used only in the covering step of the scaled local estimate
and is not part of this structure. -/
structure ScaleAtlas (D : G2Datum) (c₀ C₀ : ℝ) (α : ℝ≥0) where
  /-- The chart `Φ_x`. -/
  chart : D.M → E7 → D.M
  smooth : ∀ x, ContMDiff 𝓘₇ 𝓘₇ ∞ (chart x)
  chart_zero : ∀ x, chart x 0 = x
  /-- Local diffeomorphism on the ball: the differential is invertible there. -/
  isInvertible : ∀ x, ∀ p ∈ ball (0 : E7) c₀, (mfderiv 𝓘₇ 𝓘₇ (chart x) p).IsInvertible
  /-- `‖ρ(x)^{-3} Φ_x^*φ‖_{C^{2,α}(B)} ≤ C₀`. -/
  form_bound : ∀ x, holderENormOn 2 α (ball 0 c₀)
    (fun p => (D.ρ x)⁻¹ ^ 3 • chartReading (chart x) D.φ p) ≤ ENNReal.ofReal C₀
  /-- `C₀⁻¹ |v|² ≤ g_{φ_x}(v,v) ≤ C₀ |v|²` on `B`, with `g_ω(v,v) = |A v|²`, `ω = A^*φ₀`. -/
  metric_equiv : ∀ x, ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7,
    C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading (chart x) D.φ p) v‖ ^ 2 ∧
    ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading (chart x) D.φ p) v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2
  /-- `ρ(x)/2 ≤ ρ ≤ 2ρ(x)` on `Φ_x(B)`. -/
  rho_compare : ∀ x, ∀ p ∈ ball (0 : E7) c₀,
    D.ρ x / 2 ≤ D.ρ (chart x p) ∧ D.ρ (chart x p) ≤ 2 * D.ρ x

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0}

/-- The weighted norm `‖u‖_{C^{j,α}_{δ;m}}` of a `k`-form `u`:
`sup_x w_δ(x)⁻¹ ρ(x)^m ‖ρ(x)^{-k} Φ_x^* u‖_{C^{j,α}(B)}`. For `j = 0` the Hölder seminorm of
order `0` is included; the norm `C^0_δ` is `weightedSupNorm` below. -/
noncomputable def weightedNorm (A : ScaleAtlas D c₀ C₀ α) {k : ℕ} (j : ℕ) (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) *
    holderENormOn j α (ball 0 c₀) (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)

/-- The weighted sup norm `‖u‖_{C^0_δ} = sup_x w_δ(x)⁻¹ |u(x)|_{g_φ}`. It is
chart-free: `formNorm` measures `u(x)` in the metric of `φ(x)`. -/
noncomputable def weightedSupNorm (D : G2Datum) {k : ℕ} (δ : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal ((D.w δ x)⁻¹ * formNorm (D.φ x) (u x))

end ScaleAtlas

/-- The scales assumption for a sequence of data:
`g_s/L_T → 0`, `L_T/L_b → 0`, `|τ₀| L_b → 0`. -/
structure HScales (D : ℕ → G2Datum) : Prop where
  gs_LT : Filter.Tendsto (fun i => (D i).gs / (D i).LT) Filter.atTop (nhds 0)
  LT_Lb : Filter.Tendsto (fun i => (D i).LT / (D i).Lb) Filter.atTop (nhds 0)
  τ₀_Lb : Filter.Tendsto (fun i => |(D i).τ₀| * (D i).Lb) Filter.atTop (nhds 0)

/-- The bounded-geometry assumption for a sequence: constants `c₀ ∈ (0,1)`, `C₀`,
independent of the index, and a scale atlas for every member. -/
structure HGeometry (D : ℕ → G2Datum) (α : ℝ≥0) where
  c₀ : ℝ
  C₀ : ℝ
  c₀_pos : 0 < c₀
  c₀_lt_one : c₀ < 1
  atlas : ∀ i, ScaleAtlas (D i) c₀ C₀ α

/-- The torsion assumption together with the quantitative hypothesis of the conditional existence theorem
for a fixed weight `δ ∈ (-1,0)`: there is `ε₂ i → 0` with
`‖T₁(φ_i)‖_{C^{1,α}_0} ≤ ε₂ i · |τ₀|` and `ε₂ i · (L_b/g_s)^{|δ|} → 0`. -/
structure HTorsion (D : ℕ → G2Datum) (α : ℝ≥0) (G : HGeometry D α) (δ : ℝ) : Prop where
  ε₂ : ∃ e : ℕ → ℝ, Filter.Tendsto e Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun i => e i * ((D i).Lb / (D i).gs) ^ |δ|) Filter.atTop (nhds 0) ∧
    ∀ i, (G.atlas i).weightedNorm 1 0 0 (D i).T₁ ≤ ENNReal.ofReal (e i * |(D i).τ₀|)

/-- The conclusion of the existence part, in the form used downstream: a *smooth* 3-form `η` such that `φ + η` is positive, nearly parallel with the
constant `τ₀` (`d(φ+η) = τ₀ Θ(φ+η)`), and `|η|_{g_φ} ≤ ε` everywhere. -/
def IsNearlyParallelCorrection (D : G2Datum) (ε : ℝ) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    Prop :=
  TauCeti.IsSmoothForm 𝓘₇ ∞ η ∧ (∀ x, IsPositive (D.φ x + η x)) ∧
    (∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + η y)) x =
      D.τ₀ • Theta (D.φ x + η x)) ∧
    ∀ x, formNorm (D.φ x) (η x) ≤ ε

end Existence
end EinsteinSmallDiameter
