import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.DiracSchauder

/-!
# Definitions for the scaled local estimate: `gaugeForm`, `dThetaPrime`, `gaugeT`, `weightedNormOn`

The estimate: `‖η‖_{C^{1,α}_δ} ≤ C(‖Pη‖_{C^{0,α}_{δ;1}} + ‖dΘ'η‖_{C^{0,α}_{δ;1}} +
‖𝔤*η‖_{C^{0,α}_{δ;1}} + ‖η‖_{C^0_δ})`, with `C = C(α, c₀, C₀)`, for `|τ₀|L_b ≤ 1`, `δ ∈ [-1,0]`.

Modification: the left side is measured with the Hölder norm on the
HALF chart ball `B_{c₀/2}` (`weightedNormOn (c₀/2)`). In this form the estimate needs only the
interior estimate inside each chart (no path lifting, no ball-containment clause in the bounded-geometry assumption). The
comparison of the half-ball norm with the full-ball norm `ScaleAtlas.weightedNorm` is the
separate covering/path-lifting step (needs that clause); the lemma on passing to the limit only ever uses the
half-ball norm on compact subsets, so the comparison may never be needed.

Lemma `lem_localscaled` lives in `LocalScaled.lean` (it needs `LocalScaledParts.lean`, which
imports this file).
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The 1-form `Z ↦ (𝔤*_φζ)(Z)`, assembled from its values on the basis (linearity in `Z` makes
this equal to `gaugeFun` on every `Z`). -/
noncomputable def gaugeForm {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (φ ζ : TauCeti.RoughForm 𝓘₇ M ℝ 3) : TauCeti.RoughForm 𝓘₇ M ℝ 1 :=
  fun x => ∑ i, gaugeFun φ ζ x (E7.e i) •
    ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (E7.coord i)

namespace G2Datum

variable (D : G2Datum)

/-- `d(Θ'_φη)`, the second component of `𝒟_φ`. -/
noncomputable def dThetaPrime (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 5 :=
  TauCeti.mextDeriv (fun x => (fderiv ℝ Theta (D.φ x) (η x) : Alt 4))

/-- The gauge component of `𝒟_{𝖳,φ}`: the 1-form `𝔤*_φ(𝖳_φη)`. -/
noncomputable def gaugeT (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) : TauCeti.RoughForm 𝓘₇ D.M ℝ 1 :=
  gaugeForm D.φ (fun y => opTφ (D.φ y) (η y))

end G2Datum

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0}

/-- The weighted norm of `ScaleAtlas.weightedNorm`, with the chart ball `B_{c₀}` replaced by `B_s`. -/
noncomputable def weightedNormOn (A : ScaleAtlas D c₀ C₀ α) (s : ℝ) {k : ℕ} (j : ℕ) (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) : ℝ≥0∞ :=
  ⨆ x, ENNReal.ofReal ((D.w δ x)⁻¹ * D.ρ x ^ m) *
    holderENormOn j α (ball 0 s) (fun p => (D.ρ x)⁻¹ ^ k • chartReading (A.chart x) u p)

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
