import EinsteinSmallDiameter.Approx.AtlasCptAux4
import EinsteinSmallDiameter.Approx.Phi1RefReadingCpt

/-!
# Core compact pieces: the raw chart of a piece

`coreCptRaw` and `coreCptPsi_eq_raw` (the raw chart of a piece, before `toCoreCover` and `coreMap`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The raw (unsquashed in the chart vector) core compact chart of a piece at the parameter `q`:
`v ↦ (ñ₀ · nScale(s̃ v₀₃), cptChartY(z̃₀ + (s̃/g_s) v₃₇))`, with `E3 × Y` as target (before `toCoreCover`, `coreMap`). -/
noncomputable def coreCptRaw (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) (v : E7) : E3 × I.AH.Y :=
  (nMul (B.nc + sqBall B.δn (q03 q)) (nScale I.P (sqIcc B.s₁ B.s₂ (q 7)) (v03 v)),
    cptChartY I B (sqBall B.δz (q37 q) + (sqIcc B.s₁ B.s₂ (q 7) / I.P.gs) • v37 v))

theorem coreCptPsi_eq_raw (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) (q : E8) (v : E7) :
    coreCptPsi I c₀ B q v = coreMap I B.F (toCoreCover I B.d (coreCptRaw I B q (sqBall c₀ v))) := rfl

/- The reading bounds for the raw chart are proved in
`AtlasCpt16.acpt_refPhi_isometry'` (constant `36 A₀`) and `AtlasCpt17.acpt_piece_refPhi'` (chart `gChart`, same `n₀` in `rawChart`
and `chartT`). -/

end Approx
end EinsteinSmallDiameter
