import EinsteinSmallDiameter.AHBuild.Metric
import TauCeti.Geometry.Manifold.Riemannian.Distance
import EinsteinSmallDiameter.AHBuild.SpaceS1Aux1
import EinsteinSmallDiameter.AHBuild.SpaceS2Aux3
import EinsteinSmallDiameter.AHBuild.PrincipalE4

/-!
# L7, block S: connectedness, the Riemannian distance, completeness

The metric space structure of `AHY` is Tau Ceti's `TauCeti.MetricSpace.ofRiemannianMetric` (the
Riemannian distance; finite because `AHY` is connected, topology defeq to the manifold topology), and
`IsRiemannianManifold` is Tau Ceti's instance for it. Lemmas: S1 `connectedSpace`, S2 `completeSpace`
(the latter stated with the Riemannian metric space structure installed).
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild

/-- **Lemma S1.** `AHY` is connected. Route: the principal set `{μ > 0}` is the image of the connected set
`{z ∈ ℂ² : |z|² > π}` under `paramE4` (block P, `paramE4_mem`, continuity) and it is dense (lemma
P-dense); a space with a dense connected subset is connected (`IsPreconnected.closure`,
`Dense.closure_eq`). Nonempty: the base point (block F). -/
instance connectedSpace : ConnectedSpace AHY := by
  exact SpaceS1Aux1.connectedSpace_AHY PrincipalE4.hcont PrincipalE4.hsurj PrincipalE4.hdense

/-- The metric space structure of `AHY`: the Riemannian distance of `ahMetric`. -/
noncomputable instance metricSpace : MetricSpace AHY :=
  TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E4) AHY

/-- The distance of `AHY` is the Riemannian distance (Tau Ceti's instance for `ofRiemannianMetric`). -/
instance isRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, E4) AHY := inferInstance

/-- **S2.** `AHY` is complete. Route: the function `f = χ ∘ r` (`χ` smooth, `χ = const`
on `[π, 4]`, `χ(t) = t` for `t ≥ 5`) is `C^∞` on `AHY` (constant near the bolt) and satisfies
`‖df‖ ≤ L` (on principal points `|df(v)| ≤ χ'(t)(t/b)|v|_g` from `metric_eq`, and `b²/t² ≥ 1 − π/4` for
`t ≥ 4`, test (8)); so `f` is `L`-Lipschitz (`TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le`);
closed balls lie in sublevel sets `{r ≤ R}`, which are compact (lemma F-r-proper); hence
`ProperSpace.of_isCompact_closedBall_of_le`, and proper ⇒ complete. -/
instance completeSpace : CompleteSpace AHY := by
  exact SpaceS2Aux3.completeSpace_AHY PrincipalE4.hsurj PrincipalE4.hdiff PrincipalE4.hD
    PrincipalE4.hmet PrincipalE4.hprop

end EinsteinSmallDiameter.AHBuild
