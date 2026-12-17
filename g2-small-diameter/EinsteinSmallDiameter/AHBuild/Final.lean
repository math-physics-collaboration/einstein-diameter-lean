import EinsteinSmallDiameter.AHBuild.Fields
import EinsteinSmallDiameter.AHL2.Final

/-!
# L7: the constructed Atiyah–Hitchin geometry and the unconditional theorem

`ahGeometry : AHL2.AtiyahHitchinGeometry` is assembled from the definitions of `AHBuild/` and the lemmas
of `Metric.lean`, `Space.lean`, `Fields.lean`, `Defs.lean`.
`target : Target` then follows from `AHL2.target_of_geometry`. It has no hypothesis, and
`#print axioms target` gives `propext, Classical.choice, Quot.sound` (`audit/BuildAxioms.lean`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter.AHBuild

/-- **The Atiyah–Hitchin manifold, constructed**: `S⁴ ∖ ℝP²` realised as the open set `Yset ⊂ ℝ⁴`, with
the metric `ahMetric`. -/
noncomputable def ahGeometry : AHL2.AtiyahHitchinGeometry where
  Y := AHY
  orientation := orientY
  rot := rotY
  rot_one := rot_one
  rot_mul := rot_mul
  rot_continuous := rot_continuous
  rot_isometry := rot_isometry
  rot_smooth := rot_smooth
  rot_gen_smooth := rot_gen_smooth
  r := rY
  r_continuous := r_continuous
  r_nonneg := r_nonneg
  r_tendsto := r_tendsto
  r_rot := r_rot
  param := paramY
  param_smooth := param_smooth
  param_localDiffeo := param_localDiffeo
  r_param := r_param
  param_surj := param_surj
  param_eq_iff := param_eq_iff
  param_rot := param_rot
  principal_dense := principal_dense
  metric_eq := metric_eq

/-- **The main theorem, unconditional**: for every `ε > 0` there is a closed connected Riemannian
7-manifold with `Ric = 6g` and diameter `< ε` (`Target`, `MainStatement.lean`). -/
theorem target : Target := AHL2.target_of_geometry ahGeometry

end EinsteinSmallDiameter.AHBuild
