import EinsteinSmallDiameter.AHL2.NoL2Harmonic

/-!
# From the geometry package to the classical package: `AtiyahHitchinGeometry.toClassical`

Every field of `AHClassical.AtiyahHitchinClassical` is copied from `G`, except
* `measurableSpace`, `borelSpace`: the Borel σ-algebra of `AHL2/Defs.lean`;
* `noL2Harmonic`: the theorem `AHL2.noL2Harmonic` (file `AHL2/NoL2Harmonic.lean`).
-/

namespace EinsteinSmallDiameter.AHL2

/-- **The construction.** The classical package from the geometry package, with AH5 proved. -/
noncomputable def AtiyahHitchinGeometry.toClassical (G : AtiyahHitchinGeometry) :
    AHClassical.AtiyahHitchinClassical where
  Y := G.Y
  measurableSpace := measurableSpaceY G
  borelSpace := borelSpaceY G
  metricSpace := G.metricSpace
  chartedSpace := G.chartedSpace
  isManifold := G.isManifold
  riemannianBundle := G.riemannianBundle
  isContMDiffRiemannianBundle := G.isContMDiffRiemannianBundle
  isRiemannianManifold := G.isRiemannianManifold
  completeSpace := G.completeSpace
  connectedSpace := G.connectedSpace
  secondCountable := G.secondCountable
  orientation := G.orientation
  rot := G.rot
  rot_one := G.rot_one
  rot_mul := G.rot_mul
  rot_continuous := G.rot_continuous
  rot_isometry := G.rot_isometry
  rot_smooth := G.rot_smooth
  rot_gen_smooth := G.rot_gen_smooth
  r := G.r
  r_continuous := G.r_continuous
  r_nonneg := G.r_nonneg
  r_tendsto := G.r_tendsto
  r_rot := G.r_rot
  param := G.param
  param_smooth := G.param_smooth
  param_localDiffeo := G.param_localDiffeo
  r_param := G.r_param
  param_surj := G.param_surj
  param_eq_iff := G.param_eq_iff
  param_rot := G.param_rot
  principal_dense := G.principal_dense
  metric_eq := G.metric_eq
  noL2Harmonic := noL2Harmonic G

end EinsteinSmallDiameter.AHL2
