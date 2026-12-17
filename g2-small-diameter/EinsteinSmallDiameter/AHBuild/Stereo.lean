import EinsteinSmallDiameter.AHBuild.StereoAux1
import EinsteinSmallDiameter.AHBuild.StereoAux2

/-!
# The stereographic maps `Sinv`, `stereo`

Algebra and smoothness of `Sinv : E4 → M3` and `stereo : M3 → E4` (see `Defs.lean`), the sphere
`S⁴ = OnS4` of traceless symmetric matrices of Frobenius norm `1`, the pole, and the tangent vectors
`X = dSinv_y v` (symmetric, traceless, orthogonal to `S = Sinv y`; `dSinv_y` injective).

This file only collects the proofs; the statements live under their announced names (namespace
`EinsteinSmallDiameter.AHBuild`) in

* `StereoAux1.lean`: `OnS4`, `mtr_mmul_self_eq_sum`, `onS4_pole`, `mdet_pole`, `mtr_pole_lt`,
  `mtr_pole_lt_of_mdet_ne`, `Sinv_symm`, `Sinv_trace`, `Sinv_norm`, `onS4_Sinv`, `Sinv_frobenius`,
  `Sinv_mtr_pole_lt`, `Sinv_ne_pole`, `stereo_Sinv`, `Sinv_stereo`, `Sinv_stereo_of_mdet_ne`,
  `stereo_injOn`, `Sinv_injective`;
* `StereoAux2.lean`: `contDiff_Sinv`, `contDiffAt_stereo`, `continuousAt_stereo`, `dSinv_symm`, `dSinv_trace`,
  `dSinv_tangent`, `dSinv_injective`, `dSinv_ne_zero`, `fderiv_stereo_dSinv`, `onS4_conj`, `onS4_LamK1`.
-/
