import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.ExtGammaLeaves

/-!
# `arrN_GE`, definitions

`phiExt0NX`: the form `φ_ext⁰ = (A_h − θ_lin)∧J₀ + Σ_F (1 − w_F)V_F` on `NX` near the base plane of `Fm` — `phiExtNX` with every
`c_F` replaced by `1` (`1 − w_F = 0` for `F = Fm`, `= 2g_s/|X|` otherwise). With `A_h = A_F` on the tube,
`lift^*φ₀^b = φ_A + basicPull φ_ext⁰` (`AtlasModelsArrNearAuxN4Alg`, copy of `split_identity_X4` with `c_F := 1`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN4

open Construction Existence Nil AHEndModel Models EndDefs

/-- **`φ_ext⁰`**: `φ_ext` (`phiExtNX`) with every `c_F := 1`. -/
noncomputable def phiExt0NX (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (p : NX) : NX [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2)
      (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah p) - thetaLinNX P p)
      (nxPullB P Fm (baseJ0 P) p) +
    ((1 - wA P Fm Fam.F0 p.2) • nxPullB P Fm (baseV P Fam.F0) p +
      (1 - wA P Fm Fam.F3 p.2) • nxPullB P Fm (baseV P Fam.F3) p +
      (1 - wA P Fm Fam.F1 p.2) • nxPullB P Fm (baseV P Fam.F1) p +
      (1 - wA P Fm Fam.F2 p.2) • nxPullB P Fm (baseV P Fam.F2) p)

end ArrNearN4
end Approx
end EinsteinSmallDiameter
