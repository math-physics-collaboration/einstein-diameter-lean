import EinsteinSmallDiameter.Approx.AtlasCptAux16
import EinsteinSmallDiameter.Approx.AtlasCptAux17
import EinsteinSmallDiameter.Approx.AtlasCptAux14

/-!
# Core compact pieces: the coordinate permutation and `RefPhi` of the raw unit chart

`coreCptPsi` puts `N` in coordinates `0,1,2` and `Y` in `3..6`; the reading machinery puts `N` in `1,2,3` and `Y` in `0,4,5,6`.
`Pm` is the linear isometry of `E7` with `tProj (Pm v) = v03 v`, `wProj (Pm v) = v37 v`, so that the raw chart is the standard chart
composed with `Pm` (`coreCptRaw_eq_gChart`); `acpt_unit_refPhi` is `RefPhi` of `φ_prod` in `y ↦ coreCptRaw q (2c₀ y)`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt18

open Construction Existence AHEndModel Models ShellReduceAux Phi1RR2 CoreFrame AtlasCpt15 AtlasCpt16 AtlasCpt17

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The permutation `π = [3,0,1,2,4,5,6]`: `coord i (Pm v) = coord (π i) v`. -/
def piEquiv : Fin 7 ≃ Fin 7 where
  toFun := ![3, 0, 1, 2, 4, 5, 6]
  invFun := ![1, 2, 3, 0, 4, 5, 6]
  left_inv := by decide
  right_inv := by decide

/-- The coordinate permutation of `E7` (a linear isometry). -/
noncomputable def Pm : E7 ≃ₗᵢ[ℝ] E7 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ piEquiv.symm

theorem coord_Pm (i : Fin 7) (v : E7) : E7.coord i (Pm v) = E7.coord (piEquiv i) v := rfl

theorem tProj_Pm (v : E7) : tProj (Pm v) = v03 v := by
  refine PiLp.ext fun j => ?_
  fin_cases j <;> rfl

theorem wProj_Pm (v : E7) : wProj (Pm v) = v37 v := by
  refine e4_ext fun j => ?_
  fin_cases j <;> rfl

end AtlasCpt18
end Approx
end EinsteinSmallDiameter
