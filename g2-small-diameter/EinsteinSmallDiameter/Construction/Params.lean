import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The length parameters of the construction

The scales (`r_c = L_T/8`) and the radii `R = R₁ g_s < r₁` of the gluing.

Only the inequalities used by the construction of `M` are recorded; the scale relations
(`L_b² = 5k L_T²/3`, `g_s = 5m̃L_T²/π`, …) are imposed later (`Nil/Scales.lean`).
-/

namespace EinsteinSmallDiameter.Construction

/-- Length parameters: base lengths `L₂, L₃`, fibre length `L_T`, circle scale `g_s`, inner gluing
radius `R` (`R₁ g_s`) and outer gluing radius `r₁`, with `4L_T ≤ L₂, L₃`,
`0 < R < r₁ ≤ L_T/4` and `16 R < L_T`. -/
structure Params where
  L2 : ℝ
  L3 : ℝ
  LT : ℝ
  gs : ℝ
  R : ℝ
  r1 : ℝ
  LT_pos : 0 < LT
  L2_ge : 4 * LT ≤ L2
  L3_ge : 4 * LT ≤ L3
  gs_pos : 0 < gs
  R_pos : 0 < R
  R_lt_r1 : R < r1
  r1_le : r1 ≤ LT / 4
  /-- `R < L_T/16`: needed for the path connectedness of `{r > R}` (`Assembly.isPathConnected_rmin_gt`);
  true for `R = R₁ g_s ≪ L_T`. -/
  R_lt_LT : 16 * R < LT

namespace Params

variable (P : Params)

theorem L2_pos : 0 < P.L2 := by linarith [P.LT_pos, P.L2_ge]
theorem L3_pos : 0 < P.L3 := by linarith [P.LT_pos, P.L3_ge]
theorem r1_pos : 0 < P.r1 := lt_trans P.R_pos P.R_lt_r1

end Params

end EinsteinSmallDiameter.Construction
