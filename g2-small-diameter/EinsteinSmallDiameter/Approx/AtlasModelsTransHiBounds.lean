import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBoundsAux2

/-!
# Transitions of the bulkHigh model charts: norm bounds of the base transition

Elementary bounds on `trhB`, `trhAff`, `trhAffL` (all coordinates are explicit, see `trh_B_coord`, `trh_aff_eq`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- **B1.** The offset of the identity is `0`: `trhCfInv u u = 0`, hence `trhDelta P s 1 u = 0`
(`ext`, `Fin.cases`, `simp [trhDelta, trhCfInv]`). -/
theorem trh_delta_one (P : Params) (s : ℝ) (u : E6) : trhDelta P s 1 u = 0 := by
  exact trhX_delta_one P s u

/-- **B2.** `‖bch(a, x)‖ ≤ 4 m̃ ‖a‖ ‖x‖`. Plan: only coordinates `1, 6` are non-zero (`trh_B_coord`);
each is `m̃ ·` a sum of four products of coordinates, `≤ m̃ · 4 ‖a‖‖x‖` (`|coord i a| ≤ ‖a‖`,
`EuclideanSpace.norm_eq`/`E7.norm_sq_eq`); `‖·‖ ≤ |c₁| + |c₆|`. Needs `0 ≤ m̃` (`Scales.mt`, positive lengths). -/
theorem trh_B_norm (P : Params) (a x : E7) : ‖trhB P a x‖ ≤ 4 * Scales.mt P * ‖a‖ * ‖x‖ := by
  exact trhX_B_norm P a x

/-- **B3.** Deviation of the affine transition from `x ↦ ε x + δ₀` (from `trh_aff_eq`, `trh_B_norm`,
`‖signIso ε y‖ = ‖y‖`). -/
theorem trh_aff_dev (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w x : E7) :
    ‖trhAff P s ε δ₀ v w x - (signIso ε x + δ₀)‖ ≤
      4 * Scales.mt P * |s| * (‖v‖ * ‖x‖ + ‖δ₀‖ * ‖x‖ + ‖w‖ * ‖δ₀‖ + ‖w‖ * ‖x‖) := by
  exact trhX_aff_dev P s ε δ₀ v w x

/-- **B4.** Deviation of the linear part: `‖trhAffL − ε‖ ≤ 4 m̃ |s| (‖v‖ + ‖δ₀‖ + ‖w‖)`.
Plan: `trhAffL ξ = trhAff ξ − trhAff 0` (both from `trh_aff_eq`, which is affine in `x`), so
`trhAffL ξ − ε ξ = s(ε bch(v, ξ) + bch(δ₀, ε ξ) − bch(w, ε ξ))`; `opNorm_le_bound` with `trh_B_norm`. (To identify
`trhAffL ξ` use `trh_aff_hasFDerivAt` and uniqueness of the derivative of the affine map, or compute `trhAffL` directly
from its definition with `trh_B_coord`, `ext`, `fin_cases`, `ring`.) -/
theorem trh_affL_dev (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) :
    ‖trhAffL P s ε δ₀ v w - (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      4 * Scales.mt P * |s| * (‖v‖ + ‖δ₀‖ + ‖w‖) := by
  exact trhX_affL_dev P s ε δ₀ v w

/-- **B5.** `‖trhAffL‖ ≤ 1 + 4 m̃ |s| (‖v‖ + ‖δ₀‖ + ‖w‖)` (from B4 and `‖signIso ε‖ ≤ 1`). -/
theorem trh_affL_norm (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) :
    ‖trhAffL P s ε δ₀ v w‖ ≤ 1 + 4 * Scales.mt P * |s| * (‖v‖ + ‖δ₀‖ + ‖w‖) := by
  exact trhX_affL_norm P s ε δ₀ v w

end Approx
end EinsteinSmallDiameter
