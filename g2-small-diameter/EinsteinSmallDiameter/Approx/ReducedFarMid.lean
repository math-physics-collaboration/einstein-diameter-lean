import EinsteinSmallDiameter.Approx.ReducedFarSkel

/-!
# the `R₁ ≥ 1` question of `kdm_scale_mid`

`ConstructionInput.hR : g_s·AH.R₁ < R` and `AtiyahHitchinData.two_lt_R₁ : 2 < AH.R₁` give `2 g_s < R` for EVERY construction input, so the
`R₁` of `FamilyScales.R_eq` (`R = R₁ g_s`) satisfies `R₁ > 2 ≥ 1`; no hypothesis `hY` is needed.
-/

namespace EinsteinSmallDiameter
namespace Approx
open Construction

/-- `2 g_s < R` for every construction input (from `hR` and `AH.two_lt_R₁`). -/
theorem rfm_two_gs_lt_R (I : ConstructionInput) : 2 * I.P.gs < I.P.R := by
  have h1 := I.hR
  have h2 := I.AH.two_lt_R₁
  have h3 := I.P.gs_pos
  nlinarith

/-- The `R₁` of `FamilyScales.R_eq` is `> 2`; in particular `kdm_scale_mid` applies (`1 ≤ R₁`). -/
theorem rfm_R₁_gt_two {R₁ : ℝ} (I : ConstructionInput) (h : I.P.R = R₁ * I.P.gs) : 2 < R₁ := by
  have h1 := rfm_two_gs_lt_R I
  have h3 := I.P.gs_pos
  rw [h] at h1
  nlinarith

end Approx
end EinsteinSmallDiameter
