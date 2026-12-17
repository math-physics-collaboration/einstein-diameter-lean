import EinsteinSmallDiameter.Approx.AtlasModelsLeavesCore
import EinsteinSmallDiameter.Approx.AtlasModelsLeavesNear
import EinsteinSmallDiameter.Approx.AtlasModelsLeavesBulkLow
import EinsteinSmallDiameter.Approx.AtlasModelsLeavesBulkHigh

/-!
# The models statement in tail form, from the four regional lemmas

`models_tail` is used by `AtlasFamilyLeavesBulk.exists_bulkTail` to fill
the field `models` of `BulkTail`; `AtlasFamilyLeaves.famAtlas_models` is then `isFamChart_raw` + that field.
Lemmas: `models_core` (M1), `models_near` (M2), `models_bulkLow` (M3), `models_bulkHigh` (M4), and the group lemmas G1–G5 of `AtlasModelsLeavesGroup.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **The models statement for every late family** (from M1–M4): one threshold `N₁` (depending on `C, K, Kt`
only) such that every family with these constants, band data and `N₁ ≤ Sf.N₀` satisfies `ModelsStmt`. -/
theorem models_tail (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ModelsStmt hI Sf := by
  obtain ⟨N1, h1⟩ := models_core hI hF Yc hY C K Kt Cp
  obtain ⟨N2, h2⟩ := models_near hI hF Yc hY C K Kt Cp
  obtain ⟨N3, h3⟩ := models_bulkLow hI hF Yc hY C K Kt Cp
  obtain ⟨N4, h4⟩ := models_bulkHigh hI hF Yc hY C K Kt Cp
  refine ⟨max (max N1 N2) (max N3 N4), fun Sf hC hK hT hN AH hAH κ hκ => ?_⟩
  have hAHY : AH = Yc.ah := (hAH 0).symm.trans (hY 0)
  subst hAHY
  have n1 : N1 ≤ Sf.N₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have n2 : N2 ≤ Sf.N₀ := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have n3 : N3 ≤ Sf.N₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have n4 : N4 ≤ Sf.N₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  obtain ⟨chartY, r1⟩ := h1 Sf hC hK hT n1 κ hκ
  have hall := (r1.or (h2 Sf hC hK hT n2 κ hκ chartY)).or
    ((h3 Sf hC hK hT n3 κ hκ chartY).or (h4 Sf hC hK hT n4 κ hκ chartY))
  exact RegionModels.toAmend
    (RegionModels.mono_reg (Reg' := fun _ _ _ => True) (fun k t x _ => regions_cover hI Sf k t x) hall)

end Approx
end EinsteinSmallDiameter
