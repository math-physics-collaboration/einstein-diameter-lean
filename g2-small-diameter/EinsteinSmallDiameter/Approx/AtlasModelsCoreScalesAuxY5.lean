import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY3
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY4

/-!
# `exists_goodChartY`, helper 5: assembly

End charts for `r_Y > R₂` (`end_pre`), finite cover of `{r_Y ≤ R₂}` (`cpt_pre`), squash (`goodChartY_of_pre`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreChartY

open Construction

/-- **A good `Y`-atlas exists** for every Atiyah–Hitchin package. -/
theorem exists_goodChartY_aux (AH : AtiyahHitchinData) :
    ∃ (Cy : ℝ) (chartY : AH.Y → E4 → AH.Y), GoodChartY AH Cy chartY := by
  obtain ⟨R₂, Ce, he⟩ := end_pre AH
  obtain ⟨Cc, hc⟩ := cpt_pre AH R₂
  have h : ∀ y : AH.Y, ∃ G : E4 → AH.Y, PreGood AH (max Ce Cc) G y := by
    intro y
    by_cases hy : R₂ < AH.r y
    · obtain ⟨G, hG⟩ := he y hy
      exact ⟨G, hG.mono (le_max_left _ _)⟩
    · obtain ⟨G, hG⟩ := hc y (not_lt.1 hy)
      exact ⟨G, hG.mono (le_max_right _ _)⟩
  obtain ⟨chartY, hch⟩ := goodChartY_of_pre AH h
  exact ⟨_, chartY, hch⟩

end CoreChartY
end Approx
end EinsteinSmallDiameter
