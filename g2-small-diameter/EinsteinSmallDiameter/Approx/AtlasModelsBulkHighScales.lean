import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScalesAux1

/-!
# M4 scale lemmas

Facts used: `L_b/L_T = √(5(N + N₁')/3)` (`FamilyScales.L2_sq`, `L2_eq_L3`, `Scales.Lb`), so
`famRatio Sf k = L_T/L_b → 0` as `k → ∞` and `≤ (3/(5(k + Sf.N₀)))^{1/2}`; `bulkMap_onto`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **S1.** Every point of the upper bulk is `bulkMap p₀` for some `p₀`: `r(x) ≥ ρ(x) > √(L_T L_b) > R`
(`ρ = min(max(r, g_s), L_b)` and `g_s < √(L_T L_b)`; `16R ≤ L_T`), then `bulkMap_onto`. -/
theorem hi_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (x : (Sf.datum hI k).M)
    (hx : RegBulkHigh hI Sf k 1 x) : ∃ p₀ : BulkCover (Is (k + Sf.N₀)).D, Sf.bulkMapD hI k p₀ = x := by
  exact hsa_hi_lift hI Sf k x hx

/-- **S2.** For every bound `B` there is a tail threshold `N₁` with `B ≤ hiRX Sf k` for all `k` of every family
with `N₁ ≤ Sf.N₀` (`hiRX Sf k = (L_b/L_T)^{1/16}`, `L_b/L_T = √(5(k + Sf.N₀ + N₁')/3) ≥ √(5N₁/3)`). -/
theorem hiRX_ge (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B ≤ hiRX Sf k := by
  exact hsa_hiRX_ge hI B

/-- **S3.** `hiRX Sf k → ∞` (same formula). -/
theorem hiRX_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (hiRX Sf) atTop atTop := by
  exact hsa_hiRX_tendsto hI Sf

/-- **S4.** `hiErr Sf k → 0` (same formula; `Real.tendsto_rpow_atTop`-type lemmas or explicit bounds). -/
theorem hiErr_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (hiErr Sf) atTop (𝓝 0) := by
  exact hsa_hiErr_tendsto hI Sf

end Approx
end EinsteinSmallDiameter
