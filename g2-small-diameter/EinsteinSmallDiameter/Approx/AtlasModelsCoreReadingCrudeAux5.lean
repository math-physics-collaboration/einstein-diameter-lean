import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrude
import EinsteinSmallDiameter.Approx.AtlasModelsCoreAtlasAux2
import EinsteinSmallDiameter.Approx.AtlasModelsLeavesDefs

/-!
# AtlasModelsCoreReadingCrudeAux5: `co_atlas'` = `co_atlas` from its two halves

`co_atlas'` has exactly the statement of the lemma `co_atlas` (`AtlasModelsCoreAtlas.lean`); it combines the honest half
`co_atlasH` (`AtlasModelsCoreAtlasAux2`) and the crude half `co_atlasC` (`AtlasModelsCoreReadingCrude`)
with `max` of the thresholds, `min` of the `cX` and of the radii `r₂`, `max` of the constants `CA`
(`amCoreAtlasCompat_mono`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **`co_atlas` from `co_atlasH` and `co_atlasC`** (statement of `co_atlas`). -/
theorem co_atlas' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        (∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          1 ≤ coK hI Sf k F q * R →
          CoreAtlasCompat (G.atlas k) (coPsiH hI Sf Yc hY k F q) (coMH hI Sf Yc k F q chartY hc) R r₂ CA) ∧
        (∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          coK hI Sf k F q * R < 1 →
          CoreAtlasCompat (G.atlas k) (coPsiC hI Sf Yc hY k F q R) (coMC Yc chartY hc R) R r₂ CA) := by
  intro Cy
  obtain ⟨N1, h1⟩ := co_atlasH hI hF Yc hY C K Kt Cp Cy
  obtain ⟨N2, h2⟩ := co_atlasC hI hF Yc hY C K Kt Cp Cy
  refine ⟨max N1 N2, fun Sf hT => ?_⟩
  obtain ⟨c1, hc1, H1⟩ := h1 Sf (tailHyp_mono hT (le_max_left _ _))
  obtain ⟨c2, hc2, H2⟩ := h2 Sf (tailHyp_mono hT (le_max_right _ _))
  refine ⟨min c1 c2, lt_min hc1 hc2, fun c₀ hc₀ A hA => ?_⟩
  obtain ⟨r1, C1, hr1, K1⟩ := H1 c₀ ⟨hc₀.1, hc₀.2.trans (min_le_left _ _)⟩ A hA
  obtain ⟨r2, C2, hr2, K2⟩ := H2 c₀ ⟨hc₀.1, hc₀.2.trans (min_le_right _ _)⟩ A hA
  refine ⟨fun r => min (r1 r) (r2 r), fun r => max (C1 r) (C2 r), fun r hr => lt_min (hr1 r hr) (hr2 r hr),
    fun G hG hraw => ⟨?_, ?_⟩⟩
  · intro chartY hc k F q hρ R hRlo hRhi hκ
    exact amCoreAtlasCompat_mono (fun r _ => min_le_left _ _) (fun r _ => le_max_left _ _)
      (K1 G hG hraw chartY hc k F q hρ R hRlo hRhi hκ)
  · intro chartY hc k F q hρ R hRlo hRhi hκ
    exact amCoreAtlasCompat_mono (fun r _ => min_le_right _ _) (fun r _ => le_max_right _ _)
      (K2 G hG hraw chartY hc k F q hρ R hRlo hRhi hκ)

end Approx
end EinsteinSmallDiameter
