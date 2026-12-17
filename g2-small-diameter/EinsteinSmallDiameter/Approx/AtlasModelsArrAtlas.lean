import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAtlas

/-!
# Array-model clause lemmas: compatibility with the scale atlas (A8)

Notation (`AtlasModelsArrCtx.lean`): `x = Sf.bulkMapD hI k p₀`, `s = hiS hI Sf k p₀ = ρ(x)`, frame `fr`
(`ArrFrameAt`), model `arrM hI Sf k p₀ fr` (own + partner array), charts `arrP … m Rm` (`arrPsi`), size `Rm` (COARSE
`min R (S t)` in M2, GOOD `R` in M3), hypotheses `ArrHyp` (frame, `2 ≤ Rm ≤ hiRX`, margin `50 R₁g_s Rm ≤ s`, far arrays
`8(Rm+2)s ≤ L_b`), error `E ≥ Ca · arrErr = Ca (hiErr + g_s Rm/s)`. Tail form: `N₁` and `Ca` before the family.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **A8.** One pair `r₂, CA` (after `c₀, A`) for all array models. For `r ≤ rad v`,
`p ∈ B(v, rad v/2)`, `z = Ψ_v p`: `ρ(z)/s ≥ dist(p, L) − E ≥ rad v ≥ r` (A3), so the atlas chart at `z` has scale
`≥ r s` and `τ = raw_z⁻¹ ∘ Ψ_v` has `|Dτ| ≤ C/r`, `‖τ‖_{C^{2,α}(B(p, r₂ r))} ≤ CA r`. Route: as `hi_atlas`; it needs the
generic transition lemma between a model chart and a raw chart of a different scale
(`transition_of_modelChart`) and a `C³` bound of the reading
(an extra clause of A2 with the same plan); the array charts are flow charts like `mdlPsi`, so the lemma serves both. -/
theorem arr_atlas (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
          FlatAtlasCompat (G.atlas k) (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm r₂ CA := by
  exact arr_atlas' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
