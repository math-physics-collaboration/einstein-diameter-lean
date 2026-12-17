import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsArrDeckAux1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCor

/-!
# Array-model clause lemmas: chart compatibility (A4)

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

/-- Error `Ca · arrErr3`
(`hiErr + g_s Rm³/s`; the scale `arrErr = hiErr + g_s Rm/s` is too small: the `C²` deviation is `≍ g_s Rm²/s`) and the smallness
`Ca · arrErr3 ≤ 1` (the transition must stay in the unsquashed ball `B(w, 13/10 rad w)`). Follows from
`arr_compat'` (`AtlasModelsTransArrCor`, error `traE = hiErr + g_s Rm²/s`): with `Ca := max Ca' 0`,
`Ca'·traE ≤ max Ca' 0 · arrErr3` since `0 ≤ traE ≤ arrErr3` for `Rm ≥ 1` (`tra_traE_nonneg`; `traE ≤ arrErr3` is one
`gcongr` from `Rm² ≤ Rm³`).
**A7 ((A4)).** As `hiV_compat`: on `B(p, min(rad v, rad w)/4)` both charts are unsquashed flow charts over the same model coordinates; `τ = Ψ_w⁻¹ ∘ Ψ_v = (v⁰ + s⁻¹f(v) + c, v + O(m̃ s Rm))`, `‖τ − id‖_{C²} ≤ C arrErr` after the circle deck shift (`c ≤ 2πg_s/s`). -/
theorem arr_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * arrErr3 hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ChartCompat (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm E := by
  exact arr_compat_of_traE hI (arr_compat' hI hF Yc hY C K Kt Cp)


end Approx
end EinsteinSmallDiameter
