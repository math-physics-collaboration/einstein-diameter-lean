import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsArrGoodAux1

/-!
# Array-model clause lemmas: parameter bounds `FlatGood`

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

/-- **A9 (`FlatGood`, uncapped).** `N₀ = arrN₀`; (A7) with `Cu = 2`: for `T ≥ 0` take `p = (T/√2)(±e₂ ± e₃ ± e₄ ± e₅)` with the signs of `ξ²..ξ⁵` (sign `+` for `0`): `|p^{4,5} + ξ^{4,5}| ≥ T/√2` each, so the distance to every own plane is `≥ T`, same for the partner planes via `p^{2,3}`; `‖p‖ = √2 T ≤ 2(T + 1)`. Pure model geometry. -/
theorem arr_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        FlatGood typeVGroupStd (arrN₀ (Is (k + Sf.N₀)).P (hiS hI Sf k p₀)) 0 2 (arrM hI Sf k p₀ fr) := by
  refine ⟨0, fun Sf _ k p₀ fr Rm _ => ?_⟩
  exact ⟨le_refl _, fun d hd => absurd hd (by simp [arrM, mdlArr]),
    fun _ T hT => ArrGoodAux.arr_A7 _ _ _ T hT⟩


end Approx
end EinsteinSmallDiameter
