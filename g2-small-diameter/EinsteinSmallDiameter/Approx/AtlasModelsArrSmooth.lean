import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsArrSmoothAux1

/-!
# Array-model clause lemmas: smoothness and base point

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

/-- **A1 ((B1′) smoothness).** Every chart `Ψ_v` is smooth on `ℝ⁷`. Non-admissible `v`: constant. Admissible `v`: the centre exists (`bulkLift`: `arrPt v` has `r ≥ 0.08 s/Rm·(1 − C L_T/L_b) ≥ 4R`, margin of `ArrHyp`; `rmin` vs. the model distance: every plane is an exact coordinate plane in the exp coordinates around `o` and `r_P ≥ d_P ≥` (Euclidean exp distance)·`(1 − C m̃|w|)`), and for `u = sqBall(13/10 rad v)(p − v)`, `‖u‖ ≤ 1.84 rad v`, the flow of `afVec F (s u)` from `c_v` stays at true distance `≥ 0.081 s·dist(v, L) − C ≥ 4R`, so the flow domain condition holds (copy of `abx_flowDomain` with the distance hypothesis, as planned for `hiV_smooth`); smoothness in `p` as `abx_chart_smoothAt`; `afVec F` is linear. -/
theorem arr_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) := by
  exact arr_smooth' hI hF Yc hY C K Kt Cp

/-- **A4 ((B2′)).** `0 ∈ Adm Rm` and `Ψ_0 0 = x`. `dist(0, L) ≥ 1/2 ≥ 1/Rm`: every plane of `L` is a plane of the construction, at true distance `≥ r(x) = s` from `x`, and the Euclidean exp distance is `≥ (1 − C L_T/L_b)·` the true one (`|X| ≤ C L_b`, metric distortion `m̃|w|`); tail for `C L_T/L_b ≤ 1/2`. `Ψ_0 0`: `arrCentre … 0 = p₀`, `sqBall _ 0 = 0`, `afVec F 0 = 0`, `hFlow I 0 p₀ = p₀`, `rotB I 0 = id`. -/
theorem arr_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        (0 : E7) ∈ (arrM hI Sf k p₀ fr).Adm Rm ∧ (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) 0 0 = (Sf.bulkMapD hI k p₀) := by
  exact arr_base' hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
