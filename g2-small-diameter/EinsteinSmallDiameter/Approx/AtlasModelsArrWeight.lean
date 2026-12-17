import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux3

/-!
# Array-model clause lemmas: the weight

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

/-- **A3 ((B1′) weight).** `|ρ(Ψ_v p)/s − dist(p, L)| ≤ E` on `B(v, rad v)`. Plan: the `H`-point of `Ψ_v p` is `Φ_F(o·exp(X + s p + ½s²[v, p − v]))` (BCH, check E for `afVec`), so its exp coordinate is `X + s p` up to `C m̃ s² Rm²`; the nearest plane of the construction to a window point is in `L` (other arrays at true distance `≥ 0.5 L_b ≥ 4(Rm + 2) s`, `ArrHyp`; within `L` the exp coordinate planes); `r_P` vs. the Euclidean exp distance to the plane: `d_P ≤ r_P ≤ sinh(m̃ d_P)/m̃` (the radius–distance relation) and the metric distortion `m̃(|X| + s Rm) ≤ C L_T/L_b`; `ρ = r` on the window (`g_s ≤ 4R ≤ r ≤ L_b`). Error `≤ C(L_T/L_b)(Rm + 2) + C m̃ s Rm² ≤ C hiErr`. -/
theorem arr_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ E : ℝ, Ca * arrErr hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
          |(Sf.datum hI k).ρ ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (arrM hI Sf k p₀ fr).dInf p| ≤ E := by
  exact arr_weight' hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
