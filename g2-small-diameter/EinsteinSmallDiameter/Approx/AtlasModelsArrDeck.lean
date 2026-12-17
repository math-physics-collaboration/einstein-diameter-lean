import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsArrDeckAux1
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCor

/-!
# Array-model clause lemmas: deck transformations (B3′), (B4′)

Notation (`AtlasModelsArrCtx.lean`): `x = Sf.bulkMapD hI k p₀`, `s = hiS hI Sf k p₀ = ρ(x)`, frame `fr`
(`ArrFrameAt`), model `arrM hI Sf k p₀ fr` (own + partner array), charts `arrP … m Rm` (`arrPsi`), size `Rm` (COARSE
`min R (S t)` in M2, GOOD `R` in M3), hypotheses `ArrHyp` (frame, `2 ≤ Rm ≤ hiRX`, margin `50 R₁g_s Rm ≤ s`, far arrays
`8(Rm+2)s ≤ L_b`), error `E ≥ Ca · arrErr = Ca (hiErr + g_s Rm/s)`. Tail form: `N₁` and `Ca` before the family.

Both lemmas have the error
`Ca · arrErr3 = Ca (hiErr + g_s Rm³/s)` (not `arrErr`, which is too small: `C²` deviation `≍ g_s Rm²/s`) and the smallness hypothesis
`Ca · arrErr3 ≤ 1` (the transition must stay inside the unsquashed ball). They follow from
`arr_coinc'`, `arr_realize'` (`AtlasModelsTransArrCor`, error `traE = hiErr + g_s Rm²/s`) with `Ca := max Ca' 0`, using
`0 ≤ traE ≤ arrErr3` for `Rm ≥ 1`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **A5 ((B3′), form `q ∈ ball w (rad w / 2)`).** Every coincidence `Ψ_v p = Ψ_w q` comes from an allowed map. Plan: `bulkMap` identifies exactly the `Π̂`-orbits, so the two centres-flowed points differ by `h ∈ Π̂`; `h` moves a window point by `≤ 2(Rm + 2)` (rescaled), hence fixes the base point of `o` (all other deck elements move window points by `≥ 0.5 L_b/s > 4(Rm + 2)`: glides by `2L_b` in `(y², y³)` or point reflections about other meeting points; `ArrHyp` far-array condition), so its induced map `g` is an exact isometry (`g ∈ arrAllowed` with the circle part chosen at `p`); `τ = Ψ_w⁻¹ ∘ Ψ_v` near `p` (local inverse of the flow chart at `w`): `‖τ − g‖_{C²} ≤ C(m̃ s Rm² + m̃|X|) + gauge difference + circle mesh `2πg_s/s`. The squash radius `13/10 rad w` keeps `τ(B(p, min rad/4))` inside the unsquashed ball. -/
theorem arr_coinc (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * arrErr3 hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ w ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
          ∀ q ∈ ball w ((arrM hI Sf k p₀ fr).rad w / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w q →
          ∃ g ∈ (arrM hI Sf k p₀ fr).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E := by
  exact arr_coinc_of_traE hI (arr_coinc' hI hF Yc hY C K Kt Cp)

/-- **A6 (the deck element is GIVEN; (B4′)).** Every allowed `g` with `g v` admissible, `‖g v − v‖ ≤ Rm` is realised: `g ∈ arrAllowed` comes with `h ∈ Π̂`, `h ∘ arrPt = arrPt ∘ g` exactly; lift `h` to the bulk cover (`Pihat` acts on `BulkCover`, `bulkMap (h • c) = bulkMap c`), compose with the circle deck rotation matching `g.b⁰` up to the mesh `2πg_s/s`; `τ = Ψ_{gv}⁻¹ ∘ h ∘ Ψ_v` on `B(v, rad v/2)`, `rad (g v) = rad v` (`g(L) = L`); `‖τ − g‖_{C²}` = BCH and gauge terms `≤ C arrErr`; `ContDiffOn` from the flow charts. -/
theorem arr_realize (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * arrErr3 hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ g ∈ (arrM hI Sf k p₀ fr).allowed, g.toFun v ∈ (arrM hI Sf k p₀ fr).Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (g.toFun v) (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) := by
  exact arr_realize_of_traE hI (arr_realize' hI hF Yc hY C K Kt Cp)


end Approx
end EinsteinSmallDiameter
