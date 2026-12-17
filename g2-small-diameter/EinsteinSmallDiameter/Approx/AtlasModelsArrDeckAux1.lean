import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGeom

/-!
# Bridge from the primed lemmas to `arr_compat`, `arr_coinc`, `arr_realize`

The lemmas `arr_compat'`, `arr_coinc'`, `arr_realize'` (`AtlasModelsTransArrCor.lean`) have error and smallness in `traE = hiErr + g_s Rm²/s`; the unprimed lemmas (`AtlasModelsArrCompat.lean`,
`AtlasModelsArrDeck.lean`) use `arrErr3 = hiErr + g_s Rm³/s`. Since `0 ≤ traE ≤ arrErr3` for `Rm ≥ 1`, the primed
statements imply the unprimed ones with `Ca := max Ca' 0`. The bridges below take the primed CONCLUSION as hypothesis
(so this file does not import `…TransArrCor`); e.g.
`arr_compat := by exact arr_compat_of_traE (arr_compat' hI hF Yc hY C K Kt Cp)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- `0 ≤ traE ≤ arrErr3` for `Rm ≥ 1`. -/
theorem traE_le_arrErr3 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {Rm : ℝ} (hRm : 1 ≤ Rm) : 0 ≤ traE hI Sf k p₀ Rm ∧ traE hI Sf k p₀ Rm ≤ arrErr3 hI Sf k p₀ Rm := by
  unfold traE arrErr3
  have h1 := hiErr_nonneg Sf k
  have h2 := (Is (k + Sf.N₀)).P.gs_pos
  have h3 := (hi_scale hI Sf k p₀).pos
  have h4 : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 2 / hiS hI Sf k p₀ :=
    div_nonneg (mul_nonneg h2.le (by positivity)) h3.le
  have h5 : Rm ^ 2 ≤ Rm ^ 3 := by
    have h5a : 0 ≤ Rm ^ 2 := by positivity
    have h5b : Rm ^ 3 = Rm * Rm ^ 2 := by ring
    nlinarith
  have h6 : (Is (k + Sf.N₀)).P.gs * Rm ^ 2 / hiS hI Sf k p₀ ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / hiS hI Sf k p₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 h2.le) h3.le
  exact ⟨by linarith, by linarith⟩

/-- The constant transfer: `max Ca 0 · arrErr3 ≤ E` and `≤ 1` give the same for `Ca · traE`. -/
theorem traE_transfer (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {Rm Ca E : ℝ} (hRm : 1 ≤ Rm) (h : max Ca 0 * arrErr3 hI Sf k p₀ Rm ≤ E) :
    Ca * traE hI Sf k p₀ Rm ≤ E := by
  obtain ⟨h0, hle⟩ := traE_le_arrErr3 hI Sf k p₀ hRm
  have h1 : Ca * traE hI Sf k p₀ Rm ≤ max Ca 0 * traE hI Sf k p₀ Rm :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  have h2 : max Ca 0 * traE hI Sf k p₀ Rm ≤ max Ca 0 * arrErr3 hI Sf k p₀ Rm :=
    mul_le_mul_of_nonneg_left hle (le_max_right _ _)
  linarith

/-- Bridge for (A4). -/
theorem arr_compat_of_traE (hI : FamilyScales Is) {C : ℝ} {K Kt : ℝ → ℝ} {Cp : ℝ}
    (H : ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ChartCompat (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm E) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * arrErr3 hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ChartCompat (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (arrM hI Sf k p₀ fr) Rm E := by
  obtain ⟨N₁, Ca, H⟩ := H
  refine ⟨N₁, max Ca 0, fun Sf hT k p₀ fr Rm hA h1 E hE => ?_⟩
  have hRm : 1 ≤ Rm := by linarith [hA.2.1]
  exact H Sf hT k p₀ fr Rm hA (traE_transfer hI Sf k p₀ hRm h1) E (traE_transfer hI Sf k p₀ hRm hE)

/-- Bridge for (B3′). -/
theorem arr_coinc_of_traE (hI : FamilyScales Is) {C : ℝ} {K Kt : ℝ → ℝ} {Cp : ℝ}
    (H : ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ w ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
          ∀ q ∈ ball w ((arrM hI Sf k p₀ fr).rad w / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w q →
          ∃ g ∈ (arrM hI Sf k p₀ fr).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * arrErr3 hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ w ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2),
          ∀ q ∈ ball w ((arrM hI Sf k p₀ fr).rad w / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w q →
          ∃ g ∈ (arrM hI Sf k p₀ fr).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) w (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball p (min ((arrM hI Sf k p₀ fr).rad v) ((arrM hI Sf k p₀ fr).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E := by
  obtain ⟨N₁, Ca, H⟩ := H
  refine ⟨N₁, max Ca 0, fun Sf hT k p₀ fr Rm hA h1 E hE => ?_⟩
  have hRm : 1 ≤ Rm := by linarith [hA.2.1]
  exact H Sf hT k p₀ fr Rm hA (traE_transfer hI Sf k p₀ hRm h1) E (traE_transfer hI Sf k p₀ hRm hE)

/-- Bridge for (B4′). -/
theorem arr_realize_of_traE (hI : FamilyScales Is) {C : ℝ} {K Kt : ℝ → ℝ} {Cp : ℝ}
    (H : ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * traE hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * traE hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ g ∈ (arrM hI Sf k p₀ fr).allowed, g.toFun v ∈ (arrM hI Sf k p₀ fr).Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (g.toFun v) (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v ((arrM hI Sf k p₀ fr).rad v / 2))) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Ca * arrErr3 hI Sf k p₀ Rm ≤ 1 →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ g ∈ (arrM hI Sf k p₀ fr).allowed, g.toFun v ∈ (arrM hI Sf k p₀ fr).Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((arrM hI Sf k p₀ fr).rad v / 2), (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) (g.toFun v) (τ p') = (arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v p') ∧
            holderENormOn 2 0 (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v ((arrM hI Sf k p₀ fr).rad v / 2)) := by
  obtain ⟨N₁, Ca, H⟩ := H
  refine ⟨N₁, max Ca 0, fun Sf hT k p₀ fr Rm hA h1 E hE => ?_⟩
  have hRm : 1 ≤ Rm := by linarith [hA.2.1]
  exact H Sf hT k p₀ fr Rm hA (traE_transfer hI Sf k p₀ hRm h1) E (traE_transfer hI Sf k p₀ hRm hE)

end Approx
end EinsteinSmallDiameter
