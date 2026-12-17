import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearModels

/-!
# Context of the array-model lemmas (shared by M2 `models_near` and M3 `models_bulkLow`)

The array model is used with two sizes: COARSE in M2 (`Rm = min R (S t)`, points with `κ < t < nearT0`, error `ε + η t`)
and GOOD in M3 (`Rm = R`, points with `L_T/32 < ρ ≤ loB(t) L_T`, error `ε`). The clause lemmas
`AtlasModelsArr<Topic>.lean` are therefore stated for a general size `Rm` under the bundle `ArrHyp` and an error
`E ≥ Ca (hiErr + g_s Rm/s)` (`hiErr = (L_T/L_b)^{1/4}` dominates `m̃ s Rm²`, `m̃|X| ≤ L_T/L_b`, `ε_N log`, the circle mesh is
`2πg_s/s ≤ 2π g_s Rm/s`, and the Atiyah–Hitchin deviation at true distance `≥ 0.08 s/Rm` from the planes is
`≲ g_s Rm/s`).
* `ArrHyp hI Sf k p₀ fr Rm`: frame conditions at `y₀ = π p₀`; `2 ≤ Rm ≤ hiRX`; chart margin `50 R Rm ≤ s` (`R = R₁g_s`
  the bulk-cover radius: all chart points have `r ≥ 0.08 s/Rm ≥ 4R`); far arrays invisible `8(Rm + 2) s ≤ L_b`.
* `arrM`, `arrP`: the model and the chart family at `x = bulkMap p₀`, `s = ρ(x)` (`hiS`).

The scale `g_s Rm/s` above is
too small for the `C^{1,α}` reading and the `C²` transitions (near-plane deviation `u = c g_s/r` has `C⁰, C¹, C², [Du]_{1/2}`
of size `g_s Rm^{1, 2, 3, 2.5}/s`). The lemmas A2, A5, A6, A7 use `arrErr3 = hiErr + g_s Rm³/s` (defined below); A5,
A6, A7 also assume `Ca · arrErr3 ≤ 1`. `arrErr` is used for the weight lemma A3 only (true there; its proof
`arr_weight'` unfolds it).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **Hypotheses of the array-model lemmas** at `x = bulkMap p₀` (member `k`), frame `fr`, model size `Rm`. -/
def ArrHyp (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (Rm : ℝ) : Prop :=
  ArrFrameAt (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) fr ∧ 2 ≤ Rm ∧ Rm ≤ hiRX Sf k ∧
    50 * (Is (k + Sf.N₀)).P.R * Rm ≤ hiS hI Sf k p₀ ∧
    8 * (Rm + 2) * hiS hI Sf k p₀ ≤ Scales.Lb (Is (k + Sf.N₀)).P

/-- The array model at `x = bulkMap p₀` with frame `fr`. -/
noncomputable def arrM (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) : FlatModel :=
  mdlArr (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) (hi_scale hI Sf k p₀).pos (hI.L2_eq_L3 _)

/-- The array chart family of a flat model `m` at `x = bulkMap p₀`, frame `fr`, size `R`. -/
noncomputable def arrP (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (fr : ArrFrame) (m : FlatModel) (R : ℝ) : E7 → E7 → (Sf.datum hI k).M :=
  arrPsi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) m R

/-- The error scale of the array model at size `Rm`: `hiErr + g_s Rm/s`. It is used ONLY by the weight lemma A3 `arr_weight` (whose true error is `C hiErr`);
the `C^{1,α}`/`C²` lemmas A2, A5, A6, A7 use `arrErr3 = hiErr + g_s Rm³/s` below. -/
noncomputable def arrErr (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (Rm : ℝ) : ℝ :=
  hiErr Sf k + (Is (k + Sf.N₀)).P.gs * Rm / hiS hI Sf k p₀

/-- **Error scale of the array readings and transitions**: `hiErr + g_s Rm³/s`. The near-plane potential deviation `u = c g_s/r`
at true distance `≍ s/Rm` from the planes has `C⁰, C¹, C², [Du]_{1/2}` of size `g_s Rm^{1, 2, 3, 2.5}/s` in model units, so `Rm³` dominates the `C^{1,α}` reading and the `C²`
transitions (`traE = hiErr + g_s Rm²/s ≤ arrErr3` for `Rm ≥ 1`). -/
noncomputable def arrErr3 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (Rm : ℝ) : ℝ :=
  hiErr Sf k + (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / hiS hI Sf k p₀

/-- `hiErr ≤ arrErr ≤ arrErr3` and `0 ≤ arrErr` for `Rm ≥ 1`. -/
theorem arrErr_le_arrErr3 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {Rm : ℝ} (hRm : 1 ≤ Rm) :
    0 ≤ arrErr hI Sf k p₀ Rm ∧ hiErr Sf k ≤ arrErr hI Sf k p₀ Rm ∧ arrErr hI Sf k p₀ Rm ≤ arrErr3 hI Sf k p₀ Rm := by
  unfold arrErr arrErr3
  have h1 := hiErr_nonneg Sf k
  have h2 := (Is (k + Sf.N₀)).P.gs_pos
  have h3 := (hi_scale hI Sf k p₀).pos
  have h4 : 0 ≤ (Is (k + Sf.N₀)).P.gs * Rm / hiS hI Sf k p₀ :=
    div_nonneg (mul_nonneg h2.le (by linarith)) h3.le
  have h5 : Rm ≤ Rm ^ 3 := by
    have h5a : 1 ≤ Rm ^ 2 := by nlinarith
    have h5b : Rm ^ 3 = Rm * Rm ^ 2 := by ring
    nlinarith
  have h6 : (Is (k + Sf.N₀)).P.gs * Rm / hiS hI Sf k p₀ ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 3 / hiS hI Sf k p₀ :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h5 h2.le) h3.le
  refine ⟨by linarith, by linarith, by linarith⟩

end Approx
end EinsteinSmallDiameter
