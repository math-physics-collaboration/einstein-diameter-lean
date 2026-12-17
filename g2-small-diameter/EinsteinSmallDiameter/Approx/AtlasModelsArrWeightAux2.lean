import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux2

/-!
# Array charts: centre, flow domain, base points

* `arrG_chart`: for admissible `v` the centre lies over `arrPt v`, the chart flow along `afVec F u`,
  `‖u‖ ≤ 37/20 · rad v` (the reach of the squash `sqBall(13/10 · rad v)`, `arrG_sqBall_norm`), exists on `[0, 1]`, ends at
  radius `≥ 3R`, and its end point lies over `arrPt(v + u + e)` with `‖e‖ ≤ Cg (L_T/L_b) ‖u‖`.
* `arrW_dInf`: the array model is uncapped, `dInf = dist(·, L)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- The array model is uncapped. -/
theorem arrW_dInf (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (hP : P.L2 = P.L3) (p : E7) :
    (mdlArr P fr s hs hP).dInf p = infDist p (mdlArr P fr s hs hP).L := rfl

/-- **The array chart flows.** Tail form. For admissible `v`:
(i) `π(c_v) = arrPt v`; for `‖u‖ ≤ 37/20 · rad v`: (ii) the flow of `hVec(s · v16(afVec F u))` from `c_v` exists on `[0, 1]`;
(iii) its end point has `rmin ≥ 3R`; (iv) it lies over `arrPt(v + u + e)`, `‖e‖ ≤ Cg (L_T/L_b) ‖u‖`.
Proof plan: (i) `arrG_centre` with `R < rmin(arrPt v)` from `arrG_rmin` (`dist(v, L) ≥ 1/Rm`, `s ≥ 50 R Rm`), `π(p₀) = arrPt 0`
from the frame (`ArrFrameAt`, `arrPt 0 = Φ_F(hExpAt o X) = y₀`). (iv) at time `t`: `arrG_flow_base`; bound of the factor:
`|X²|, |X³| ≤ L₂` (frame), `|X⁴|, |X⁵| ≤ 2s` (the own plane `j = 0` realises `rmin(y₀) = s`; `arrG_rmin` at `w = 0`),
`s‖v‖ ≤ s Rm ≤ L_b/8`, `L₂ ≍ L_b` (`FamilyScales`): `4 L_T/L₂² · (…) ≤ Cg L_T/L_b`. (ii), (iii): along `t ∈ [0, 1]`,
`dist(v + t u + e_t, L) ≥ dist(v, L) − 37/20 · rad v − ‖e_t‖ ≥ (3/40 − Cg L_T/L_b) dist(v, L)` (`rad v ≤ dist(v, L)/2`), so by
`arrG_rmin` `rmin ≥ (1 − δ)(3/40 − …) s/Rm ≥ 3R` (`s ≥ 50 R Rm`, tail); flow domain by `whx_flowDomain` (closed-form base
curve at `rmin ≥ 3R > R`) and `TauCeti.ordConnected_setOf_mem_flowDomain` for `t < 1`; the base point at time `1` by
`abx_chartUp_base` (`abxBase P s y u = abxCFt P (s • v16 u) y 1`). Window: `‖v + t u + e_t‖ ≤ Rm + 2 + 1 ≤ Rm + 3`. First conjunct: the tail `Cg L_T/L_b ≤ 1/2`. -/
theorem arrG_chart (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cg : ℝ), 0 ≤ Cg ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      Cg * famRatio Sf k ≤ 1 / 2 ∧ ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        bulkProj (Is (k + Sf.N₀)).D (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) =
            arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) v ∧
        ∀ u : E7, ‖u‖ ≤ 37 / 20 * (arrM hI Sf k p₀ fr).rad v →
          (∀ t ∈ Icc (0 : ℝ) 1, (t, arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) ∈
            TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (hiS hI Sf k p₀ • v16 (afVec fr.F u)))) ∧
          3 * (Is (k + Sf.N₀)).P.R ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
            (bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀))
              (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (afVec fr.F u))) ∧
          ∃ e : E7, ‖e‖ ≤ Cg * famRatio Sf k * ‖u‖ ∧
            bulkProj (Is (k + Sf.N₀)).D (bulkChartUp (Is (k + Sf.N₀))
              (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (afVec fr.F u)) =
              arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) (v + u + e) := by
  exact arrGB_chart hI C K Kt Cp

end Approx
end EinsteinSmallDiameter
