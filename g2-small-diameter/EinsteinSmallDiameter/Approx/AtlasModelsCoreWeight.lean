import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreWeightAux1

/-!
# M1 clause lemmas: weights of the core charts

Notation (`AtlasModelsCoreCtx.lean`): `x = Sf.coreMapD hI k F q`, `s = coS`, `κ = coK = g_s/s`; honest model `coMH`
(`1 ≤ κR`), crude model `coMC R` (`κR < 1`); charts `coPsiH`, `coPsiC R`; base points `coY0H`, `coY0C R`.
Tail form; the atlas constant `Cy` is quantified BEFORE the threshold and the constants (they may depend on it); size range
`modelRlo ≤ R ≤ coRX Sf k`; errors `ε ≥ C·coErr Sf k` (crude: also `Cq ≤ R ε`, the growth condition `R ε ≥ Cre`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M1-H4 (weight, honest model).** EXACT: `ρ(Φ p) = min(max(g_s r_Y, g_s), L_b) = g_s max(r_Y, 1)`
(`coreMap_radius`, `g_s(R + Cy) ≤ L_b`), so `ρ(Φ p)/s = κ max(r_Y(chartY y (wProj p)), 1)` and the difference is `0 ≤ ε`
(`Cw` any non-negative constant; `coErr ≥ 0`). -/
theorem coH_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
      ∀ ε : ℝ, Cw * coErr Sf k ≤ ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ∀ p ∈ ball (0 : E7) (1 / 2), |(Sf.datum hI k).ρ ((fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p) ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) p) / (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) -
            (coMH hI Sf Yc k F q chartY hc).κ * max (Yc.ah.r ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) 1| ≤ ε := by
  exact CoreBaseAux.coH_weight_full hI hF Yc hY C K Kt Cp

/-- **M1-C4 (weight, crude model).** `ρ(Φ p)/s = κ·(1/(κR)) hHat(r') = hHat(r')/R` with
`r' = r_Y(chartY y (wProj p))` (`r_Y ∘ yRay = id` on `(R₁, ∞)`), target `max(r', 1)/R`; `|hHat r' − max(r', 1)| ≤ R₁ + 2`, so
the error is `≤ (R₁ + 2)/R ≤ ε` when `Cq ≥ R₁ + 2`. -/
theorem coC_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cw : ℝ) (Cq : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
      ∀ ε : ℝ, Cw * coErr Sf k ≤ ε → Cq ≤ R * ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ∀ p ∈ ball (0 : E7) (1 / 2), |(Sf.datum hI k).ρ ((fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) p) / (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) -
            (coMC Yc chartY hc R).κ * max (Yc.ah.r ((coMC Yc chartY hc R).chartY y (wProj p))) 1| ≤ ε := by
  exact CoreBaseAux.coC_weight_full hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
