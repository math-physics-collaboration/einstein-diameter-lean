import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux7
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrude

/-!
# M1 clause lemmas: readings of `φ_app` in the core charts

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

/-- **M1-H3 (`CoreCharts` reading, honest model).** `‖s⁻³Φ^*φ_app − coreReading‖_{C^{1,α}(B(0,1/2))} ≤ ε`.
Plan: `s⁻³Φ^*φ_prod = dt¹²³ + κ² Σ dtⁱ ∧ chartY^*Wᵢ` up to the group-law terms `O(m̃ s R) ≲ (g_s/L_T) R` (`nMul`, `nScale`:
`λ¹(d(n·nScale(s t))) = s(dt¹ + O(s/(L₂L₃))·t)`), with the convention of `core_bridge` (`φ_prod` of `Approx`, `phiProd`, against
L2's `coreReading`); `φ_app − φ_prod = m̃φ₁ + a_Fλ¹²³` on `{g_s r_Y < r_c}` small with derivatives at scale `ρ ≥ g_s`
(the torsion theorem for the approximate solution), and `s/ρ ≤ 1/κ ≤ R` turns the two derivatives into a factor `R²`: `C(ε_N log(1/ε_N)) R² ≤ C coErr` for
`R ≤ coRX = (L_T/g_s)^{1/8}`. `chartY` bounds from `GoodChartY`. -/
theorem coH_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
      ∀ ε : ℝ, Cr * coErr Sf k ≤ ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          holderENormOn 1 α₀ (ball 0 (1 / 2))
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p) ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) (Sf.datum hI k).φ p - coreReading (coMH hI Sf Yc k F q chartY hc) y p) ≤
              ENNReal.ofReal ε := by
  exact CoreReadingA7.coH_reading' hI hF Yc hY C K Kt Cp

/-- **M1-C3 (reading, crude model).** As M1-H3, but the `Y`-part of `Φ` factors through the ray
(`yCollapse`), so `Φ^*Wᵢ`-terms vanish, while `coreReading (coMC R)` has `(1/R)² chartY^*Wᵢ`: difference `≤ Cy'/R² ≤ ε`
using `Cq ≤ R ε` (`R ≥ 1`); the `φ_app − φ_prod` terms as in M1-H3 (`ρ ≥ g_s(R₁+1)/(κR)` on the chart, `s/ρ ≤ R`).
`|D yCollapse| ≲ 1/(κR)`, so `|dΦ| ≲ s`. -/
theorem coC_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cr : ℝ) (Cq : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
      ∀ ε : ℝ, Cr * coErr Sf k ≤ ε → Cq ≤ R * ε →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          holderENormOn 1 α₀ (ball 0 (1 / 2))
            (fun p ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) (Sf.datum hI k).φ p - coreReading (coMC Yc chartY hc R) y p) ≤
              ENNReal.ofReal ε := by
  exact coC_reading' hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
