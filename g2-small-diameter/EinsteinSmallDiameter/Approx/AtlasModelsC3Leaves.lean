import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC10
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux8

/-!
# `C³` bounds of the model-chart readings

Lemmas consumed by `hi_atlas` and `co_atlas` (`transition_of_modelChart` of `AtlasModelsTransAux3.lean`): the
reading `f = ρ(x)⁻³ Ψ^*φ` of a model chart is `C³`, positive, with metric bounded below, and its derivatives of order `j ≤ 3`
are bounded by an absolute constant `Cc` (before the family; the same for every member, point, size). They sit next to the
`C^{1,α}` reading lemmas (`hiV_reading`, `hiIV_reading`, `coH_reading`), whose proofs give them from the order-3 jets
(`AtlasBulkThetaAux*`, `cvr_theta_gen`, `cvr_cF_gen`; `cvr_phi_gen` for `r ≤ cB` only: a chart ball of radius `rad v ≤ 1` is
covered by chart balls of radius `cB` after re-centring, or the proof of `cvr_phi_gen` extended to `r ≤ 1` since closeness to
`stdPhi` is already known).

* Bulk (`hiV_reading_c3`, `hiIV_reading_c3`): on `B(v, rad v)` (`rad v ≤ 1`), absolute bounds.
* Core, honest model (`coH_reading_c3`): the metric of the reading is `dt² + κ² g_Y`, NOT bounded below by an absolute constant
  (`κ ≥ 1/R` may be small), so the clause is stated for the chart rescaled in the `Y`-directions,
  `Φ'(u) = Ψ(t₀ + tProj u, chartY y (κ⁻¹ wProj u))` (reading `≈ dt¹²³ + Σ dtⁱ ∧ Wᵢ(κ⁻¹w')`, metric `≈ std`), on the
  cylinder `{|t| < 1/2, |w'| < κ/2}` (⊂ `B(0, 1/2)` in the original coordinates), with the scale-invariant derivative bound
  `κ^j ‖D^j f‖ ≤ Cc` (derivatives in `w'` of `Wᵢ(κ⁻¹ w')` cost `κ⁻¹`).
* Core, crude model: NOT stated: the crude chart `yCollapse` has rank `4` (the `Y`-part factors through a ray), so its reading
  is degenerate (`dt¹²³`), there is no `isometry_transfer'` route.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Construction.AHEndModel

variable {Is : ℕ → ConstructionInput}

/-- **C3-V (`C³` bound of the readings, capped model).** -/
theorem hiV_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R,
          ContDiffOn ℝ 3 (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) (ball v ((hiMV hI Sf k p₀).rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v), ‖iteratedFDeriv ℝ j (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
          (∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
            IsPositive (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  exact hiC_hiV_reading_c3 hI hF Yc hY C K Kt Cp

/-- **C3-IV (`C³` bound of the readings, coarse model).** -/
theorem hiIV_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)),
          ContDiffOn ℝ 3 (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) (ball v ((hiMIV hI Sf k p₀ t hne).rad v)) ∧
          (∀ j ≤ 3, ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v), ‖iteratedFDeriv ℝ j (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) p‖ ≤ Cc) ∧
          (∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
            IsPositive (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p) w‖ ^ 2) := by
  exact hiC_hiIV_reading_c3 hI hF Yc hY C K Kt Cp

/-- **C3-H (`C³` bound of the readings, honest core model; chart rescaled in the `Y`-directions).** With
`κ = coK`, `Φ'(u) = Ψ(t₀ + tProj u, chartY y (κ⁻¹ • wProj u))`, `f = ρ(x)⁻³ Φ'^*φ`: on the cylinder
`{u | ‖tProj u‖ < 1/2 ∧ ‖wProj u‖ < κ/2}`: `f` is `C³`, `κ^j ‖D^j f‖ ≤ Cc` (`j ≤ 3`), `f` is positive with metric `≥ Cc⁻¹`. -/
theorem coH_reading_c3 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ (N₁ : ℕ) (Cc : ℝ), 1 ≤ Cc ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContDiffOn ℝ 3 (fun u : E7 ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) {u | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2} ∧
          (∀ j ≤ 3, ∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2},
            ‖iteratedFDeriv ℝ j (fun u : E7 ↦ ((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) u‖ * coK hI Sf k F q ^ j ≤ Cc) ∧
          (∀ u ∈ {u : E7 | ‖tProj u‖ < 1 / 2 ∧ ‖wProj u‖ < coK hI Sf k F q / 2},
            IsPositive (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) ∧
            ∀ w : E7, Cc⁻¹ * ‖w‖ ^ 2 ≤ ‖frame (((Sf.datum hI k).ρ (Sf.coreMapD hI k F q))⁻¹ ^ 3 • chartReading (fun u : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj u) (chartY y ((coK hI Sf k F q)⁻¹ • wProj u))) (Sf.datum hI k).φ u) w‖ ^ 2) := by
  exact CoreReadingA8.coH_reading_c3' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
