import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiLeaves

/-!
# M4 clause lemmas: chart compatibility (A4)

Gauge transitions `(v⁰ + s⁻¹f(v), v)` between radial gauges ((B3)).
Notation: `x = Sf.bulkMapD hI k p₀`, `s = hiS hI Sf k p₀ = ρ(x)`, `I = Is (k + Sf.N₀)`; `hiMV` (capped type (v)),
`hiMIV t hne` (coarse type (iv), window `hiW t`), `hiPsi m R` (charts `mdlPsi`), all in `AtlasModelsBulkHighCtx.lean`.
Every lemma has the tail form of `models_bulkHigh` (threshold `N₁` and constants chosen before the family), the size range
`modelRlo ≤ R ≤ hiRX Sf k` (coarse models: size `min R (modelS t)`, regime `s/L_b < hiC1 t`), and error `ε ≥ C · hiErr Sf k`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M4-V9 ((A4), capped model).** For admissible `v, w` and `p` in both half-balls: on
`B(p, min(rad v, rad w)/4)` (inside both radius-`rad` balls, where both charts are plain flow charts) `τ = Ψ_w⁻¹ ∘ Ψ_v` is
`(v⁰ + s⁻¹f(v) + c, v + O(m̃ s))` (BCH in the fibre directions, gauge difference in the circle direction), `‖τ − id‖_{C²} ≤
C hiErr` after choosing the circle deck shift so that the constant `c` is `≤ 2πg_s/s`; `ContDiffOn` from the flow charts. -/
theorem hiV_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cc * hiErr Sf k ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R ε := by
  exact trh_hiV_compat hI hF Yc hY C K Kt Cp

/-- **M4-IV9 ((A4), coarse model).** As M4-V9. -/
theorem hiIV_compat (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cc * hiErr Sf k ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) ε := by
  exact trh_hiIV_compat hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
