import EinsteinSmallDiameter.Approx.AtlasModelsLeavesDefs
import EinsteinSmallDiameter.Approx.AtlasModelsCoreAssembly

/-!
# Models lemma M1: the core region

Region `RegCore`: `ρ(x) ≤ L_T/32` and `κ := g_s/ρ(x) ≥ t`.
This lemma also CHOOSES the common `Y`-atlas `chartY` of `ModelAmendments` (only core models use it).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M1 (type (i) of the blow-up models lemma in threshold form, region `RegCore`).** Tail form: there is `N₁` (depending on the
constants `C, K, Kt` of the approximate solutions only) such that for every family starting at `N₁ ≤ Sf.N₀` and kernel
forms `κ`, some `Y`-atlas `chartY` gives `RegionModels` on the core region.
Plan: `chartY` = unit-scale normalised charts of a finite atlas of `{r_Y ≤ 4R₁+1}` and unit-scale UNWRAPPED
end charts `endMap ∘ ghZ(x(y) + c·w_x, ψ(y) + c·w⁰)` (`PointRefChartsBase.endChartU` at unit scale; the affine `z`-chart
degenerates like `1/|z|⁴`), cut off to be smooth on `E4`. At `x = [n_x, y_x]` with `s = ρ(x)`, `κ = g_s/s ≥ t`:
* honest core if `κ R ≥ 1`: `m.κ = κ`, `Ψ(t', y) = coreMap F (nMul n_x (nScale s t'), y)`, base `y₀ = y_x`
  (`r_Y(y₀) ≤ s/g_s ≤ R`); readings: `s⁻³Φ^*φ_prod = dt¹²³ + κ² Σ dtⁱ ∧ Wᵢ` up to `O(m̃ s R)` (group law) and
  `φ_app − φ_prod = O(ε_N log)` with derivatives at scale `ρ` (the torsion theorem for the approximate solution), size condition `R ≤ RX ≲ L_T/g_s`;
* crude core if `κ R < 1`: `m.κ = 1/R`, `Ψ(t', y) = coreMap F (nMul n_x (nScale s t'), Δ_λ y)` with `λ = 1/(κR)` and `Δ_λ`
  the radial stretch `r ↦ λ r` of the end of `Y` (cone coordinates `(θ, x) ↦ (θ, λx)`), any smooth extension inside
  `{r_Y ≤ r₁}`; weight error `≤ (r₁ + 1)/R ≤ ε` because `R ε ≥ Cre := r₁ + 1`, reading error `≲ 1/R² ≤ ε`.
(A8) (`CoreAtlasCompat`) from the raw atlas charts by the route of `transition_of_rawChart` (dilation by `s/ρ(z) ≤ 1/κ ≤
1/r`, hence `CA r ≈ C/r`, `r₂ r ≈ c r`). Constants depend on `A` (raw-chart constant) and `c₀` only. -/
theorem models_core (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∃ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegCore hI Sf) := by
  exact models_core' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
