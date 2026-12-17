import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAtlasAux3

/-!
# M4 clause lemmas: compatibility with the scale atlas (A8)

Generic transition lemma from raw charts.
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

/-- **M4-V10/IV10 ((A8) for both models, one pair `r₂, CA`).** For `r ≤ rad v`, `p ∈ B(v, rad v/2)`,
`z = Ψ_v p`: `τ = raw_z⁻¹ ∘ Ψ_v` near `p` (`raw_z` the raw chart of the atlas chart at `z`, hypothesis; local inverse on
`B(0, 2c₀)`, its differential `≍ ρ(z)`), with `ρ(z)/s ≥ dInf(p) − C hiErr ≥ rad v ≥ r` (M4-V3: `dist(p, L) ≥ 3 rad v/2`, cap
`≥ 1`), so `|Dτ| ≤ C/r`, `τ(B(p, r₂ r)) ⊆ B(0, c₀)` for `r₂ r = c c₀ r`, `‖τ‖_{C^{2,α}} ≤ CA r = C/r³` (`C` from `A`, `c₀`);
route of `transition_of_rawChart` (`AtlasTransGeneric`, `raw_lift'`). -/
theorem hi_atlas (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        (∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
          ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
          FlatAtlasCompat (G.atlas k) (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R r₂ CA) ∧
        (∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
          ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
          FlatAtlasCompat (G.atlas k) (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) r₂ CA) := by
  exact hi_atlas' hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
