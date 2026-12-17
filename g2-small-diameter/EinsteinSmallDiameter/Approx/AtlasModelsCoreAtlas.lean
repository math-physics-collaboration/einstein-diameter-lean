import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux5

/-!
# M1 clause lemmas: compatibility with the scale atlas (A8)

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

/-- **M1-A ((A8) `CoreAtlasCompat` for both core models, one pair `r₂, CA`).** For `r ≤ m.κ`:
honest: `ρ(Φ p)/s = κ max(r_Y, 1) ≥ κ = m.κ ≥ r`; crude: `ρ(Φ p)/s = hHat(r_Y)/R ≥ (R₁ + 1)/R ≥ m.κ ≥ r` (this is why the
collapsed stretch is used). `|dΦ| ≤ C s` (N-directions `s`, `Y`-directions `g_s|D chartY| ≤ C g_s ≤ C s`, crude
`g_s/(κR)·C ≤ C s`), so `τ = raw_z⁻¹ ∘ Φ` has `|Dτ| ≤ C/r`; `r₂ r = c c₀ r`, `CA r = C/r³` (`C` from `A`, `c₀`, `Cy`); route of
`transition_of_rawChart`. -/
theorem co_atlas (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∃ cX > 0, ∀ c₀ ∈ Set.Ioc 0 cX, ∀ A : ℝ, 0 < A → ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧
        ∀ G : HGeometry (Sf.datum hI) α₀, G.c₀ = c₀ →
        (∀ k (x : (Sf.datum hI k).M), ∃ raw, RawChart (Sf.datum hI k) c₀ A x ((G.atlas k).chart x) raw) →
        (∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          1 ≤ coK hI Sf k F q * R →
          CoreAtlasCompat (G.atlas k) (coPsiH hI Sf Yc hY k F q) (coMH hI Sf Yc k F q chartY hc) R r₂ CA) ∧
        (∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
          coK hI Sf k F q * R < 1 →
          CoreAtlasCompat (G.atlas k) (coPsiC hI Sf Yc hY k F q R) (coMC Yc chartY hc R) R r₂ CA) := by
  exact co_atlas' hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
