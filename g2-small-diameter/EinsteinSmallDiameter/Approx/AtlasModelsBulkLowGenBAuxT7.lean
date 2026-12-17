import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT6
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT5

/-!
# `loV_realize'`, `loIV_realize'`

The statements of `loV_realize`, `loIV_realize`: the extra hypothesis `128 * Cd * τ * R ≤ 1` (`Cd` the constant of the
lemma, `R` the model size) is needed because the half ball must stay inside the chart ball of `g v` after the fibre
displacement `≤ 4 L_T/s ≤ 4 τ` of the deck realisation (see `AtlasModelsBulkLowGenBAuxT6`). Proved from `trhG_realize_gen'`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem loV_realize' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R → 128 * Cd * τ * R ≤ 1 →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ g ∈ (hiMV hI Sf k p₀).allowed, g.toFun v ∈ (hiMV hI Sf k p₀).Adm R → ‖g.toFun v - v‖ ≤ R →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMV hI Sf k p₀).rad v / 2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball v ((hiMV hI Sf k p₀).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMV hI Sf k p₀).rad v / 2)) := by
  obtain ⟨N₁, Cd, H⟩ := trhG_realize_gen' hI hF
  exact ⟨N₁, Cd, fun Sf hT k p₀ R hR1 hR2 τ hτ hτR ε hε =>
    H Sf hT.2.2.2 k p₀ (hiMV hI Sf k p₀) R (trh_model_V _ _ _ _ R)
      (by linarith [four_lt_modelRlo Yc.ah]) hR2 τ hτ hτR ε hε⟩

theorem loIV_realize' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) → 128 * Cd * τ * (min R (modelS t)) ≤ 1 →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, g.toFun v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) → ‖g.toFun v - v‖ ≤ (min R (modelS t)) →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (g.toFun v) (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε ∧
            ContDiffOn ℝ 2 τ (ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2)) := by
  obtain ⟨N₁, Cd, H⟩ := trhG_realize_gen' hI hF
  refine ⟨N₁, Cd, fun Sf hT k p₀ t ht _ hne R hR1 hR2 τ hτ hτR ε hε => ?_⟩
  have hR : 2 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  exact H Sf hT.2.2.2 k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))
    (trh_model_IV _ _ _ _ ht hne hR) (le_min hR (trh_modelS_ge ht)) ((min_le_left _ _).trans hR2) τ hτ hτR ε hε

end Approx
end EinsteinSmallDiameter
