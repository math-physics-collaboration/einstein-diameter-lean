import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenBAuxT4
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowGenAAux1
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiLeaves

/-!
# `loV_compat`, `loIV_compat`, `loV_coinc`, `loIV_coinc`

From the `HiGen` copies `k1G_compat_gen`, `k2G_main` (`AtlasModelsBulkLowGenBAuxT3/T4`) and the model facts `trh_model_V`,
`trh_model_IV`, `trh_hcl_IV` of `AtlasModelsTransHiLeaves` (none uses a regime hypothesis). The transition error is `C hiErr`,
`≤ C (hiErr + τ)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem loB_err_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {τ X C ε : ℝ} (hg : HiGen hI Sf k p₀ τ X) (h : max C 0 * (hiErr Sf k + τ) ≤ ε) : C * hiErr Sf k ≤ ε := by
  have hτ := lg_tau_pos hI Sf k p₀ hg
  have hE := hiErr_nonneg Sf k
  refine le_trans ?_ h
  calc C * hiErr Sf k ≤ max C 0 * hiErr Sf k := mul_le_mul_of_nonneg_right (le_max_left _ _) hE
    _ ≤ max C 0 * (hiErr Sf k + τ) := mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)

theorem loV_compat' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cc * (hiErr Sf k + τ) ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) (hiMV hI Sf k p₀) R ε := by
  obtain ⟨N₁, Cc, H⟩ := k1G_compat_gen hI hF
  exact ⟨N₁, max Cc 0, fun Sf hT k p₀ R hR1 hR2 τ hτ ε hε =>
    H Sf hT.2.2.2 k p₀ (hiMV hI Sf k p₀) R (trh_model_V _ _ _ _ R)
      (by linarith [four_lt_modelRlo Yc.ah]) hR2 τ hτ ε (loB_err_le hI Sf k p₀ hτ hε)⟩

theorem loIV_compat' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cc : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cc * (hiErr Sf k + τ) ≤ ε →
        ChartCompat (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) (hiMIV hI Sf k p₀ t hne) (min R (modelS t)) ε := by
  obtain ⟨N₁, Cc, H⟩ := k1G_compat_gen hI hF
  refine ⟨N₁, max Cc 0, fun Sf hT k p₀ t ht _ hne R hR1 hR2 τ hτ ε hε => ?_⟩
  have hR : 2 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  exact H Sf hT.2.2.2 k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))
    (trh_model_IV _ _ _ _ ht hne hR) (le_min hR (trh_modelS_ge ht)) ((min_le_left _ _).trans hR2) τ hτ ε
    (loB_err_le hI Sf k p₀ hτ hε)

theorem loV_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ R →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ w ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v / 2),
          ∀ q ∈ ball w ((hiMV hI Sf k p₀).rad w / 2), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w q →
          ∃ g ∈ (hiMV hI Sf k p₀).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4), (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) w (τ p') = (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMV hI Sf k p₀).rad v) ((hiMV hI Sf k p₀).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cd, H⟩ := k2G_main hI hF
  exact ⟨N₁, max Cd 0, fun Sf hT k p₀ R hR1 hR2 τ hτ ε hε =>
    H Sf hT.2.2.2 k p₀ (hiMV hI Sf k p₀) R (trh_model_V _ _ _ _ R)
      (by linarith [four_lt_modelRlo Yc.ah]) hR2 τ hτ (fun g hg _ _ _ => hg) ε (loB_err_le hI Sf k p₀ hτ hε)⟩

theorem loIV_coinc' (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cd : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ τ : ℝ, HiGen hI Sf k p₀ τ (min R (modelS t)) →
      ∀ ε : ℝ, Cd * (hiErr Sf k + τ) ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ w ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v / 2),
          ∀ q ∈ ball w ((hiMIV hI Sf k p₀ t hne).rad w / 2), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w q →
          ∃ g ∈ (hiMIV hI Sf k p₀ t hne).allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4), (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) w (τ p') = (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p') ∧
            holderENormOn 2 0 (ball p (min ((hiMIV hI Sf k p₀ t hne).rad v) ((hiMIV hI Sf k p₀ t hne).rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal ε := by
  obtain ⟨N₁, Cd, H⟩ := k2G_main hI hF
  refine ⟨N₁, max Cd 0, fun Sf hT k p₀ t ht hct hne R hR1 hR2 τ hτ ε hε => ?_⟩
  have hR : 2 ≤ R := by linarith [four_lt_modelRlo Yc.ah]
  exact H Sf hT.2.2.2 k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))
    (trh_model_IV _ _ _ _ ht hne hR) (le_min hR (trh_modelS_ge ht)) ((min_le_left _ _).trans hR2) τ hτ
    (trh_hcl_IV _ _ _ (hi_scale hI Sf k p₀) ht hct R) ε (loB_err_le hI Sf k p₀ hτ hε)

end Approx
end EinsteinSmallDiameter
