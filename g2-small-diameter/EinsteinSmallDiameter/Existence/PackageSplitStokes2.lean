import EinsteinSmallDiameter.Existence.PackageSplit2Aux
import EinsteinSmallDiameter.Existence.CoreFrameAux
import EinsteinSmallDiameter.Existence.GaugeOperators

/-!
# Symmetry of the Hessian of the Hitchin functional (helper of `piK4_P_formula`)

`ps_hess_symm`: for a positive `w` and 3-forms `κ, η`: `κ ∧ Θ'_w η = η ∧ Θ'_w κ` (as top ratios),
from `Θ' = ⋆𝖲` (`fderiv_Theta_eq_star_opS`), `⋆⋆ = 1` and the self-adjointness of `𝖲 = -1 + (7/3)π₁ + 2π₇`.
-/

namespace EinsteinSmallDiameter
namespace Existence

open G2 E7

theorem ps_pi1_selfadj (a b : Alt 3) : altInner3 (pi1 a) b = altInner3 a (pi1 b) := by
  unfold pi1
  rw [altInner3_smul_left, cfa_altInner3_smul_right, cfa_altInner3_comm phi0 b]
  ring

theorem ps_altInner3_sum_right {ι : Type*} (s : Finset ι) (f : ι → Alt 3) (ζ : Alt 3) :
    altInner3 ζ (∑ i ∈ s, f i) = ∑ i ∈ s, altInner3 ζ (f i) := by
  rw [cfa_altInner3_comm, altInner3_sum_left]
  exact Finset.sum_congr rfl fun i _ => cfa_altInner3_comm _ _

theorem ps_pi7_selfadj (a b : Alt 3) : altInner3 (pi7 a) b = altInner3 a (pi7 b) := by
  unfold pi7
  rw [altInner3_sum_left, ps_altInner3_sum_right]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [altInner3_smul_left, cfa_altInner3_smul_right, cfa_altInner3_comm (iotaPsi m) b]
  ring

theorem ps_opS_std_symm (a b : Alt 3) : altInner3 a (opS b) = altInner3 b (opS a) := by
  have hS : ∀ η : Alt 3, opS η = (-1 : ℝ) • η + (7 / 3 : ℝ) • pi1 η + (2 : ℝ) • pi7 η := by
    intro η; unfold opS; module
  rw [cfa_altInner3_comm a (opS b), cfa_altInner3_comm b (opS a), hS, hS]
  simp only [altInner3_add_left, altInner3_smul_left]
  have h1 : altInner3 (pi1 b) a = altInner3 (pi1 a) b := by
    rw [ps_pi1_selfadj b a, cfa_altInner3_comm b (pi1 a)]
  have h7 : altInner3 (pi7 b) a = altInner3 (pi7 a) b := by
    rw [ps_pi7_selfadj b a, cfa_altInner3_comm b (pi7 a)]
  rw [h1, h7, cfa_altInner3_comm b a]

theorem ps_opS_symm (w : Alt 3) (κ η : Alt 3) :
    inner3φ w κ (opSφ w η) = inner3φ w η (opSφ w κ) := by
  unfold inner3φ opSφ transport3
  rw [pullAlt_symm_pullAlt, pullAlt_symm_pullAlt]
  exact ps_opS_std_symm _ _

theorem ps_star_star (w : Alt 3) (ζ : Alt 3) :
    starφ w four_add_three (starφ w three_add_four ζ) = ζ := by
  unfold starφ
  generalize frame w = A
  rw [pullAlt_symm_pullAlt, o7.formHodgeStar_formHodgeStar three_add_four four_add_three]
  have e : (-1 : ℝ) ^ (3 * 4) = 1 := by norm_num
  rw [e, one_smul]
  rw [← pullAlt_comp]
  convert pullAlt_id ζ using 2
  ext v; simp

theorem ps_hess_symm {w : Alt 3} (hw : IsPositive w) (κ η : Alt 3) :
    topRatio w (ContinuousAlternatingMap.wedge κ (fderiv ℝ Theta w η)) =
      topRatio w (ContinuousAlternatingMap.wedge η (fderiv ℝ Theta w κ)) := by
  rw [ps2_topRatio_wedge_eq_inner3φ, ps2_topRatio_wedge_eq_inner3φ, fderiv_Theta_eq_star_opS hw,
    fderiv_Theta_eq_star_opS hw, ps_star_star, ps_star_star]
  exact ps_opS_symm w κ η

end Existence
end EinsteinSmallDiameter
