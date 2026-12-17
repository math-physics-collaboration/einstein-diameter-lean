import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.AtlasCptAux1
import EinsteinSmallDiameter.Approx.AtlasPartsAux4
import EinsteinSmallDiameter.Approx.AtlasPartsAux5

/-!
# Raw charts: proof of `good_of_rawChart` (R1)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `C³` on the double ball controls `C^{2,α}` on the ball of radius `c₀ ≤ 1` (factor `3`). -/
theorem agr_c3_c2 {α : ℝ≥0} (hα : α ≤ 1) {c₀ : ℝ} (hc1 : c₀ ≤ 1) {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E7 → F} (hf : ContDiffOn ℝ 3 f (ball (0 : E7) (2 * c₀))) (hc : 0 < c₀) :
    holderENormOn 2 α (ball (0 : E7) c₀) f ≤ 3 * holderENormOn 3 0 (ball (0 : E7) (2 * c₀)) f := by
  have hsub : ball (0 : E7) c₀ ⊆ ball (0 : E7) (2 * c₀) := ball_subset_ball (by linarith)
  have hd2 : DifferentiableOn ℝ (iteratedFDeriv ℝ 2 f) (ball (0 : E7) (2 * c₀)) := by
    intro x hx
    have hO : IsOpen (ball (0 : E7) (2 * c₀)) := isOpen_ball
    exact ((hf.contDiffAt (hO.mem_nhds hx)).differentiableAt_iteratedFDeriv
      (m := 2) (by norm_num)).differentiableWithinAt
  have hH := eHolderNorm_le_two_mul_sup_fderiv (α := α) hα (c := (0 : E7)) (r := c₀) hc1
    (hd2.mono hsub)
  have hS3 : (⨆ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ₑ) ≤
      ⨆ x ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ 3 f x‖ₑ := by
    refine iSup₂_le fun x hx => ?_
    have h := norm_fderiv_iteratedFDeriv (𝕜 := ℝ) (f := f) (x := x) (n := 2)
    have e : ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ₑ = ‖iteratedFDeriv ℝ 3 f x‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, h]
    rw [e]
    exact le_iSup₂ (f := fun y (_ : y ∈ ball (0 : E7) (2 * c₀)) => ‖iteratedFDeriv ℝ 3 f y‖ₑ) x (hsub hx)
  have hS : ∀ j ∈ Finset.range 3, (⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ) ≤
      ⨆ x ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ j f x‖ₑ := fun j _ =>
    iSup₂_le fun x hx => le_iSup₂ (f := fun y (_ : y ∈ ball (0 : E7) (2 * c₀)) =>
      ‖iteratedFDeriv ℝ j f y‖ₑ) x (hsub hx)
  have e3 : holderENormOn 3 0 (ball (0 : E7) (2 * c₀)) f =
      (∑ j ∈ Finset.range 3, ⨆ x ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ j f x‖ₑ) +
      (⨆ x ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ 3 f x‖ₑ) +
      eHolderNorm 0 ((ball (0 : E7) (2 * c₀)).domRestrict (iteratedFDeriv ℝ 3 f)) := by
    unfold holderENormOn
    rw [Finset.sum_range_succ]
  have e2 : holderENormOn 2 α (ball (0 : E7) c₀) f =
      (∑ j ∈ Finset.range 3, ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ) +
      eHolderNorm α ((ball (0 : E7) c₀).domRestrict (iteratedFDeriv ℝ 2 f)) := rfl
  have h1 := Finset.sum_le_sum hS
  rw [e2, e3]
  generalize (∑ j ∈ Finset.range 3, ⨆ x ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ j f x‖ₑ) = S2 at *
  generalize (⨆ x ∈ ball (0 : E7) (2 * c₀), ‖iteratedFDeriv ℝ 3 f x‖ₑ) = T at *
  generalize eHolderNorm 0 ((ball (0 : E7) (2 * c₀)).domRestrict (iteratedFDeriv ℝ 3 f)) = H
  generalize (∑ j ∈ Finset.range 3, ⨆ x ∈ ball (0 : E7) c₀, ‖iteratedFDeriv ℝ j f x‖ₑ) = S1 at *
  generalize (⨆ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ₑ) = T1 at *
  generalize eHolderNorm α ((ball (0 : E7) c₀).domRestrict (iteratedFDeriv ℝ 2 f)) = H1 at *
  calc S1 + H1 ≤ S2 + 2 * T := add_le_add h1 (hH.trans (by gcongr))
    _ ≤ 3 * (S2 + T + H) := by
        calc S2 + 2 * T ≤ 3 * S2 + 3 * T + 3 * H := by
              have : S2 ≤ 3 * S2 := by
                calc S2 = 1 * S2 := (one_mul _).symm
                  _ ≤ 3 * S2 := by gcongr; norm_num
              have : 2 * T ≤ 3 * T := by gcongr; norm_num
              calc S2 + 2 * T ≤ 3 * S2 + 3 * T := add_le_add ‹_› ‹_›
                _ ≤ _ := le_self_add
          _ = _ := by ring

end Approx
end EinsteinSmallDiameter
