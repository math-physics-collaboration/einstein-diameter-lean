import EinsteinSmallDiameter.Approx.ShellBoundsLeavesLocAux1
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux5

/-!
# Metric comparison from closeness of positive 3-forms (helpers of `sblt_torsion_band`)

`sbltP_pos_close1`: the degree-`1` analogue of `sblo_pos_close` (positivity and `formNorm (w+η) α ≤ 2 formNorm w α` for
covectors `α`); `sbltP_metric`: this gives `‖frame w v‖ ≤ 2‖frame (w+η) v‖` (lower metric bound of `w+η` in terms of `w`).
-/

open scoped ContDiff Manifold Topology
open Metric

namespace EinsteinSmallDiameter
namespace Approx
open Existence

theorem sbltP_pos_close1 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (w η : Alt 3), IsPositive w → formNorm w η ≤ δ₀ →
    IsPositive (w + η) ∧ ∀ α : Alt 1, formNorm (w + η) α ≤ 2 * formNorm w α := by
  obtain ⟨δ1, h1, H1⟩ := sblo_aux_near_std 1
  refine ⟨δ1 / 2, by positivity, fun w η hw hη => ?_⟩
  obtain ⟨A, rfl⟩ := hw
  have hη' : ‖pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖ ≤ δ1 / 2 := by
    rwa [formNorm_eq] at hη
  set η' := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η with hη'def
  have hlt : ‖stdPhi + η' - stdPhi‖ < δ1 := by
    rw [add_sub_cancel_left]; linarith
  have hb1 := H1 _ hlt
  have e1 : pullAlt (A : E7 →L[ℝ] E7) η' = η := by
    rw [hη'def, ← pullAlt_comp]
    have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
      ext v; simp
    rw [this, pullAlt_id]
  have e2 : pullAlt (A : E7 →L[ℝ] E7) stdPhi + η = pullAlt (A : E7 →L[ℝ] E7) (stdPhi + η') := by
    rw [sblo_aux_pullAlt_add, e1]
  have hpos' : IsPositive (stdPhi + η') := hb1.1
  refine ⟨?_, fun ζ => ?_⟩
  · rw [e2]
    exact isPositive_pullAlt hpos' A
  · have hζ : ζ = pullAlt (A : E7 →L[ℝ] E7) (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) := by
      rw [← pullAlt_comp]
      have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
        ext v; simp
      rw [this, pullAlt_id]
    rw [e2, formNorm_eq]
    conv_lhs => rw [hζ]
    rw [bfA_formNorm_natural hpos' A]
    exact hb1.2 _

theorem sbltP_metric {w w' : Alt 3} (hw : IsPositive w) (hw' : IsPositive w')
    (h : ∀ α : Alt 1, formNorm w' α ≤ 2 * formNorm w α) (v : E7) :
    ‖(frame w : E7 ≃L[ℝ] E7) v‖ ≤ 2 * ‖(frame w' : E7 ≃L[ℝ] E7) v‖ := by
  set α : Alt 1 := pcFlat w v with hα
  have h1 : formNorm w α = ‖(frame w : E7 ≃L[ℝ] E7) v‖ := cpcA_formNorm_pcFlat w v
  have h2 : formNorm w' α = ‖(frame w' : E7 ≃L[ℝ] E7) (pcSharp w' α)‖ := cpcA_formNorm_sharp w' α
  have h3 : α ![v] = ‖(frame w : E7 ≃L[ℝ] E7) v‖ ^ 2 := by
    rw [hα, cpcA_pcFlat_apply, slvMet]
    exact real_inner_self_eq_norm_sq _
  have h4 : α ![v] = inner ℝ ((frame w' : E7 ≃L[ℝ] E7) (pcSharp w' α)) ((frame w' : E7 ≃L[ℝ] E7) v) := by
    have := cpcA_pcFlat_apply w' (pcSharp w' α) v
    rw [pcFlat_pcSharp] at this
    rw [this, slvMet]
  have h5 : α ![v] ≤ formNorm w' α * ‖(frame w' : E7 ≃L[ℝ] E7) v‖ := by
    rw [h4, h2]
    exact real_inner_le_norm _ _
  have h6 := h α
  rw [h1] at h6
  have hn : 0 ≤ ‖(frame w : E7 ≃L[ℝ] E7) v‖ := norm_nonneg _
  have hn' : 0 ≤ ‖(frame w' : E7 ≃L[ℝ] E7) v‖ := norm_nonneg _
  rw [h3] at h5
  by_cases hz : ‖(frame w : E7 ≃L[ℝ] E7) v‖ = 0
  · rw [hz]; linarith
  · have hpos : 0 < ‖(frame w : E7 ≃L[ℝ] E7) v‖ := lt_of_le_of_ne hn (Ne.symm hz)
    have : ‖(frame w : E7 ≃L[ℝ] E7) v‖ ^ 2 ≤ 2 * ‖(frame w : E7 ≃L[ℝ] E7) v‖ * ‖(frame w' : E7 ≃L[ℝ] E7) v‖ := by
      calc _ ≤ formNorm w' α * ‖(frame w' : E7 ≃L[ℝ] E7) v‖ := h5
        _ ≤ (2 * ‖(frame w : E7 ≃L[ℝ] E7) v‖) * ‖(frame w' : E7 ≃L[ℝ] E7) v‖ := by gcongr
    nlinarith

end Approx
end EinsteinSmallDiameter
