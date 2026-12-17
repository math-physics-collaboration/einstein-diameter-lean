import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ7
import EinsteinSmallDiameter.Existence.PackageSplit2Aux2

/-!
# Helpers of `PackageSplit2.lean`: the pointwise `formNorm` estimate of `Q_w(u) - Q_w(u')`

`hq_formNorm_Q`: in the norm `|·|_w = formNorm w` (the metric of the positive form `w`), for
`|u|_w, |u'|_w ≤ r`: `w + u` positive and `|Q_w(u) - Q_w(u')|_w ≤ C (|u|_w + |u'|_w) |u - u'|_w`
(`quadratic_estimate` at the standard form `φ₀`, transported by the frame of `w`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hq_pull_symm {k : ℕ} (A : E7 ≃L[ℝ] E7) (X : Alt k) :
    pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (pullAlt (A : E7 →L[ℝ] E7) X) = X := by
  rw [← pullAlt_comp, ContinuousLinearEquiv.coe_comp_coe_symm, pullAlt_id]

theorem hq_pull_symm' {k : ℕ} (A : E7 ≃L[ℝ] E7) (X : Alt k) :
    pullAlt (A : E7 →L[ℝ] E7) (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) X) = X := by
  rw [← pullAlt_comp, ContinuousLinearEquiv.coe_symm_comp_coe, pullAlt_id]

theorem hq_isPositive_std : IsPositive stdPhi :=
  ⟨ContinuousLinearEquiv.refl ℝ E7, by simp⟩

theorem hq_formNorm_Q : ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ (w u u' : Alt 3), IsPositive w →
    formNorm w u ≤ r → formNorm w u' ≤ r →
    IsPositive (w + u) ∧ formNorm w (thetaRem w u - thetaRem w u') ≤
      C * (formNorm w u + formNorm w u') * formNorm w (u - u') := by
  obtain ⟨r, hr, C, hC, h⟩ := quadratic_estimate (K := {stdPhi}) isCompact_singleton
    (fun w hw => by rw [mem_singleton_iff] at hw; subst hw; exact hq_isPositive_std)
  refine ⟨r, hr, C, hC, fun w u u' hw hu hu' => ?_⟩
  set A : E7 ≃L[ℝ] E7 := frame w with hA
  have hwA : w = pullAlt (A : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  set û : Alt 3 := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) u with hû
  set û' : Alt 3 := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) u' with hû'
  have hfn : ∀ {k : ℕ} (X : Alt k), formNorm w X = ‖pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) X‖ :=
    fun X => rfl
  have hu1 : ‖û‖ ≤ r := by rw [← hfn]; exact hu
  have hu2 : ‖û'‖ ≤ r := by rw [← hfn]; exact hu'
  have hue : u = pullAlt (A : E7 →L[ℝ] E7) û := (hq_pull_symm' A u).symm
  have hue' : u' = pullAlt (A : E7 →L[ℝ] E7) û' := (hq_pull_symm' A u').symm
  obtain ⟨hp1, hq⟩ := h stdPhi (mem_singleton _) û û' hu1 hu2
  obtain ⟨hp2, -⟩ := h stdPhi (mem_singleton _) û' û hu2 hu1
  have hw1 : w + u = pullAlt (A : E7 →L[ℝ] E7) (stdPhi + û) := by
    rw [pullAlt_add, ← hwA, ← hue]
  refine ⟨by rw [hw1]; exact isPositive_pullAlt hp1 A, ?_⟩
  have e1 : thetaRem w u = pullAlt (A : E7 →L[ℝ] E7) (thetaRem stdPhi û) := by
    rw [← hq_thetaRem_pull hq_isPositive_std hp1 A, ← hwA, ← hue]
  have e2 : thetaRem w u' = pullAlt (A : E7 →L[ℝ] E7) (thetaRem stdPhi û') := by
    rw [← hq_thetaRem_pull hq_isPositive_std hp2 A, ← hwA, ← hue']
  have e3 : thetaRem w u - thetaRem w u' =
      pullAlt (A : E7 →L[ℝ] E7) (thetaRem stdPhi û - thetaRem stdPhi û') := by
    rw [e1, e2, pullAlt_sub]
  have e4 : u - u' = pullAlt (A : E7 →L[ℝ] E7) (û - û') := by
    rw [pullAlt_sub, ← hue, ← hue']
  rw [hfn (thetaRem w u - thetaRem w u'), e3, hq_pull_symm, hfn (u - u'), e4, hq_pull_symm, hfn u, hfn u']
  exact hq

end Existence
end EinsteinSmallDiameter
