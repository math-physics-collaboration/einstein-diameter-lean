import EinsteinSmallDiameter.Assembly.FormMetric

/-!
# Helpers for `ShellBoundsDiam.lean` (`app_prod_core`)

`exists_formInner_add_two_sided`: if `|η|_{g_w} ≤ δ` then `½ g_w ≤ g_{w+η} ≤ 2 g_w` (two-sided strengthening of
`Assembly.exists_formInner_add_le`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellBoundsDiamAux

open Existence Assembly

/-- Two-sided version of `exists_formInner_add_le`: `½ g_w ≤ g_{w+η} ≤ 2 g_w` when `|η|_{g_w} ≤ δ`. -/
theorem exists_formInner_add_two_sided :
    ∃ δ > 0, ∀ w η : Alt 3, IsPositive w → formNorm w η ≤ δ →
      IsPositive (w + η) ∧ ∀ v : E7,
        (1 / 2) * formInner w v v ≤ formInner (w + η) v v ∧ formInner (w + η) v v ≤ 2 * formInner w v v := by
  obtain ⟨δ₂, hδ₂, hb⟩ := exists_frame_bound
  have hcont := (contDiffAt_formInner isPositive_stdPhi).continuousAt
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.1 hcont (1 / 2) (by norm_num)
  refine ⟨min (δ₁ / 2) δ₂, lt_min (by positivity) hδ₂, fun w η hw hη => ?_⟩
  set A := frame w with hA
  have hwA : w = pullAlt (A : E7 →L[ℝ] E7) stdPhi := frame_spec hw
  set β := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η with hβ
  have hnβ : ‖β‖ ≤ min (δ₁ / 2) δ₂ := by
    rw [formNorm, ← hA] at hη
    exact hη
  have hpos : IsPositive (stdPhi + β) := (hb β (hnβ.trans (min_le_right _ _))).1
  have hηβ : η = pullAlt (A : E7 →L[ℝ] E7) β := by
    rw [hβ, ← pullAlt_comp]
    have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) =
        ContinuousLinearMap.id ℝ E7 := by ext v; simp
    rw [this, pullAlt_id]
  have hsum : w + η = pullAlt (A : E7 →L[ℝ] E7) (stdPhi + β) := by
    have h1 : pullAlt (A : E7 →L[ℝ] E7) stdPhi + pullAlt (A : E7 →L[ℝ] E7) β =
        pullAlt (A : E7 →L[ℝ] E7) (stdPhi + β) := by ext v; rfl
    rw [hηβ, ← h1, ← hwA]
  refine ⟨hsum ▸ Assembly.isPositive_pullAlt hpos A, fun v => ?_⟩
  have hdist : dist (stdPhi + β) stdPhi < δ₁ := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact lt_of_le_of_lt hnβ (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  have hd := hball hdist
  rw [dist_eq_norm] at hd
  have hw2 : formInner w v v = ‖A v‖ ^ 2 := by
    conv_lhs => rw [hwA]
    rw [formInner_frame A v v, real_inner_self_eq_norm_sq]
  have h0 : formInner stdPhi (A v) (A v) = ‖A v‖ ^ 2 := by
    have := formInner_frame (ContinuousLinearEquiv.refl ℝ E7) (A v) (A v)
    simp only [ContinuousLinearEquiv.refl_apply, ContinuousLinearEquiv.coe_refl', pullAlt_id,
      real_inner_self_eq_norm_sq] at this
    exact this
  have h1 : |formInner (stdPhi + β) (A v) (A v) - formInner stdPhi (A v) (A v)| ≤ 1 / 2 * ‖A v‖ ^ 2 := by
    have e : formInner (stdPhi + β) (A v) (A v) - formInner stdPhi (A v) (A v) =
        (formInner (stdPhi + β) - formInner stdPhi) (A v) (A v) := rfl
    rw [e]
    calc |((formInner (stdPhi + β) - formInner stdPhi) (A v)) (A v)|
        ≤ ‖((formInner (stdPhi + β) - formInner stdPhi) (A v)) (A v)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖(formInner (stdPhi + β) - formInner stdPhi) (A v)‖ * ‖A v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖formInner (stdPhi + β) - formInner stdPhi‖ * ‖A v‖ * ‖A v‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 / 2 * ‖A v‖ * ‖A v‖ := by gcongr
      _ = 1 / 2 * ‖A v‖ ^ 2 := by ring
  rw [hsum, formInner_pullAlt hpos A, hw2]
  rw [h0] at h1
  have := abs_le.1 h1
  constructor <;> nlinarith [sq_nonneg ‖A v‖]

end ShellBoundsDiamAux

end Approx
end EinsteinSmallDiameter
