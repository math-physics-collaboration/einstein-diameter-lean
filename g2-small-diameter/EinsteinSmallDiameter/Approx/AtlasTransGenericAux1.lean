import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.AtlasCptAux1

/-!
# Jets of the squash `sqBall` (R2; lemma `sqBall_jets` of `AtlasTransGeneric`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- The squash vanishes outside the ball of radius `2r`. -/
theorem atg_sqBall_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ} (hr : 0 < r) {v : E}
    (hv : 2 * r < ‖v‖) : sqBall r v = 0 := by
  unfold sqBall
  have h : 2 ≤ ‖v‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

theorem atg_sqBall_compact (c₀ : ℝ) (hc : 0 < c₀) : HasCompactSupport (fun w : E7 ↦ sqBall c₀ w) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E7) (2 * c₀)) ?_
  intro v hv
  by_contra h
  rw [mem_closedBall, dist_zero_right, not_le] at h
  exact hv (atg_sqBall_zero hc h)

/-- **Lemma T1.** -/
theorem sqBall_jets' (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ j ≤ 3, ∀ v : E7, ‖iteratedFDeriv ℝ j (fun w : E7 ↦ sqBall c₀ w) v‖ ≤ L) ∧
      ∀ v w : E7, ‖sqBall c₀ v - sqBall c₀ w‖ ≤ L * ‖v - w‖ := by
  have hs : ContDiff ℝ ∞ (fun w : E7 ↦ sqBall c₀ w) := acpt_sqBall_contDiff c₀
  have hcs := atg_sqBall_compact c₀ hc
  have hb : ∀ j : ℕ, ∃ B : ℝ, ∀ v : E7, ‖iteratedFDeriv ℝ j (fun w : E7 ↦ sqBall c₀ w) v‖ ≤ B := by
    intro j
    have hc' : Continuous (iteratedFDeriv ℝ j (fun w : E7 ↦ sqBall c₀ w)) :=
      hs.continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨B, hB⟩ := (hc'.norm).bounded_above_of_compact_support (hcs.iteratedFDeriv j).norm
    exact ⟨B, fun v => by simpa using hB v⟩
  choose B hB using hb
  set L : ℝ := 1 + |B 0| + |B 1| + |B 2| + |B 3| with hL
  have hl : ∀ j ≤ 3, ∀ v : E7, ‖iteratedFDeriv ℝ j (fun w : E7 ↦ sqBall c₀ w) v‖ ≤ L := by
    intro j hj v
    have h0 : 0 ≤ |B 0| := abs_nonneg _
    have h1 : 0 ≤ |B 1| := abs_nonneg _
    have h2 : 0 ≤ |B 2| := abs_nonneg _
    have h3 : 0 ≤ |B 3| := abs_nonneg _
    interval_cases j
    · linarith [hB 0 v, le_abs_self (B 0)]
    · linarith [hB 1 v, le_abs_self (B 1)]
    · linarith [hB 2 v, le_abs_self (B 2)]
    · linarith [hB 3 v, le_abs_self (B 3)]
  have hL1 : 1 ≤ L := by
    have h0 := abs_nonneg (B 0)
    have h1 := abs_nonneg (B 1)
    have h2 := abs_nonneg (B 2)
    have h3 := abs_nonneg (B 3)
    rw [hL]; linarith
  refine ⟨L, hL1, hl, ?_⟩
  intro v w
  have hd : Differentiable ℝ (fun w : E7 ↦ sqBall c₀ w) := hs.differentiable (by simp)
  have hfd : ∀ u : E7, ‖fderiv ℝ (fun w : E7 ↦ sqBall c₀ w) u‖ ≤ L := by
    intro u
    have := hl 1 (by norm_num) u
    rwa [norm_iteratedFDeriv_one] at this
  have hL0 : 0 ≤ L := le_trans (norm_nonneg _) (hl 0 (by norm_num) 0)
  have := (lipschitzWith_of_nnNorm_fderiv_le (C := ⟨L, hL0⟩) hd
    (fun u => by exact_mod_cast hfd u)).dist_le_mul v w
  simp only [dist_eq_norm, NNReal.coe_mk] at this
  exact this

end Approx
end EinsteinSmallDiameter
