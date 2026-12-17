import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ChartNormMain

/-!
# Squashing a ball chart into a globally smooth chart (helpers of `sblt_bulk_torsion_chart`)

A chart `Φ` smooth on the open unit ball is replaced, near a point `q` of the ball, by `Φ ∘ σ` with `σ : ℝ⁷ → ℝ⁷` smooth,
the identity on a small ball around `q` and with values in the unit ball. The chart calculus of `ChartNorm*` needs a
globally smooth chart.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

namespace SBLTAux3

/-- A smooth radial squash: the identity on `B_t`, values in `closedBall u ⊆ B_1` (`t < u < 1`). -/
theorem exists_squash {t u : ℝ} (ht : 0 < t) (htu : t < u) (hu : u < 1) :
    ∃ σ : E7 → E7, ContDiff ℝ ∞ σ ∧ (∀ v ∈ ball (0 : E7) t, σ v = v) ∧ ∀ v, σ v ∈ ball (0 : E7) 1 := by
  set a : ℝ := u ^ 2 - t ^ 2 with ha
  have hapos : 0 < a := by rw [ha]; nlinarith
  set ψ : ℝ → ℝ := fun x => Real.smoothTransition ((u ^ 2 - x) / a) with hψ
  have hψc : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const a)
  refine ⟨fun v => ψ (‖v‖ ^ 2) • v, ?_, ?_, ?_⟩
  · exact (hψc.comp (contDiff_norm_sq ℝ)).smul contDiff_id
  · intro v hv
    have hv2 : ‖v‖ ^ 2 ≤ t ^ 2 := by
      rw [mem_ball_zero_iff] at hv
      nlinarith [norm_nonneg v]
    have : ψ (‖v‖ ^ 2) = 1 := by
      simp only [hψ]
      apply Real.smoothTransition.one_of_one_le
      rw [le_div_iff₀ hapos]; rw [ha]; nlinarith
    simp [this]
  · intro v
    rw [mem_ball_zero_iff, norm_smul]
    by_cases h : ‖v‖ ^ 2 ≤ u ^ 2
    · have h1 : ψ (‖v‖ ^ 2) ≤ 1 := Real.smoothTransition.le_one _
      have h0 : 0 ≤ ψ (‖v‖ ^ 2) := Real.smoothTransition.nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      have hvu : ‖v‖ ≤ u := by nlinarith [norm_nonneg v]
      calc ψ (‖v‖ ^ 2) * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
        _ < 1 := by linarith
    · have : ψ (‖v‖ ^ 2) = 0 := by
        simp only [hψ]
        apply Real.smoothTransition.zero_of_nonpos
        have : (u ^ 2 - ‖v‖ ^ 2) / a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hapos.le
        exact this
      simp [this]

/-- Readings of eventually equal charts are eventually equal. -/
theorem reading_eventuallyEq {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] {Φ Φ' : E7 → N} {q : E7}
    (h : Φ' =ᶠ[𝓝 q] Φ) {k : ℕ} (u : TauCeti.RoughForm 𝓘(ℝ, E7) N ℝ k) :
    chartReading Φ' u =ᶠ[𝓝 q] chartReading Φ u := by
  filter_upwards [h.eventuallyEq_nhds] with p hp
  unfold chartReading
  rw [hp.mfderiv_eq, hp.self_of_nhds]
  rfl

end SBLTAux3

end Approx
end EinsteinSmallDiameter
