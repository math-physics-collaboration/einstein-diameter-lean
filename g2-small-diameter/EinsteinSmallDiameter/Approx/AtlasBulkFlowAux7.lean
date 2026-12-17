import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux5

/-!
# Bulk atlas, flow auxiliary 7: the `eᵃ` part of the four bulk lemmas

Standalone statements (the `Φ^*θ̃` reading of the fibre part, `AtlasBulkThetaAux*`, is the remaining ingredient of the lemmas):

* `abx_bulk_e_squash`: for the squashed chart `Φ = bulkChartUp (bulkCentre B q) (sqIcc s₁ s₂ q₇) ∘ sqBall c₀` of a parameter `q ∈ bulkKp`
  (cover clause, kernel clause): `ρ⁻¹ Φ^*eᵃ` has `C^{m+2,0}` norm `≤ 5` on `B(0, c₀)` (`m = 0`: kernel clause, `m = 1`: cover clause),
  `ρ = q₇`. The chart is smooth on all of `E7` and its base is `abxBase` on the ball.
* `abx_bulk_e_raw`: for the raw chart `Φ = bulkChartUp (bulkCentre B q) q₇` on `B(0, 2c₀)` (`RawChart`, `c₀ ≤ 1/75`): `C^{3,0}`-norm `≤ 7`.
Both are consequences of the generic `abx_e_reading_holder` (the reading is AFFINE in the chart vector).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- On `bulkKp`, `ρ = q₇ ≤ L_b`, so `m̃ ρ ≤ 1/2`. -/
theorem abx_mt_q7_le (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) {q : E8} (hq : q ∈ bulkKp I c₀ B) :
    Scales.mt I.P * q 7 ≤ 1 / 2 := by
  have h7 : q 7 ≤ Scales.Lb I.P := by
    rw [hq.2.2.2]; exact (min_le_right _ _)
  have hm := abx_mt_nonneg I.P
  have := abx_mt_Lb_le I.P
  nlinarith [mul_le_mul_of_nonneg_left h7 hm]

/-- **`eᵃ` part, cover and kernel clauses** (squashed chart): `ρ⁻¹ Φ^*eᵃ` on `B(0, c₀)`, `ρ = q₇`. -/
theorem abx_bulk_e_squash (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (hc1 : c₀ ≤ 1) {q : E8} (hq : q ∈ bulkKp I c₀ B) {ρ : ℝ} (hρ : ρ = q 7) (i : Fin 6) (m : ℕ) :
    holderENormOn (m + 2) 0 (ball 0 c₀) (fun p => ρ⁻¹ • chartReading
        (fun p => bulkChartUp I (bulkCentre I B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p)) (coframeCover I.D i) p) ≤
      ENNReal.ofReal 5 := by
  obtain ⟨hsq, hs7⟩ := abx_kp_scale I c₀ B hB hq
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  have hρp : 0 < ρ := hρ ▸ hq7
  have hc0 := hB.1
  set Φ : E7 → BulkCover I.D := fun p => bulkChartUp I (bulkCentre I B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ p) with hΦd
  have hΦ : ∀ p ∈ ball (0 : E7) c₀, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p := fun p _ =>
    abx_chart_smoothAt I _ _ (acpt_sqBall_contDiff c₀) (abx_hdom_squash I c₀ B hB q p)
  have hG : ∀ p ∈ ball (0 : E7) c₀, toE6 (bulkProj I.D (Φ p)) =
      abxBase I.P (sqIcc B.s₁ B.s₂ (q 7)) (toE6 (bulkProj I.D (bulkCentre I B q))) p := by
    intro p hp
    rw [hΦd]
    simp only
    rw [abx_chartUp_base_squash I c₀ B hB q p, acpt_sqBall_eq hc0 (mem_ball_zero_iff.1 hp).le]
  have key := abx_e_reading_holder I Φ hΦ hc0.le (sqIcc B.s₁ B.s₂ (q 7))
    (toE6 (bulkProj I.D (bulkCentre I B q))) hρp hG i m
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmq := abx_mt_q7_le I c₀ B hq
  have hm := abx_mt_nonneg I.P
  rw [hsq, hρ, abs_of_pos hq7, div_self hq7.ne']
  have h2 : Scales.mt I.P * q 7 ^ 2 / q 7 = Scales.mt I.P * q 7 := by field_simp
  rw [h2]
  nlinarith [mul_nonneg hm hq7.le]

/-- **`eᵃ` part, raw charts** (`RawChart`, no squash, `B(0, 2c₀)`, `c₀ ≤ 1/2`): `C^{m+2,0}`-norm `≤ 7`. -/
theorem abx_bulk_e_raw (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (hc1 : c₀ ≤ 1 / 2) {q : E8} (hq : q ∈ bulkKp I c₀ B) {ρ : ℝ} (hρ : ρ = q 7) (i : Fin 6) (m : ℕ) :
    holderENormOn (m + 2) 0 (ball 0 (2 * c₀)) (fun p => ρ⁻¹ • chartReading
        (fun p => bulkChartUp I (bulkCentre I B q) (q 7) p) (coframeCover I.D i) p) ≤
      ENNReal.ofReal 7 := by
  obtain ⟨hsq, hs7⟩ := abx_kp_scale I c₀ B hB hq
  have hq7 : 0 < q 7 := lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1
  have hρp : 0 < ρ := hρ ▸ hq7
  have hc0 := hB.1
  set Φ : E7 → BulkCover I.D := fun p => bulkChartUp I (bulkCentre I B q) (q 7) p with hΦd
  have hΦ : ∀ p ∈ ball (0 : E7) (2 * c₀), ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p := fun p hp =>
    abx_chart_smoothAt I _ _ (w := fun v => v) contDiff_id
      (abx_hdom_raw I c₀ B hB q _ hs7 p (mem_ball_zero_iff.1 hp).le)
  have hG : ∀ p ∈ ball (0 : E7) (2 * c₀), toE6 (bulkProj I.D (Φ p)) =
      abxBase I.P (q 7) (toE6 (bulkProj I.D (bulkCentre I B q))) p := fun p hp =>
    abx_chartUp_base_raw I c₀ B hB q _ hs7 p (mem_ball_zero_iff.1 hp).le
  have key := abx_e_reading_holder I Φ hΦ (by linarith) (q 7)
    (toE6 (bulkProj I.D (bulkCentre I B q))) hρp hG i m
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have hmq := abx_mt_q7_le I c₀ B hq
  have hm := abx_mt_nonneg I.P
  rw [hρ, abs_of_pos hq7, div_self hq7.ne']
  have h2 : Scales.mt I.P * q 7 ^ 2 / q 7 = Scales.mt I.P * q 7 := by field_simp
  rw [h2]
  nlinarith [mul_nonneg hm hq7.le]

end Approx
end EinsteinSmallDiameter
