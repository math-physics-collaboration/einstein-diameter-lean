import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux6

/-!
# Bulk cover clause, auxiliary 7: the scaled coframe `Lam` along the chart
-/

open scoped ContDiff Manifold ENNReal NNReal Topology InnerProductSpace
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `Lam = ρ⁻¹ abxLam + cvrS (ρ⁻¹ Φ^*θ̃)` on the ball. -/
theorem cvr_Lam_eq (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hU : IsOpen U)
    (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) (ρ : ℝ) (u : E6)
    (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = abxBase I.P ρ u p) {p : E7} (hp : p ∈ U) :
    Lam I Φ ρ p = ρ⁻¹ • abxLam I.P ρ p + cvrS (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p) := by
  refine ContinuousLinearMap.ext fun v => E7.ext fun i => ?_
  rw [coord_Lam]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, E7.coord_add, E7.coord_smul,
    cvrS_apply, E7.coord_e]
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [abk_lam_coord0]
    simp only [if_true, ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_zero, zero_add, mul_one]
    rfl
  · have h := abx_coframe_reading_base I Φ hΦ hU ρ u hG hp j v
    have e : chartReading Φ (coform I j.succ) p ![v] = abxE I.P (ρ • v16 p) (ρ • v16 v) j := h
    rw [e, abxLam_coord]
    simp [Fin.succ_ne_zero]

/-- `‖Lam v − v‖ ≤ 3 (K+2) r ‖v‖` when `ρ⁻¹ Φ^*θ̃` is `K r`-close to `coord₀`. -/
theorem cvr_Lam_near (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hU : IsOpen U)
    (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) {ρ : ℝ} (hρ : 0 < ρ) (hmρ : Scales.mt I.P * ρ ≤ 1 / 2) (u : E6)
    (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = abxBase I.P ρ u p) {p : E7} (hp : p ∈ U) {r K : ℝ}
    (hr : 0 ≤ r) (hK : 0 ≤ K) (hpr : ‖p‖ ≤ r)
    (hθ : ‖ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)‖ ≤ K * r) (v : E7) :
    ‖Lam I Φ ρ p v - v‖ ≤ 3 * ((K + 2) * r * ‖v‖) := by
  have hm := abx_mt_nonneg I.P
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hc : 0 ≤ (K + 2) * r * ‖v‖ := by positivity
  refine cvr_vec7 _ hc fun i => ?_
  rw [show E7.coord i (Lam I Φ ρ p v - v) = E7.coord i (Lam I Φ ρ p v) - E7.coord i v from map_sub _ _ _, coord_Lam]
  refine Fin.cases ?_ (fun j => ?_) i
  · have e : chartReading Φ (coform I 0) p ![v] = chartReading Φ (thetaCover I.D).val p ![v] := rfl
    rw [e]
    have h1 : ρ⁻¹ * chartReading Φ (thetaCover I.D).val p ![v] - E7.coord 0 v =
        (ρ⁻¹ • chartReading Φ (thetaCover I.D).val p - abxJ (E7.coord 0)) ![v] := by
      simp [abxJ_apply]
    rw [h1]
    refine (cvr_abs_alt1 _ v).trans ?_
    calc _ ≤ K * r * ‖v‖ := by gcongr
      _ ≤ (K + 2) * r * ‖v‖ := by nlinarith [mul_nonneg hr (norm_nonneg v)]
  · have h := abx_coframe_reading_base I Φ hΦ hU ρ u hG hp j v
    have e : chartReading Φ (coform I j.succ) p ![v] = abxE I.P (ρ • v16 p) (ρ • v16 v) j := h
    rw [e, abx_E_eq_Bx]
    have hs : abxBx j (ρ • v16 p) (ρ • v16 v) = ρ * ρ * abxBx j (v16 p) (v16 v) := by
      simp only [← abxBxL_apply, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    have hv : (ρ • v16 v) j = ρ * E7.coord j.succ v := by
      simp [v16]
    rw [hs, hv]
    have hb := abxBx_bound j (v16 p) (v16 v)
    have hn1 := abx_v16_norm p
    have hn2 := abx_v16_norm v
    have e2 : ρ⁻¹ * (ρ * E7.coord j.succ v + Scales.mt I.P * (ρ * ρ * abxBx j (v16 p) (v16 v))) -
        E7.coord j.succ v = Scales.mt I.P * ρ * abxBx j (v16 p) (v16 v) := by
      field_simp; ring
    rw [e2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Scales.mt I.P * ρ)]
    have h4 : |abxBx j (v16 p) (v16 v)| ≤ 4 * (r * ‖v‖) := by
      refine hb.trans ?_
      have : ‖v16 p‖ * ‖v16 v‖ ≤ r * ‖v‖ := mul_le_mul ((hn1.trans hpr)) hn2 (norm_nonneg _) hr
      nlinarith
    calc Scales.mt I.P * ρ * |abxBx j (v16 p) (v16 v)| ≤ (1 / 2) * (4 * (r * ‖v‖)) := by gcongr
      _ ≤ (K + 2) * r * ‖v‖ := by nlinarith [mul_nonneg hr (norm_nonneg v), mul_nonneg hK (mul_nonneg hr (norm_nonneg v))]

end Approx
end EinsteinSmallDiameter
