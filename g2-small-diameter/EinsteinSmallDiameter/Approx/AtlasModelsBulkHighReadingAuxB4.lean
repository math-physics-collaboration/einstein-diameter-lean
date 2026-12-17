import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux3

/-!
# L5: closeness of the `eᵃ` reading of a bulk chart of scale `s` (exponential gauge)

`s⁻¹ Φ^*eᵃ = dv^{i+1} + (affine part of size `4 m̃ s`)`: exact identity on the ball, and the `C^{k,0}` norm of the difference.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hiB_abxCE_self {s : ℝ} (hs : 0 < s) (i : Fin 6) : abxJ (abxCE s⁻¹ s i) = abxJ (E7.coord i.succ) := by
  congr 1
  ext ξ
  simp only [abxCE, smul_apply, ContinuousLinearMap.comp_apply, abxV16_apply, smul_eq_mul]
  rw [inv_mul_cancel₀ hs.ne', one_mul]
  rfl

/-- **L5 (identity).** -/
theorem hiB_e_affine (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {r : ℝ}
    (hΦ : ∀ p ∈ ball (0 : E7) r, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) {s : ℝ} (hs : 0 < s) (u : E6)
    (hG : ∀ p ∈ ball (0 : E7) r, toE6 (bulkProj I.D (Φ p)) = abxBase I.P s u p) (i : Fin 6) :
    (∀ p ∈ ball (0 : E7) r, s⁻¹ • chartReading Φ (coframeCover I.D i) p =
      abxJ (E7.coord i.succ) + (abxJ.comp (abxTE I.P s⁻¹ s i)) p) ∧
    ‖abxJ.comp (abxTE I.P s⁻¹ s i)‖ ≤ 4 * (Scales.mt I.P * s) := by
  have hm : 0 ≤ Scales.mt I.P := abx_mt_nonneg I.P
  have hρ' : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  refine ⟨fun p hp => ?_, ?_⟩
  · refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv, ContinuousAlternatingMap.smul_apply, abx_coframe_reading_base I Φ hΦ isOpen_ball s u hG hp i (v 0),
      ← hiB_abxCE_self hs i]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousLinearMap.comp_apply, abxJ_apply, smul_eq_mul]
    exact abx_E_affine I.P s⁻¹ s i p (v 0)
  · have h2 := abxTE_norm I.P hρ' s i
    refine (abxJ_comp_norm _).trans (h2.trans (le_of_eq ?_))
    field_simp

/-- **L5 (Hölder norm of the error).** -/
theorem hiB_e_close (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {r : ℝ}
    (hΦ : ∀ p ∈ ball (0 : E7) r, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) (hr : 0 ≤ r) {s : ℝ} (hs : 0 < s) (u : E6)
    (hG : ∀ p ∈ ball (0 : E7) r, toE6 (bulkProj I.D (Φ p)) = abxBase I.P s u p) (i : Fin 6) (k : ℕ) :
    holderENormOn (k + 2) 0 (ball 0 r)
      (fun p => s⁻¹ • chartReading Φ (coframeCover I.D i) p - abxJ (E7.coord i.succ)) ≤
      ENNReal.ofReal (4 * (Scales.mt I.P * s) * (r + 1)) := by
  obtain ⟨he, hn⟩ := hiB_e_affine I Φ hΦ hs u hG i
  have heq : ∀ p ∈ ball (0 : E7) r,
      s⁻¹ • chartReading Φ (coframeCover I.D i) p - abxJ (E7.coord i.succ) =
        (0 : E7 [⋀^Fin 1]→L[ℝ] ℝ) + (abxJ.comp (abxTE I.P s⁻¹ s i)) p := by
    intro p hp
    rw [he p hp]; abel
  rw [holderENormOn_congr_open (k + 2) 0 isOpen_ball heq]
  refine (abx_holder_affine _ _ hr (fun x hx => (mem_ball_zero_iff.1 hx).le) k).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have hL0 := norm_nonneg (abxJ.comp (abxTE I.P s⁻¹ s i))
  rw [norm_zero]
  nlinarith [mul_le_mul_of_nonneg_right hn hr]

end Approx
end EinsteinSmallDiameter
