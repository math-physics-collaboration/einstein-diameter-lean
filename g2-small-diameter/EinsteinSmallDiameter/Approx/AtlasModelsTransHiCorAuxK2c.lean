import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCorAuxK2b
import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux2

/-!
# K2 (`trh_coinc_gen`): scalar and coordinate helpers
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem k2_scal (M E R D Ct : ℝ) (hM : 0 ≤ M) (hE : 0 ≤ E) (hCt : 0 ≤ Ct) (hR : 2 ≤ R)
    (hX : M * (2 * R + 4) ^ 2 ≤ E) (hK : (Ct + 1) * E ≤ 1 / (16 * R)) (hD0 : 0 ≤ D)
    (hD : D ≤ (2 * R + 1) + 4 * M * (R * (R + 1) + D * (R + 1) + R * D + R * (R + 1))) :
    D ≤ 3 * R ∧ 4 * M * (R + D + R) ≤ 2 * E ∧ E ≤ 1 / 32 ∧ Ct * E ≤ 1 / 32 := by
  have hR0 : 0 < R := by linarith
  have h16 : 1 / (16 * R) ≤ 1 / 32 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hE1 : E ≤ 1 / 32 := by nlinarith
  have hCE : Ct * E ≤ 1 / 32 := by nlinarith
  have h1 : 4 * M * (2 * R + 1) ≤ E := by
    have : 4 * M * (2 * R + 1) ≤ M * (2 * R + 4) ^ 2 := by nlinarith [mul_nonneg hM (sq_nonneg R), mul_nonneg hM hR0.le]
    linarith
  have h2 : 8 * M * (R * (R + 1)) ≤ 2 * E := by
    have : 8 * M * (R * (R + 1)) ≤ 2 * (M * (2 * R + 4) ^ 2) := by
      nlinarith [mul_nonneg hM (sq_nonneg R), mul_nonneg hM hR0.le]
    linarith
  have hD3 : D ≤ 3 * R := by
    have e1 : 4 * M * (R * (R + 1) + D * (R + 1) + R * D + R * (R + 1)) =
        8 * M * (R * (R + 1)) + 4 * M * (2 * R + 1) * D := by ring
    rw [e1] at hD
    have h3 : 4 * M * (2 * R + 1) * D ≤ E * D := mul_le_mul_of_nonneg_right h1 hD0
    have h4 : E * D ≤ (1 / 32) * D := mul_le_mul_of_nonneg_right hE1 hD0
    nlinarith
  refine ⟨hD3, ?_, hE1, hCE⟩
  have : 20 * M * R ≤ 2 * E := by
    have : 20 * M * R ≤ (5 / 4) * (M * (2 * R + 4) ^ 2) := by
      nlinarith [mul_nonneg hM (sq_nonneg R), mul_nonneg hM hR0.le]
    linarith
  nlinarith [mul_nonneg hM hD0, mul_nonneg hM hR0.le]

theorem k2_norm_le (a b : E7) (h : ∀ i : Fin 7, i ≠ 0 → E7.coord i a = E7.coord i b) (h0 : E7.coord 0 a = 0) :
    ‖a‖ ≤ ‖b‖ := by
  have ha := E7.norm_sq_eq a
  have hb := E7.norm_sq_eq b
  have : ‖a‖ ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [ha, hb]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : i = 0
    · subst hi; rw [h0]; nlinarith [mul_self_nonneg (E7.coord 0 b)]
    · rw [h i hi]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

theorem k2_mt_nonneg (P : Params) : 0 ≤ Scales.mt P := by
  unfold Scales.mt
  have := P.LT_pos
  have := P.L2_pos
  have := P.L3_pos
  positivity

theorem k2_aff_lip (ℓ : E7 → E7) (T : E7 →L[ℝ] E7) (hℓ : ∀ x, HasFDerivAt ℓ T x) (x y : E7) :
    ‖ℓ x - ℓ y‖ ≤ ‖T‖ * ‖x - y‖ := by
  have := (convex_univ (𝕜 := ℝ) (E := E7)).norm_image_sub_le_of_norm_fderiv_le (f := ℓ) (C := ‖T‖)
    (fun z _ => (hℓ z).differentiableAt) (fun z _ => by rw [(hℓ z).fderiv]) (mem_univ y) (mem_univ x)
  simpa using this

end Approx
end EinsteinSmallDiameter
