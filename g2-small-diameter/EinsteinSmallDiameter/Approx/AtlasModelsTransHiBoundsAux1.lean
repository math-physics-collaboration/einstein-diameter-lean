import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg

/-!
Helpers for `AtlasModelsTransHiBounds.lean`: B1–B5 (`trhB_norm'`, …).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem trhX_abs_coord_le (i : Fin 7) (p : E7) : |E7.coord i p| ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ∑ j, E7.coord j p * E7.coord j p := E7.norm_sq_eq p
  have h2 : E7.coord i p * E7.coord i p ≤ ∑ j, E7.coord j p * E7.coord j p :=
    Finset.single_le_sum (f := fun j ↦ E7.coord j p * E7.coord j p) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  have h3 : E7.coord i p ^ 2 ≤ ‖p‖ ^ 2 := by rw [h1]; nlinarith [h2]
  exact abs_le_of_sq_le_sq' h3 (norm_nonneg _) |> fun h => abs_le.2 h

theorem trhX_delta_one (P : Params) (s : ℝ) (u : E6) : trhDelta P s 1 u = 0 := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · have : trhCfInv P u u = 0 := by
      ext j
      fin_cases j <;> simp [trhCfInv]
    simp [trhDelta, this]

theorem trhX_B_norm (P : Params) (a x : E7) : ‖trhB P a x‖ ≤ 4 * Scales.mt P * ‖a‖ * ‖x‖ := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hy : trhB P a x = (E7.coord 1 (trhB P a x)) • E7.e 1 + (E7.coord 6 (trhB P a x)) • E7.e 6 := by
    ext i
    fin_cases i <;> simp [trh_B_coord]
  have e1 : ‖E7.e 1‖ = 1 := by
    have h := E7.norm_sq_eq (E7.e 1)
    simp [E7.coord_e, Finset.sum_ite_eq] at h
    have h2 : ‖E7.e 1‖ ^ 2 = 1 := by simpa [E7.coord_e, Finset.sum_ite_eq] using E7.norm_sq_eq (E7.e 1)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2
  have e6 : ‖E7.e 6‖ = 1 := by
    have h := E7.norm_sq_eq (E7.e 6)
    simp [E7.coord_e, Finset.sum_ite_eq] at h
    have h2 : ‖E7.e 6‖ ^ 2 = 1 := by simpa [E7.coord_e, Finset.sum_ite_eq] using E7.norm_sq_eq (E7.e 6)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).1 h2
  have hsa : E7.coord 2 a ^ 2 + E7.coord 3 a ^ 2 + E7.coord 4 a ^ 2 + E7.coord 5 a ^ 2 ≤ ‖a‖ ^ 2 := by
    rw [E7.norm_sq_eq, Fin.sum_univ_seven]
    nlinarith [mul_self_nonneg (E7.coord 0 a), mul_self_nonneg (E7.coord 1 a), mul_self_nonneg (E7.coord 6 a)]
  have hsx : E7.coord 2 x ^ 2 + E7.coord 3 x ^ 2 + E7.coord 4 x ^ 2 + E7.coord 5 x ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [E7.norm_sq_eq, Fin.sum_univ_seven]
    nlinarith [mul_self_nonneg (E7.coord 0 x), mul_self_nonneg (E7.coord 1 x), mul_self_nonneg (E7.coord 6 x)]
  have cs : ∀ p1 p2 p3 p4 q1 q2 q3 q4 : ℝ, (p1 * q1 + p2 * q2 + p3 * q3 + p4 * q4) ^ 2 ≤
      (p1 ^ 2 + p2 ^ 2 + p3 ^ 2 + p4 ^ 2) * (q1 ^ 2 + q2 ^ 2 + q3 ^ 2 + q4 ^ 2) := by
    intro p1 p2 p3 p4 q1 q2 q3 q4
    nlinarith [sq_nonneg (p1 * q2 - p2 * q1), sq_nonneg (p1 * q3 - p3 * q1), sq_nonneg (p1 * q4 - p4 * q1),
      sq_nonneg (p2 * q3 - p3 * q2), sq_nonneg (p2 * q4 - p4 * q2), sq_nonneg (p3 * q4 - p4 * q3)]
  have key : ∀ c : ℝ, c ^ 2 ≤ (‖a‖ * ‖x‖) ^ 2 → |c| ≤ ‖a‖ * ‖x‖ := fun c h =>
    abs_le.2 (abs_le_of_sq_le_sq' h (by positivity))
  have hax : 0 ≤ ‖a‖ * ‖x‖ := by positivity
  have bound : ∀ c : ℝ, c ^ 2 ≤ (‖a‖ ^ 2) * (‖x‖ ^ 2) → |c| ≤ ‖a‖ * ‖x‖ := fun c h => key c (by rw [mul_pow]; exact h)
  have hab2 : ((‖a‖ ^ 2) * (‖x‖ ^ 2)) ≥ (E7.coord 2 a ^ 2 + E7.coord 3 a ^ 2 + E7.coord 4 a ^ 2 + E7.coord 5 a ^ 2) *
      (E7.coord 3 x ^ 2 + E7.coord 2 x ^ 2 + E7.coord 5 x ^ 2 + E7.coord 4 x ^ 2) := by
    apply mul_le_mul hsa (by linarith) (by positivity) (by positivity)
  have hab3 : ((‖a‖ ^ 2) * (‖x‖ ^ 2)) ≥ (E7.coord 2 a ^ 2 + E7.coord 3 a ^ 2 + E7.coord 4 a ^ 2 + E7.coord 5 a ^ 2) *
      (E7.coord 4 x ^ 2 + E7.coord 3 x ^ 2 + E7.coord 5 x ^ 2 + E7.coord 2 x ^ 2) := by
    apply mul_le_mul hsa (by linarith) (by positivity) (by positivity)
  have c1 : |E7.coord 1 (trhB P a x)| ≤ Scales.mt P * (‖a‖ * ‖x‖) := by
    rw [trh_B_coord, if_pos rfl, if_neg (by decide), add_zero, abs_mul, abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    apply bound
    have := cs (E7.coord 2 a) (E7.coord 3 a) (E7.coord 4 a) (E7.coord 5 a)
      (E7.coord 3 x) (-E7.coord 2 x) (E7.coord 5 x) (-E7.coord 4 x)
    nlinarith
  have c6 : |E7.coord 6 (trhB P a x)| ≤ Scales.mt P * (‖a‖ * ‖x‖) := by
    rw [trh_B_coord, if_neg (by decide), if_pos rfl, zero_add, abs_mul, abs_of_nonneg hm]
    apply mul_le_mul_of_nonneg_left _ hm
    apply bound
    have := cs (E7.coord 3 a) (E7.coord 4 a) (E7.coord 2 a) (E7.coord 5 a)
      (E7.coord 4 x) (-E7.coord 3 x) (E7.coord 5 x) (-E7.coord 2 x)
    nlinarith
  rw [hy]
  calc ‖(E7.coord 1 (trhB P a x)) • E7.e 1 + (E7.coord 6 (trhB P a x)) • E7.e 6‖
      ≤ ‖(E7.coord 1 (trhB P a x)) • E7.e 1‖ + ‖(E7.coord 6 (trhB P a x)) • E7.e 6‖ := norm_add_le _ _
    _ = |E7.coord 1 (trhB P a x)| + |E7.coord 6 (trhB P a x)| := by
        rw [norm_smul, norm_smul, e1, e6, Real.norm_eq_abs, Real.norm_eq_abs]; ring
    _ ≤ 4 * Scales.mt P * ‖a‖ * ‖x‖ := by
        have : 0 ≤ Scales.mt P * (‖a‖ * ‖x‖) := by positivity
        nlinarith

end Approx
end EinsteinSmallDiameter
