import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBounds

/-!
# Array geometry helpers, part 1: the base curve of the array chart flow
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem arrGA_cf_time (P : Params) (w u : E6) (t : ℝ) : abxCFt P w u t = abxCFt P (t • w) u 1 := by
  ext i
  fin_cases i <;> simp [abxCFt] <;> ring

/-- Projection to the coordinates `2..5`. -/
noncomputable def arrGP4 (x : E7) : E7 :=
  E7.ofFun (fun i => if 2 ≤ i.val ∧ i.val ≤ 5 then E7.coord i x else 0)

theorem arrGP4_coord (x : E7) (i : Fin 7) :
    E7.coord i (arrGP4 x) = if 2 ≤ i.val ∧ i.val ≤ 5 then E7.coord i x else 0 := by
  simp [arrGP4, E7.coord_ofFun]

theorem arrGP4_add (x y : E7) : arrGP4 (x + y) = arrGP4 x + arrGP4 y := by
  ext i
  simp only [arrGP4_coord, E7.coord_add]
  split_ifs <;> simp

theorem arrGP4_norm (x : E7) : ‖arrGP4 x‖ ≤ ‖x‖ := by
  have h : ‖arrGP4 x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [E7.norm_sq_eq, E7.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i _
    rw [arrGP4_coord]
    split_ifs <;> nlinarith [mul_self_nonneg (E7.coord i x)]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

theorem arrGP4_B (P : Params) (a x : E7) : trhB P (arrGP4 a) x = trhB P a x := by
  ext i
  simp only [trh_B_coord, arrGP4_coord]
  simp

theorem arrXi_cs (fr : ArrFrame) (s : ℝ) (j : Fin 6) : E7.coord j.succ (arrXi fr s) = fr.X j / s := by
  simp [arrXi, E7.coord_ofFun]

theorem arrGP4_xi (fr : ArrFrame) {s : ℝ} (hs : 0 < s) :
    s * ‖arrGP4 (arrXi fr s)‖ ≤ |fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| := by
  have c2 : E7.coord 2 (arrXi fr s) = fr.X 1 / s := arrXi_cs fr s 1
  have c3 : E7.coord 3 (arrXi fr s) = fr.X 2 / s := arrXi_cs fr s 2
  have c4 : E7.coord 4 (arrXi fr s) = fr.X 3 / s := arrXi_cs fr s 3
  have c5 : E7.coord 5 (arrXi fr s) = fr.X 4 / s := arrXi_cs fr s 4
  have h : ‖arrGP4 (arrXi fr s)‖ ^ 2 = (fr.X 1 / s) ^ 2 + (fr.X 2 / s) ^ 2 + (fr.X 3 / s) ^ 2 + (fr.X 4 / s) ^ 2 := by
    rw [E7.norm_sq_eq, Fin.sum_univ_seven]
    simp only [arrGP4_coord, c2, c3, c4, c5]
    simp
    ring
  have key : fr.X 1 ^ 2 + fr.X 2 ^ 2 + fr.X 3 ^ 2 + fr.X 4 ^ 2 ≤ (|fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4|) ^ 2 := by
    nlinarith [sq_abs (fr.X 1), sq_abs (fr.X 2), sq_abs (fr.X 3), sq_abs (fr.X 4),
      mul_nonneg (abs_nonneg (fr.X 1)) (abs_nonneg (fr.X 2)), mul_nonneg (abs_nonneg (fr.X 1)) (abs_nonneg (fr.X 3)),
      mul_nonneg (abs_nonneg (fr.X 1)) (abs_nonneg (fr.X 4)), mul_nonneg (abs_nonneg (fr.X 2)) (abs_nonneg (fr.X 3)),
      mul_nonneg (abs_nonneg (fr.X 2)) (abs_nonneg (fr.X 4)), mul_nonneg (abs_nonneg (fr.X 3)) (abs_nonneg (fr.X 4))]
  have h2 : ‖arrGP4 (arrXi fr s)‖ ≤ (|fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4|) / s := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [h, div_pow, div_pow, div_pow, div_pow, div_pow, ← add_div, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right key (by positivity)
  calc s * ‖arrGP4 (arrXi fr s)‖ ≤ s * ((|fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4|) / s) := by gcongr
    _ = _ := by field_simp

/-- **Base curve of the array chart flow.** -/
theorem arrGA_flow_base (P : Params) (hP : P.L2 = P.L3) (fr : ArrFrame) {s : ℝ} (hs : 0 < s) (v u : E7) (t : ℝ) :
    ∃ e : E7, ‖e‖ ≤ 4 * (P.LT / P.L2 ^ 2) * (|fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| + s * ‖v‖) * (|t| * ‖u‖) ∧
      toE6.symm (abxCFt P (s • v16 (afVec fr.F u)) (toE6 (arrPt P fr s v)) t) = arrPt P fr s (v + t • u + e) := by
  have hs' : s ≠ 0 := hs.ne'
  refine ⟨s • trhB P (arrXi fr s + v) (t • u), ?_, ?_⟩
  · have h1 := trh_B_norm P (arrGP4 (arrXi fr s + v)) (t • u)
    rw [arrGP4_B] at h1
    have h2 : ‖arrGP4 (arrXi fr s + v)‖ ≤ ‖arrGP4 (arrXi fr s)‖ + ‖v‖ := by
      rw [arrGP4_add]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (arrGP4_norm v))
    have h3 := arrGP4_xi fr hs
    have hm : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl
    have hL2 := P.L2_pos
    have hLT := P.LT_pos
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [norm_smul, Real.norm_eq_abs] at h1
    have hmt : Scales.mt P = (P.LT / P.L2 ^ 2) / 2 := by rw [hm, ← hP]; field_simp
    have hc : 0 ≤ P.LT / P.L2 ^ 2 := by positivity
    have hM : 0 ≤ |t| * ‖u‖ := by positivity
    have hA : s * ‖arrGP4 (arrXi fr s + v)‖ ≤ |fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| + s * ‖v‖ := by
      nlinarith
    set S := |fr.X 1| + |fr.X 2| + |fr.X 3| + |fr.X 4| + s * ‖v‖
    set A := ‖arrGP4 (arrXi fr s + v)‖
    have hS : 0 ≤ S := by
      have := norm_nonneg v
      positivity
    rw [hmt] at h1
    calc s * ‖(trhB P (arrXi fr s + v)) (t • u)‖ ≤ s * (4 * ((P.LT / P.L2 ^ 2) / 2) * A * (|t| * ‖u‖)) :=
          mul_le_mul_of_nonneg_left h1 hs.le
      _ = 2 * (P.LT / P.L2 ^ 2) * (s * A) * (|t| * ‖u‖) := by ring
      _ ≤ 2 * (P.LT / P.L2 ^ 2) * S * (|t| * ‖u‖) := by gcongr
      _ ≤ 4 * (P.LT / P.L2 ^ 2) * S * (|t| * ‖u‖) := by
          have : 0 ≤ (P.LT / P.L2 ^ 2) * S * (|t| * ‖u‖) := by positivity
          nlinarith
  · apply toE6.injective
    rw [Equiv.apply_symm_apply, arrGA_cf_time, tra_arrPt_cf P fr hs' v, tra_arrPt_cf P fr hs']
    have hW : t • (s • v16 (afVec fr.F u)) = traAf6 fr.F (s • v16 (t • u)) := by
      have : v16 (t • u) = t • v16 u := by ext j; simp [trh_v16_coord]
      rw [tra_v16_afVec, this, tra_af6_smul, tra_af6_smul, smul_comm]
    rw [hW, ← tra_phi_cf P hP fr.F, trh_E_star]
    have : trhStar P s (arrXi fr s + v) (t • u) = arrXi fr s + (v + t • u + s • trhB P (arrXi fr s + v) (t • u)) := by
      unfold trhStar; abel
    rw [this]

end Approx
end EinsteinSmallDiameter
