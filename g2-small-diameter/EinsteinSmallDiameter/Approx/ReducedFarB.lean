import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.BulkTorsion
import EinsteinSmallDiameter.Approx.BulkTorsionReduce

/-!
# `kdf_dk_frame`: `d k_a` in the standard frame

`rfbS a Fa m` is the standard-frame four-form with `d k_a = cofr^*(rfbS a Fa m)` (`Fa` the frame expression of the curvature,
`m = m̃`); `rfb_dk_frame` is `ReducedFarSkel.kdf_dk_frame`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

/-- The standard-frame four-form of `d k_a`. -/
noncomputable def rfbS (a : Fin 7) (Fa : Alt 2) (m : ℝ) : Alt 4 :=
  match a with
  | 0 => D3s Fa (dstd m 0) (dstd m 5) (e1s 0) (e1s (0 : Fin 6).succ) (e1s (5 : Fin 6).succ)
  | 1 => D3s Fa (dstd m 1) (dstd m 3) (e1s 0) (e1s (1 : Fin 6).succ) (e1s (3 : Fin 6).succ)
  | 2 => D3s Fa (dstd m 2) (dstd m 4) (e1s 0) (e1s (2 : Fin 6).succ) (e1s (4 : Fin 6).succ)
  | 3 => D3s (dstd m 0) (dstd m 1) (dstd m 2) (e1s (0 : Fin 6).succ) (e1s (1 : Fin 6).succ) (e1s (2 : Fin 6).succ)
  | 4 => D3s (dstd m 0) (dstd m 3) (dstd m 4) (e1s (0 : Fin 6).succ) (e1s (3 : Fin 6).succ) (e1s (4 : Fin 6).succ)
  | 5 => D3s (dstd m 2) (dstd m 3) (dstd m 5) (e1s (2 : Fin 6).succ) (e1s (3 : Fin 6).succ) (e1s (5 : Fin 6).succ)
  | 6 => D3s (dstd m 1) (dstd m 4) (dstd m 5) (e1s (1 : Fin 6).succ) (e1s (4 : Fin 6).succ) (e1s (5 : Fin 6).succ)

theorem rfb_dstd_smul (m : ℝ) (i : Fin 6) : dstd m i = m • dstd 1 i := by
  fin_cases i <;> simp [dstd, smul_smul, mul_comm]

theorem rfb_F0s_smul (m : ℝ) : F0s m = m • F0s 1 := by
  unfold F0s; simp

theorem rfb_D3s_smul (m : ℝ) (X Y Z : Alt 2) (u v w : Alt 1) :
    D3s (m • X) (m • Y) (m • Z) u v w = m • D3s X Y Z u v w := by
  unfold D3s D2s
  rw [bt_w22_smul_left, bt_w21_smul_left, bt_w12_smul_right, bt_w13_sub_right, bt_w13_smul_right,
    bt_w13_smul_right, bt_w13_sub_right, smul_sub, smul_sub]

theorem rfb_D3s_add_left (G H Y Z : Alt 2) (u v w : Alt 1) :
    D3s (G + H) Y Z u v w = w22 G (w11 v w) + D3s H Y Z u v w := by
  simp only [D3s, bt_w22_add_left]; abel

theorem rfb_split (i j : Fin 6) (Fa : Alt 2) (m : ℝ) :
    D3s Fa (dstd m i) (dstd m j) (e1s 0) (e1s i.succ) (e1s j.succ) =
      w22 (Fa - F0s m) (w11 (e1s i.succ) (e1s j.succ)) +
        m • D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ) := by
  have h1 : Fa = (Fa - F0s m) + m • F0s 1 := by rw [← rfb_F0s_smul]; abel
  have h2 := rfb_D3s_add_left (Fa - F0s m) (m • F0s 1) (dstd m i) (dstd m j) (e1s 0) (e1s i.succ) (e1s j.succ)
  have h3 : (Fa - F0s m) + m • F0s 1 = Fa := h1.symm
  rw [h3] at h2
  rw [h2, rfb_dstd_smul m i, rfb_dstd_smul m j, rfb_D3s_smul]

/-- Bound for the `θ`-type four-forms. -/
theorem rfb_th_bound (i j : Fin 6) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Fa : Alt 2) (m : ℝ),
    ‖D3s Fa (dstd m i) (dstd m j) (e1s 0) (e1s i.succ) (e1s j.succ)‖ ≤ C * (‖Fa - F0s m‖ + |m|) := by
  refine ⟨6 * max ‖w11 (e1s i.succ) (e1s j.succ)‖
    ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖,
    mul_nonneg (by norm_num) (le_trans (norm_nonneg _) (le_max_left _ _)), fun Fa m => ?_⟩
  rw [rfb_split]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖w22 (Fa - F0s m) (w11 (e1s i.succ) (e1s j.succ))‖ ≤
      6 * (‖Fa - F0s m‖ * ‖w11 (e1s i.succ) (e1s j.succ)‖) := by
    unfold w22
    have := ContinuousAlternatingMap.norm_wedge_le (Fa - F0s m) (w11 (e1s i.succ) (e1s j.succ))
    have e6 : ((2 + 2).choose 2 : ℝ) = 6 := by norm_num [Nat.choose]
    rw [e6] at this
    linarith
  have h2 : ‖m • D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖ =
      |m| * ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [h2]
  calc _ ≤ 6 * (‖Fa - F0s m‖ * ‖w11 (e1s i.succ) (e1s j.succ)‖) +
        |m| * ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖ := add_le_add h1 le_rfl
    _ ≤ _ := by
        have hK := le_max_left ‖w11 (e1s i.succ) (e1s j.succ)‖
          ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖
        have hc := le_max_right ‖w11 (e1s i.succ) (e1s j.succ)‖
          ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖
        have hK0 := norm_nonneg (w11 (e1s i.succ) (e1s j.succ))
        generalize max ‖w11 (e1s i.succ) (e1s j.succ)‖
          ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖ = M at *
        generalize ‖w11 (e1s i.succ) (e1s j.succ)‖ = K at *
        generalize ‖D3s (F0s 1) (dstd 1 i) (dstd 1 j) (e1s 0) (e1s i.succ) (e1s j.succ)‖ = c at *
        have hG := norm_nonneg (Fa - F0s m)
        generalize ‖Fa - F0s m‖ = G at *
        have hm := abs_nonneg m
        generalize |m| = t at *
        have hM : 0 ≤ M := hK0.trans hK
        nlinarith [mul_le_mul_of_nonneg_left hK hG, mul_le_mul_of_nonneg_left hc hm]

/-- Bound for the `e`-type four-forms. -/
theorem rfb_e_bound (i j k : Fin 6) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Fa : Alt 2) (m : ℝ),
    ‖D3s (dstd m i) (dstd m j) (dstd m k) (e1s i.succ) (e1s j.succ) (e1s k.succ)‖ ≤ C * (‖Fa - F0s m‖ + |m|) := by
  set c := ‖D3s (dstd 1 i) (dstd 1 j) (dstd 1 k) (e1s i.succ) (e1s j.succ) (e1s k.succ)‖ with hc
  refine ⟨c, norm_nonneg _, fun Fa m => ?_⟩
  rw [rfb_dstd_smul m i, rfb_dstd_smul m j, rfb_dstd_smul m k, rfb_D3s_smul, norm_smul, Real.norm_eq_abs]
  nlinarith [norm_nonneg (Fa - F0s m), abs_nonneg m, norm_nonneg
    (D3s (dstd 1 i) (dstd 1 j) (dstd 1 k) (e1s i.succ) (e1s j.succ) (e1s k.succ))]

/-- Uniform bound `‖rfbS a Fa m‖ ≤ C(‖Fa − F₀s(m)‖ + |m|)`. -/
theorem rfb_S_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : Fin 7) (Fa : Alt 2) (m : ℝ),
    ‖rfbS a Fa m‖ ≤ C * (‖Fa - F0s m‖ + |m|) := by
  have per : ∀ a : Fin 7, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Fa : Alt 2) (m : ℝ), ‖rfbS a Fa m‖ ≤ C * (‖Fa - F0s m‖ + |m|) := by
    intro a
    fin_cases a
    · exact rfb_th_bound 0 5
    · exact rfb_th_bound 1 3
    · exact rfb_th_bound 2 4
    · exact rfb_e_bound 0 1 2
    · exact rfb_e_bound 0 3 4
    · exact rfb_e_bound 2 3 5
    · exact rfb_e_bound 1 4 5
  choose Cf hC0 hC using per
  refine ⟨∑ a, Cf a, Finset.sum_nonneg fun a _ => hC0 a, fun a Fa m => ?_⟩
  refine (hC a Fa m).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := Cf) (fun a _ => hC0 a) (Finset.mem_univ a))
    (add_nonneg (norm_nonneg _) (abs_nonneg _))

end Approx
end EinsteinSmallDiameter
