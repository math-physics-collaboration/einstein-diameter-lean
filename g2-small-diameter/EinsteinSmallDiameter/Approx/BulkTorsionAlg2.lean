import EinsteinSmallDiameter.Approx.BulkTorsionAlg

/-!
# Standard-frame algebra, part 2

Wedges `Λ²∧Λ¹`, `Λ¹∧Λ²` of standard forms, the structure equations `de¹ = −2m̃(e²³+e⁴⁵)`, `de⁶ = −2m̃(e³⁴+e²⁵)`
in the standard frame (`dstd`), the Leibniz expression `D3s` of `d(u∧(v∧w))`, and the numerical identities
`dJ₀ = 2m̃ReΩ₀` (`bt_nJ`), `dV_F = −2m̃e²³⁴⁵` (`bt_nV`), `bt_thetaPart` (the `θ∧J₀` part).
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace BulkTorsion

open Construction Existence Nil Curv

theorem bt_w21_apply (b : Alt 2) (a : Alt 1) (v : Fin 3 → E7) :
    (ContinuousAlternatingMap.wedge (k := 2) (l := 1) b a : Alt 3) v =
      b ![v 0, v 1] * a ![v 2] - b ![v 0, v 2] * a ![v 1] + b ![v 1, v 2] * a ![v 0] := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (2 + 1)),
      (fun i : Fin 2 => v (σ (Fin.castAdd 1 i))) = ![v (σ 0), v (σ 1)] := by
    intro σ; funext i; fin_cases i <;> rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (2 + 1)), (fun j : Fin 1 => v (σ (Fin.natAdd 2 j))) = ![v (σ 2)] := by
    intro σ; funext j; fin_cases j; rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm3 (fun i j k => b ![v i, v j] * a ![v k])
  rw [this]
  have e1 : b ![v 1, v 0] = - b ![v 0, v 1] := alt2_swap b (v 0) (v 1)
  have e2 : b ![v 2, v 0] = - b ![v 0, v 2] := alt2_swap b (v 0) (v 2)
  have e3 : b ![v 2, v 1] = - b ![v 1, v 2] := alt2_swap b (v 1) (v 2)
  simp only [Nat.factorial, smul_eq_mul]
  rw [e1, e2, e3]
  norm_num
  ring

theorem bt_w11_e1s (a b : Fin 7) : w11 (e1s a) (e1s b) = e2s a b := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv, w11, ContinuousAlternatingMap.wedge_apply_one_one]
  simp [bt_e1s_ev, bt_e2s_ev]

theorem bt_w12_e1s (a b c : Fin 7) : w12 (e1s a) (e2s b c) = e3s a b c := by
  ext v
  rw [w12, wedge12_apply, bt_e3s_ev]
  simp [bt_e2s_ev, bt_e1s_ev]
  ring

noncomputable def w21 (u : Alt 2) (v : Alt 1) : Alt 3 := ContinuousAlternatingMap.wedge (k := 2) (l := 1) u v

theorem bt_w21_e1s (a b c : Fin 7) : w21 (e2s a b) (e1s c) = e3s a b c := by
  ext v
  rw [w21, bt_w21_apply, bt_e3s_ev]
  simp [bt_e2s_ev, bt_e1s_ev]
  ring

theorem bt_w21_add_left (x y : Alt 2) (z : Alt 1) : w21 (x + y) z = w21 x z + w21 y z :=
  ContinuousAlternatingMap.wedge_add_left _ _ _
theorem bt_w21_smul_left (c : ℝ) (x : Alt 2) (z : Alt 1) : w21 (c • x) z = c • w21 x z :=
  ContinuousAlternatingMap.wedge_smul_left _ _ _
theorem bt_w21_zero_left (z : Alt 1) : w21 0 z = 0 := ContinuousAlternatingMap.wedge_zero_left _
theorem bt_w12_add_right (x : Alt 1) (y z : Alt 2) : w12 x (y + z) = w12 x y + w12 x z :=
  ContinuousAlternatingMap.wedge_add_right _ _ _
theorem bt_w12_smul_right (c : ℝ) (x : Alt 1) (z : Alt 2) : w12 x (c • z) = c • w12 x z :=
  ContinuousAlternatingMap.wedge_smul_right _ _ _
theorem bt_w12_zero_right (x : Alt 1) : w12 x 0 = 0 := ContinuousAlternatingMap.wedge_zero_right _
theorem bt_w22_zero_left (z : Alt 2) : w22 0 z = 0 := ContinuousAlternatingMap.wedge_zero_left _
theorem bt_w13_zero_right (x : Alt 1) : w13 x 0 = 0 := ContinuousAlternatingMap.wedge_zero_right _

/-- `de^{i+1}` in the standard frame (coefficient of `m̃` is `−2`): `de¹ = −2m̃(e²³+e⁴⁵)`, `de⁶ = −2m̃(e³⁴+e²⁵)`. -/
noncomputable def dstd (m : ℝ) : Fin 6 → Alt 2 :=
  ![(-(2 * m)) • (e2s 2 3 + e2s 4 5), 0, 0, 0, 0, (-(2 * m)) • (e2s 3 4 + e2s 2 5)]

/-- the standard-frame form of `d(v ∧ w)` given `u = dv`, `X = dw` (Leibniz) -/
noncomputable def D2s (Y Z : Alt 2) (v w : Alt 1) : Alt 3 := w21 Y w - w12 v Z

/-- the standard-frame form of `d(u ∧ (v ∧ w))` given the differentials `X, Y, Z` of `u, v, w` -/
noncomputable def D3s (X Y Z : Alt 2) (u v w : Alt 1) : Alt 4 := w22 X (w11 v w) - w13 u (D2s Y Z v w)

theorem bt_nV (m : ℝ) (a b c : Fin 6) (habc : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (0, 3, 4) ∨ (a, b, c) = (2, 3, 5) ∨ (a, b, c) = (1, 4, 5)) :
    D3s (dstd m a) (dstd m b) (dstd m c) (e1s a.succ) (e1s b.succ) (e1s c.succ) = (-(2 * m)) • e4s 2 3 4 5 := by
  rcases habc with h | h | h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
  · simp only [D3s, D2s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk]
    simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right]
    ext v
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
    ring


theorem bt_nJ (m : ℝ) :
    -D2s (dstd m 0) (dstd m 5) (e1s 1) (e1s 6) - D2s (dstd m 1) (dstd m 3) (e1s 2) (e1s 4)
      + D2s (dstd m 2) (dstd m 4) (e1s 3) (e1s 5) = (2 * m) • ReOs := by
  simp only [D2s, dstd, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue,
    Fin.reduceFinMk]
  simp only [bt_w21_add_left, bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right,
    bt_w12_zero_right, bt_w21_e1s, bt_w12_e1s, ReOs]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero,
    Pi.zero_apply, smul_eq_mul, bt_e3s_ev]
  ring

theorem bt_thetaPart (m : ℝ) (Fa : Alt 2) :
    -D3s Fa (dstd m 0) (dstd m 5) (e1s 0) (e1s (0 : Fin 6).succ) (e1s (5 : Fin 6).succ)
      - D3s Fa (dstd m 1) (dstd m 3) (e1s 0) (e1s (1 : Fin 6).succ) (e1s (3 : Fin 6).succ)
      + D3s Fa (dstd m 2) (dstd m 4) (e1s 0) (e1s (2 : Fin 6).succ) (e1s (4 : Fin 6).succ)
    = w22 Fa J0s - w13 (e1s 0) ((2 * m) • ReOs) := by
  rw [← bt_nJ m]
  simp only [D3s, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.isValue, Fin.reduceSucc, bt_w11_e1s, J0s,
    bt_w22_add_right, bt_w22_sub_right, bt_w22_neg_right, bt_w13_add_right, bt_w13_sub_right,
    bt_w13_neg_right]
  abel

end BulkTorsion
end Approx
end EinsteinSmallDiameter
