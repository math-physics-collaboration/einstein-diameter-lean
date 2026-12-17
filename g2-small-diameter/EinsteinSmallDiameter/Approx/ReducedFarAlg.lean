import EinsteinSmallDiameter.Approx.ReducedFarB
import EinsteinSmallDiameter.G2.HodgeStar
import EinsteinSmallDiameter.G2.HodgeItems
import EinsteinSmallDiameter.Existence.CoreStep3Aux1

/-!
# Standard-frame algebra for `red_far`

Exact identity `∗₀P₀k_a = τ₀ Σ_b 𝖬_{ab} k_b` in the standard frame (`m̃ = 1`), with `𝖬 = −½𝖬₀` (`det = −15/4`).
Pieces: the Hodge star of the seven monomials `k_b` (`s8c_star_*`, from `formHodgeStar_expand` and `decide` over strictly increasing
index tuples), `d k_a` in the standard frame (`s8c_Y*`), `𝖲 k_a` (`opS`, through `inner_phi0_expand`, `inner_iotaK_expand`, `s8c_iotaK`).
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion G2


/-- star of e3s as an explicit formula in the signs `eps7`. -/
theorem s8c_star_e3s (a b c : Fin 7) (J : Fin 4 → Fin 7) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (e3s a b c) (fun i => E7.e (J i)) =
      -((1 / 6 : ℝ) * ((eps7 a b c (J 0) (J 1) (J 2) (J 3) : ℝ) - eps7 a c b (J 0) (J 1) (J 2) (J 3)
        - eps7 b a c (J 0) (J 1) (J 2) (J 3) + eps7 b c a (J 0) (J 1) (J 2) (J 3)
        + eps7 c a b (J 0) (J 1) (J 2) (J 3) - eps7 c b a (J 0) (J 1) (J 2) (J 3))) := by
  rw [formHodgeStar_expand (show 3 + 4 = 7 from rfl) _ (fun i => E7.e (J i)), sum_pi_three]
  simp only [ecoef, vol_append_34, bt_e3s_ev]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, E7.coord_e, Nat.factorial]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
    mul_ite, ite_mul, mul_one, mul_zero, zero_mul, one_mul]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]

/-- integer version of the value of `e4s A B C D` on a basis tuple -/
def s8cEv4 (A B C D j0 j1 j2 j3 : Fin 7) : ℤ :=
  (if A = j0 then 1 else 0) * ((if B = j1 then 1 else 0) * ((if C = j2 then 1 else 0) * (if D = j3 then 1 else 0)
        - (if C = j3 then 1 else 0) * (if D = j2 then 1 else 0))
      - (if C = j1 then 1 else 0) * ((if B = j2 then 1 else 0) * (if D = j3 then 1 else 0)
        - (if B = j3 then 1 else 0) * (if D = j2 then 1 else 0))
      + (if D = j1 then 1 else 0) * ((if B = j2 then 1 else 0) * (if C = j3 then 1 else 0)
        - (if B = j3 then 1 else 0) * (if C = j2 then 1 else 0)))
  - (if B = j0 then 1 else 0) * ((if A = j1 then 1 else 0) * ((if C = j2 then 1 else 0) * (if D = j3 then 1 else 0)
        - (if C = j3 then 1 else 0) * (if D = j2 then 1 else 0))
      - (if C = j1 then 1 else 0) * ((if A = j2 then 1 else 0) * (if D = j3 then 1 else 0)
        - (if A = j3 then 1 else 0) * (if D = j2 then 1 else 0))
      + (if D = j1 then 1 else 0) * ((if A = j2 then 1 else 0) * (if C = j3 then 1 else 0)
        - (if A = j3 then 1 else 0) * (if C = j2 then 1 else 0)))
  + (if C = j0 then 1 else 0) * ((if A = j1 then 1 else 0) * ((if B = j2 then 1 else 0) * (if D = j3 then 1 else 0)
        - (if B = j3 then 1 else 0) * (if D = j2 then 1 else 0))
      - (if B = j1 then 1 else 0) * ((if A = j2 then 1 else 0) * (if D = j3 then 1 else 0)
        - (if A = j3 then 1 else 0) * (if D = j2 then 1 else 0))
      + (if D = j1 then 1 else 0) * ((if A = j2 then 1 else 0) * (if B = j3 then 1 else 0)
        - (if A = j3 then 1 else 0) * (if B = j2 then 1 else 0)))
  - (if D = j0 then 1 else 0) * ((if A = j1 then 1 else 0) * ((if B = j2 then 1 else 0) * (if C = j3 then 1 else 0)
        - (if B = j3 then 1 else 0) * (if C = j2 then 1 else 0))
      - (if B = j1 then 1 else 0) * ((if A = j2 then 1 else 0) * (if C = j3 then 1 else 0)
        - (if A = j3 then 1 else 0) * (if C = j2 then 1 else 0))
      + (if C = j1 then 1 else 0) * ((if A = j2 then 1 else 0) * (if B = j3 then 1 else 0)
        - (if A = j3 then 1 else 0) * (if B = j2 then 1 else 0)))

theorem s8c_e4s_ev (A B C D : Fin 7) (J : Fin 4 → Fin 7) :
    e4s A B C D (fun i => E7.e (J i)) = (s8cEv4 A B C D (J 0) (J 1) (J 2) (J 3) : ℝ) := by
  rw [bt_e4s_ev]
  simp only [s8cEv4, E7.coord_e]
  push_cast
  simp only [eq_comm]


theorem s8c_star_eq (a b c A B C D : Fin 7) (s : ℤ)
    (H : ∀ j0 j1 j2 j3 : Fin 7, j0 < j1 → j1 < j2 → j2 < j3 →
      eps7 a b c j0 j1 j2 j3 - eps7 a c b j0 j1 j2 j3 - eps7 b a c j0 j1 j2 j3 + eps7 b c a j0 j1 j2 j3
        + eps7 c a b j0 j1 j2 j3 - eps7 c b a j0 j1 j2 j3 = -6 * s * s8cEv4 A B C D j0 j1 j2 j3) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (e3s a b c) = (s : ℝ) • e4s A B C D := by
  refine ext_increasing _ _ (fun J hJ => ?_)
  rw [s8c_star_e3s, ContinuousAlternatingMap.smul_apply, s8c_e4s_ev, smul_eq_mul]
  have h := H (J 0) (J 1) (J 2) (J 3) (hJ (by decide)) (hJ (by decide)) (hJ (by decide))
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  linarith

theorem s8c_star_016 : o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (e3s 0 1 6) = ((-1 : ℤ) : ℝ) • e4s 2 3 4 5 :=
  s8c_star_eq 0 1 6 2 3 4 5 (-1) (by decide)



/-- integer value of `e3s a b c` on a basis tuple -/
def s8cEv3 (a b c j0 j1 j2 : Fin 7) : ℤ :=
  (if a = j0 then 1 else 0) * (if b = j1 then 1 else 0) * (if c = j2 then 1 else 0)
    - (if a = j0 then 1 else 0) * (if c = j1 then 1 else 0) * (if b = j2 then 1 else 0)
    - (if b = j0 then 1 else 0) * (if a = j1 then 1 else 0) * (if c = j2 then 1 else 0)
    + (if b = j0 then 1 else 0) * (if c = j1 then 1 else 0) * (if a = j2 then 1 else 0)
    + (if c = j0 then 1 else 0) * (if a = j1 then 1 else 0) * (if b = j2 then 1 else 0)
    - (if c = j0 then 1 else 0) * (if b = j1 then 1 else 0) * (if a = j2 then 1 else 0)

theorem s8c_e3s_ev (a b c : Fin 7) (J : Fin 3 → Fin 7) :
    e3s a b c (fun i => E7.e (J i)) = (s8cEv3 a b c (J 0) (J 1) (J 2) : ℝ) := by
  rw [bt_e3s_ev]
  simp only [s8cEv3, E7.coord_e]
  push_cast
  simp only [eq_comm]

theorem s8c_iota_eq (m : Fin 7) (x1 y1 z1 x2 y2 z2 x3 y3 z3 x4 y4 z4 : Fin 7) (c1 c2 c3 c4 : ℤ)
    (H : ∀ j0 j1 j2 : Fin 7, j0 < j1 → j1 < j2 → psiC m j0 j1 j2 =
      c1 * s8cEv3 x1 y1 z1 j0 j1 j2 + c2 * s8cEv3 x2 y2 z2 j0 j1 j2 + c3 * s8cEv3 x3 y3 z3 j0 j1 j2
        + c4 * s8cEv3 x4 y4 z4 j0 j1 j2) :
    iotaPsi m = (c1 : ℝ) • e3s x1 y1 z1 + (c2 : ℝ) • e3s x2 y2 z2 + (c3 : ℝ) • e3s x3 y3 z3
      + (c4 : ℝ) • e3s x4 y4 z4 := by
  refine ext_increasing _ _ (fun J hJ => ?_)
  have hv : (fun i => E7.e (J i)) = ![E7.e (J 0), E7.e (J 1), E7.e (J 2)] := by
    funext i; fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    s8c_e3s_ev]
  rw [hv, iotaPsi_e]
  have h := H (J 0) (J 1) (J 2) (hJ (by decide)) (hJ (by decide))
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  linarith

theorem s8c_iota0 : iotaPsi 0 = ((-1 : ℤ) : ℝ) • e3s 1 2 5 + ((-1 : ℤ) : ℝ) • e3s 1 3 4 + ((1 : ℤ) : ℝ) • e3s 2 3 6
    + ((1 : ℤ) : ℝ) • e3s 4 5 6 := s8c_iota_eq 0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
theorem s8c_iota1 : iotaPsi 1 = ((1 : ℤ) : ℝ) • e3s 0 2 5 + ((1 : ℤ) : ℝ) • e3s 0 3 4 + ((1 : ℤ) : ℝ) • e3s 2 4 6
    + ((-1 : ℤ) : ℝ) • e3s 3 5 6 := s8c_iota_eq 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
theorem s8c_iota2 : iotaPsi 2 = ((-1 : ℤ) : ℝ) • e3s 0 1 5 + ((-1 : ℤ) : ℝ) • e3s 0 3 6 + ((-1 : ℤ) : ℝ) • e3s 1 4 6
    + ((1 : ℤ) : ℝ) • e3s 3 4 5 := s8c_iota_eq 2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
theorem s8c_iota3 : iotaPsi 3 = ((-1 : ℤ) : ℝ) • e3s 0 1 4 + ((1 : ℤ) : ℝ) • e3s 0 2 6 + ((1 : ℤ) : ℝ) • e3s 1 5 6
    + ((-1 : ℤ) : ℝ) • e3s 2 4 5 := s8c_iota_eq 3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
theorem s8c_iota4 : iotaPsi 4 = ((1 : ℤ) : ℝ) • e3s 0 1 3 + ((-1 : ℤ) : ℝ) • e3s 0 5 6 + ((1 : ℤ) : ℝ) • e3s 1 2 6
    + ((1 : ℤ) : ℝ) • e3s 2 3 5 := s8c_iota_eq 4 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
theorem s8c_iota5 : iotaPsi 5 = ((1 : ℤ) : ℝ) • e3s 0 1 2 + ((1 : ℤ) : ℝ) • e3s 0 4 6 + ((-1 : ℤ) : ℝ) • e3s 1 3 6
    + ((-1 : ℤ) : ℝ) • e3s 2 3 4 := s8c_iota_eq 5 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
theorem s8c_iota6 : iotaPsi 6 = ((-1 : ℤ) : ℝ) • e3s 0 2 3 + ((-1 : ℤ) : ℝ) • e3s 0 4 5 + ((-1 : ℤ) : ℝ) • e3s 1 2 4
    + ((1 : ℤ) : ℝ) • e3s 1 3 5 := s8c_iota_eq 6 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)



theorem s8c_Y0 : rfbS 0 (F0s 1) 1 = (-2 : ℝ) • e4s 0 1 2 5 - (2 : ℝ) • e4s 0 1 3 4 + (2 : ℝ) • e4s 0 2 3 6 + (2 : ℝ) • e4s 0 4 5 6 - (3 : ℝ) • e4s 1 2 4 6 + (3 : ℝ) • e4s 1 3 5 6 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring

theorem s8c_Y1 : rfbS 1 (F0s 1) 1 = (5 : ℝ) • e4s 1 2 4 6 - (3 : ℝ) • e4s 2 3 4 5 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring

theorem s8c_Y2 : rfbS 2 (F0s 1) 1 = (5 : ℝ) • e4s 1 3 5 6 + (3 : ℝ) • e4s 2 3 4 5 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring

theorem s8c_Y3 : rfbS 3 (F0s 1) 1 = (-2 : ℝ) • e4s 2 3 4 5 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring

theorem s8c_Y4 : rfbS 4 (F0s 1) 1 = (-2 : ℝ) • e4s 2 3 4 5 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring

theorem s8c_Y5 : rfbS 5 (F0s 1) 1 = (-2 : ℝ) • e4s 2 3 4 5 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring

theorem s8c_Y6 : rfbS 6 (F0s 1) 1 = (-2 : ℝ) • e4s 2 3 4 5 := by
  simp only [rfbS, D3s, D2s, F0s, dstd, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.isValue, Fin.reduceSucc, Fin.reduceFinMk, one_smul]
  simp only [bt_w22_add_left, bt_w22_smul_left, bt_w22_add_right, bt_w22_zero_left, bt_w21_add_left,
      bt_w21_smul_left, bt_w21_zero_left, bt_w12_add_right, bt_w12_smul_right, bt_w12_zero_right,
      bt_w13_add_right, bt_w13_sub_right, bt_w13_smul_right, bt_w11_e1s, bt_w21_e1s, bt_w12_e1s, bt_w22_e2s, bt_w13_e1s,
      bt_w13_zero_right, bt_w13_neg_right, smul_zero, zero_add, add_zero, sub_zero, zero_sub, bt_w22_sub_right,
      bt_w22_sub_left]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.neg_apply, ContinuousAlternatingMap.coe_zero, Pi.zero_apply,
      smul_eq_mul, bt_e4s_ev]
  ring


/-- The seven standard three-forms `k_a` (`θ∧e¹⁶, θ∧e²⁴, θ∧e³⁵, V_σ, V_{σθ₃}, V_{σθ₁}, V_{σθ₂}`) on `ℝ⁷`. -/
noncomputable def s8cK (a : Fin 7) : Alt 3 :=
  match a with
  | 0 => e3s 0 1 6 | 1 => e3s 0 2 4 | 2 => e3s 0 3 5 | 3 => e3s 1 2 3
  | 4 => e3s 1 4 5 | 5 => e3s 3 4 6 | 6 => e3s 2 5 6

/-- The four-forms `∗₀ k_a = ± (monomial)`. -/
noncomputable def s8cK4 (a : Fin 7) : Alt 4 :=
  match a with
  | 0 => e4s 2 3 4 5 | 1 => e4s 1 3 5 6 | 2 => e4s 1 2 4 6 | 3 => e4s 0 4 5 6
  | 4 => e4s 0 2 3 6 | 5 => e4s 0 1 2 5 | 6 => e4s 0 1 3 4

/-- The signs in `∗₀ k_a = s_a (monomial)`. -/
def s8cSg (a : Fin 7) : ℤ := ![-1, 1, 1, 1, 1, -1, -1] a

/-- `∗₀ k_a = ± e⁴`. -/
theorem s8c_star_K (a : Fin 7) :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) (s8cK a) = (s8cSg a : ℝ) • s8cK4 a := by
  fin_cases a
  · exact s8c_star_eq 0 1 6 2 3 4 5 (-1) (by decide)
  · exact s8c_star_eq 0 2 4 1 3 5 6 1 (by decide)
  · exact s8c_star_eq 0 3 5 1 2 4 6 1 (by decide)
  · exact s8c_star_eq 1 2 3 0 4 5 6 1 (by decide)
  · exact s8c_star_eq 1 4 5 0 2 3 6 1 (by decide)
  · exact s8c_star_eq 3 4 6 0 1 2 5 (-1) (by decide)
  · exact s8c_star_eq 2 5 6 0 1 3 4 (-1) (by decide)


end Approx
end EinsteinSmallDiameter
