import EinsteinSmallDiameter.Construction.PrequantumPLDefs
import Mathlib.Tactic.IntervalCases

/-!
# Helper lemmas for the PL lemmas

Evaluation lemmas for the generators of `Π` on points (`pg*`, `pgz*`), the loop vertices
(`vertsRec`, `loopPts_eq`), the normal words (`nwApply`), and the bookkeeping of edge coefficients
(`eE`, `edgeCoeff_cone`). Generated together with `PrequantumPLAux1..`.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma pg0 (y : H) : piGen 0 y = ⟨-y.y1, -y.y2, y.y3 + 2, -y.y4, y.y5, -y.y6 - 2 * y.y4⟩ := by
  simp [piGen, theta1_apply]
lemma pg1 (y : H) : piGen 1 y = ⟨-y.y1 - 2 * y.y3, y.y2 + 2, -y.y3, y.y4, -y.y5, -y.y6 - 2 * y.y5⟩ := by
  simp [piGen, theta2_apply]
lemma pg0i (y : H) : (piGen 0)⁻¹ y = ⟨-y.y1, -y.y2, y.y3 - 2, -y.y4, y.y5, -y.y6 + 2 * y.y4⟩ := by
  simp [piGen, theta1_inv_apply]
lemma pg1i (y : H) : (piGen 1)⁻¹ y = ⟨-y.y1 + 2 * y.y3, y.y2 - 2, -y.y3, y.y4, -y.y5, -y.y6 + 2 * y.y5⟩ := by
  simp [piGen, theta2_inv_apply]
lemma pg2 (y : H) : piGen 2 y = ⟨0 + y.y1 + 2 * y.y3 + 2 * y.y5, 2 + y.y2, 0 + y.y3, 2 + y.y4, 0 + y.y5, 0 + y.y6 + 2 * y.y5⟩ := by
  simp [piGen]; ext <;> simp
lemma pg2i (y : H) : (piGen 2)⁻¹ y = ⟨0 + y.y1 + -2 * y.y3 + -2 * y.y5, -2 + y.y2, 0 + y.y3, -2 + y.y4, 0 + y.y5, 0 + y.y6 + -2 * y.y5⟩ := by
  simp [piGen, ← L_inv]; ext <;> simp
lemma pg3 (y : H) : piGen 3 y = ⟨0 + y.y1 + 2 * y.y3 + -2 * y.y5, 2 + y.y2, 0 + y.y3, -2 + y.y4, 0 + y.y5, 0 + y.y6 + 2 * y.y5⟩ := by
  simp [piGen]; ext <;> simp
lemma pg3i (y : H) : (piGen 3)⁻¹ y = ⟨0 + y.y1 + -2 * y.y3 + 2 * y.y5, -2 + y.y2, 0 + y.y3, 2 + y.y4, 0 + y.y5, 0 + y.y6 + -2 * y.y5⟩ := by
  simp [piGen, ← L_inv]; ext <;> simp
lemma pg4 (y : H) : piGen 4 y = ⟨0 + y.y1, 0 + y.y2, 2 + y.y3, 0 + y.y4, 2 + y.y5, 0 + y.y6 + 2 * y.y4⟩ := by
  simp [piGen]; ext <;> simp
lemma pg4i (y : H) : (piGen 4)⁻¹ y = ⟨0 + y.y1, 0 + y.y2, -2 + y.y3, 0 + y.y4, -2 + y.y5, 0 + y.y6 + -2 * y.y4⟩ := by
  simp [piGen, ← L_inv]; ext <;> simp
lemma pg5 (y : H) : piGen 5 y = ⟨0 + y.y1, 0 + y.y2, 2 + y.y3, 0 + y.y4, -2 + y.y5, 0 + y.y6 + 2 * y.y4⟩ := by
  simp [piGen]; ext <;> simp
lemma pg5i (y : H) : (piGen 5)⁻¹ y = ⟨0 + y.y1, 0 + y.y2, -2 + y.y3, 0 + y.y4, 2 + y.y5, 0 + y.y6 + -2 * y.y4⟩ := by
  simp [piGen, ← L_inv]; ext <;> simp
lemma pg6 (y : H) : piGen 6 y = ⟨2 + y.y1, 0 + y.y2, 0 + y.y3, 0 + y.y4, 0 + y.y5, 2 + y.y6⟩ := by
  simp [piGen]; ext <;> simp
lemma pg6i (y : H) : (piGen 6)⁻¹ y = ⟨-2 + y.y1, 0 + y.y2, 0 + y.y3, 0 + y.y4, 0 + y.y5, -2 + y.y6⟩ := by
  simp [piGen, ← L_inv]; ext <;> simp
lemma pg7 (y : H) : piGen 7 y = ⟨2 + y.y1, 0 + y.y2, 0 + y.y3, 0 + y.y4, 0 + y.y5, -2 + y.y6⟩ := by
  simp [piGen]; ext <;> simp
lemma pg7i (y : H) : (piGen 7)⁻¹ y = ⟨-2 + y.y1, 0 + y.y2, 0 + y.y3, 0 + y.y4, 0 + y.y5, 2 + y.y6⟩ := by
  simp [piGen, ← L_inv]; ext <;> simp
lemma pg0s (y : H) : (Equiv.symm (piGen 0)) y = (piGen 0)⁻¹ y := rfl
lemma pg1s (y : H) : (Equiv.symm (piGen 1)) y = (piGen 1)⁻¹ y := rfl
lemma pg2s (y : H) : (Equiv.symm (piGen 2)) y = (piGen 2)⁻¹ y := rfl
lemma pg3s (y : H) : (Equiv.symm (piGen 3)) y = (piGen 3)⁻¹ y := rfl
lemma pg4s (y : H) : (Equiv.symm (piGen 4)) y = (piGen 4)⁻¹ y := rfl
lemma pg5s (y : H) : (Equiv.symm (piGen 5)) y = (piGen 5)⁻¹ y := rfl
lemma pg6s (y : H) : (Equiv.symm (piGen 6)) y = (piGen 6)⁻¹ y := rfl
lemma pg7s (y : H) : (Equiv.symm (piGen 7)) y = (piGen 7)⁻¹ y := rfl
lemma Hzpow_abel (x : H) (h1 : x.y2 * x.y3 + x.y4 * x.y5 = 0) (h2 : x.y2 * x.y5 + x.y3 * x.y4 = 0) (n : ℤ) :
    x ^ n = ⟨n * x.y1, n * x.y2, n * x.y3, n * x.y4, n * x.y5, n * x.y6⟩ := by
  have hs : ∀ m : ℕ, x ^ m = ⟨m * x.y1, m * x.y2, m * x.y3, m * x.y4, m * x.y5, m * x.y6⟩ := by
    intro m
    induction m with
    | zero => ext <;> simp
    | succ m ih =>
      rw [pow_succ, ih]
      ext <;> simp <;> push_cast <;> first | ring1 | linear_combination (m:ℝ) * h1 | linear_combination (m:ℝ) * h2
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · simpa using hs m
  · rw [zpow_neg, zpow_natCast, hs m]
    ext <;> simp <;> push_cast <;> first | ring1 | linear_combination (m:ℝ)^2 * h1 | linear_combination (m:ℝ)^2 * h2

lemma pgz2 (n : ℤ) (y : H) : (piGen 2 ^ n) y = ⟨0 * (n:ℝ) + y.y1 + 2 * (n:ℝ) * y.y3 + 2 * (n:ℝ) * y.y5, 2 * (n:ℝ) + y.y2, 0 * (n:ℝ) + y.y3, 2 * (n:ℝ) + y.y4, 0 * (n:ℝ) + y.y5, 0 * (n:ℝ) + y.y6 + 2 * (n:ℝ) * y.y5⟩ := by
  have : piGen 2 ^ n = L (⟨0, 2, 0, 2, 0, 0⟩ ^ n) := by
    rw [show piGen 2 = L ⟨0, 2, 0, 2, 0, 0⟩ from by simp [piGen]]
    exact (map_zpow Lhom _ n).symm
  rw [this, Hzpow_abel _ (by norm_num) (by norm_num)]
  ext <;> simp only [L_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring
lemma pgz3 (n : ℤ) (y : H) : (piGen 3 ^ n) y = ⟨0 * (n:ℝ) + y.y1 + 2 * (n:ℝ) * y.y3 + -2 * (n:ℝ) * y.y5, 2 * (n:ℝ) + y.y2, 0 * (n:ℝ) + y.y3, -2 * (n:ℝ) + y.y4, 0 * (n:ℝ) + y.y5, 0 * (n:ℝ) + y.y6 + 2 * (n:ℝ) * y.y5⟩ := by
  have : piGen 3 ^ n = L (⟨0, 2, 0, -2, 0, 0⟩ ^ n) := by
    rw [show piGen 3 = L ⟨0, 2, 0, -2, 0, 0⟩ from by simp [piGen]]
    exact (map_zpow Lhom _ n).symm
  rw [this, Hzpow_abel _ (by norm_num) (by norm_num)]
  ext <;> simp only [L_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring
lemma pgz4 (n : ℤ) (y : H) : (piGen 4 ^ n) y = ⟨0 * (n:ℝ) + y.y1, 0 * (n:ℝ) + y.y2, 2 * (n:ℝ) + y.y3, 0 * (n:ℝ) + y.y4, 2 * (n:ℝ) + y.y5, 0 * (n:ℝ) + y.y6 + 2 * (n:ℝ) * y.y4⟩ := by
  have : piGen 4 ^ n = L (⟨0, 0, 2, 0, 2, 0⟩ ^ n) := by
    rw [show piGen 4 = L ⟨0, 0, 2, 0, 2, 0⟩ from by simp [piGen]]
    exact (map_zpow Lhom _ n).symm
  rw [this, Hzpow_abel _ (by norm_num) (by norm_num)]
  ext <;> simp only [L_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring
lemma pgz5 (n : ℤ) (y : H) : (piGen 5 ^ n) y = ⟨0 * (n:ℝ) + y.y1, 0 * (n:ℝ) + y.y2, 2 * (n:ℝ) + y.y3, 0 * (n:ℝ) + y.y4, -2 * (n:ℝ) + y.y5, 0 * (n:ℝ) + y.y6 + 2 * (n:ℝ) * y.y4⟩ := by
  have : piGen 5 ^ n = L (⟨0, 0, 2, 0, -2, 0⟩ ^ n) := by
    rw [show piGen 5 = L ⟨0, 0, 2, 0, -2, 0⟩ from by simp [piGen]]
    exact (map_zpow Lhom _ n).symm
  rw [this, Hzpow_abel _ (by norm_num) (by norm_num)]
  ext <;> simp only [L_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring
lemma pgz6 (n : ℤ) (y : H) : (piGen 6 ^ n) y = ⟨2 * (n:ℝ) + y.y1, 0 * (n:ℝ) + y.y2, 0 * (n:ℝ) + y.y3, 0 * (n:ℝ) + y.y4, 0 * (n:ℝ) + y.y5, 2 * (n:ℝ) + y.y6⟩ := by
  have : piGen 6 ^ n = L (⟨2, 0, 0, 0, 0, 2⟩ ^ n) := by
    rw [show piGen 6 = L ⟨2, 0, 0, 0, 0, 2⟩ from by simp [piGen]]
    exact (map_zpow Lhom _ n).symm
  rw [this, Hzpow_abel _ (by norm_num) (by norm_num)]
  ext <;> simp only [L_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring
lemma pgz7 (n : ℤ) (y : H) : (piGen 7 ^ n) y = ⟨2 * (n:ℝ) + y.y1, 0 * (n:ℝ) + y.y2, 0 * (n:ℝ) + y.y3, 0 * (n:ℝ) + y.y4, 0 * (n:ℝ) + y.y5, -2 * (n:ℝ) + y.y6⟩ := by
  have : piGen 7 ^ n = L (⟨2, 0, 0, 0, 0, -2⟩ ^ n) := by
    rw [show piGen 7 = L ⟨2, 0, 0, 0, 0, -2⟩ from by simp [piGen]]
    exact (map_zpow Lhom _ n).symm
  rw [this, Hzpow_abel _ (by norm_num) (by norm_num)]
  ext <;> simp only [L_apply, H.mul_y1, H.mul_y2, H.mul_y3, H.mul_y4, H.mul_y5, H.mul_y6] <;> ring
/-- Vertices of the loop of a word through `x`, computed from the outside in. -/
def vertsRec : List (Fin 8 × ℤ) → H → List H
  | [], x => [x]
  | a :: w, x => x :: (vertsRec w x).map (piGen a.1 ^ a.2)

lemma scanl_map_apply (w : List (Fin 8 × ℤ)) (x : H) :
    ∀ g : Equiv.Perm H, ((w.scanl (fun g p => g * piGen p.1 ^ p.2) g).map fun h => h x) =
      (vertsRec w x).map g := by
  induction w with
  | nil => intro g; simp [vertsRec]
  | cons a w ih =>
    intro g
    simp [List.scanl_cons, ih, vertsRec, List.map_map, Function.comp_def]

lemma loopPts_eq (w : List (Fin 8 × ℤ)) : loopPts w = vertsRec w ptO := by
  unfold loopPts
  rw [scanl_map_apply]; simp

lemma nwApply (e0 e1 e2 e3 e4 e5 e6 e7 : ℤ) (y : H) :
    normalWord ![e0, e1, e2, e3, e4, e5, e6, e7] y =
      (piGen 0 ^ e0) ((piGen 1 ^ e1) ((piGen 2 ^ e2) ((piGen 3 ^ e3) ((piGen 4 ^ e4)
        ((piGen 5 ^ e5) ((piGen 6 ^ e6) ((piGen 7 ^ e7) y))))))) := by
  simp [normalWord, List.ofFn_succ, Equiv.Perm.mul_apply]

lemma pgz0 (n : ℤ) (hn : n = 0 ∨ n = 1) (y : H) : (piGen 0 ^ n) y =
    if n = 0 then y else ⟨-y.y1, -y.y2, y.y3 + 2, -y.y4, y.y5, -y.y6 - 2 * y.y4⟩ := by
  rcases hn with rfl | rfl <;> simp [pg0]

lemma pgz1 (n : ℤ) (hn : n = 0 ∨ n = 1) (y : H) : (piGen 1 ^ n) y =
    if n = 0 then y else ⟨-y.y1 - 2 * y.y3, y.y2 + 2, -y.y3, y.y4, -y.y5, -y.y6 - 2 * y.y5⟩ := by
  rcases hn with rfl | rfl <;> simp [pg1]

lemma ilt {a n : ℤ} (h : (a : ℝ) < (n : ℝ)) : a < n := by exact_mod_cast h

lemma ptO_eq : ptO = ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ := by norm_num [ptO]
lemma ptC2_eq : ptC2 = ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ := by norm_num [ptC2]
lemma ptC3_eq : ptC3 = ⟨-6 / 53, 8 / 59, -10 / 61, 12 / 67, -1 / 71, 13 / 73⟩ := by norm_num [ptC3]

/-! ### Edge bookkeeping -/

open Classical in
/-- The antisymmetric edge indicator used in `Chain2.edgeCoeff`. -/
noncomputable def eE (x y a b : H) : ℤ :=
  (if a = x ∧ b = y then 1 else 0) - (if a = y ∧ b = x then 1 else 0)

lemma edgeCoeff_eq (S : Chain2) (x y : H) : S.edgeCoeff x y =
    (S.map fun T => T.1 * (eE x y T.2.2.1 T.2.2.2 - eE x y T.2.1 T.2.2.2 + eE x y T.2.1 T.2.2.1)).sum := rfl

open Classical in
lemma eE_anti (x y a b : H) : eE x y b a = - eE x y a b := by
  unfold eE
  have e1 : (a = y ∧ b = x) ↔ (b = x ∧ a = y) := and_comm
  have e2 : (a = x ∧ b = y) ↔ (b = y ∧ a = x) := and_comm
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  ring

open Classical in
lemma eE_self (x y a : H) : eE x y a a = 0 := by
  unfold eE
  have e1 : (a = y ∧ a = x) ↔ (a = x ∧ a = y) := and_comm
  rw [if_congr e1 rfl rfl]
  ring

lemma tele_sum (f : H → ℤ) : ∀ (L : List H) (a : H),
    (((a :: L).zip L).map fun p => f p.1 - f p.2).sum = f a - f (L.getLastD a) := by
  intro L
  induction L with
  | nil => intro a; simp
  | cons b L ih =>
    intro a
    simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, ih, List.getLastD_cons]
    ring

/-- Edge list of a closed polygon `W` (head = last) coned from `A`: coefficient is `s * Σ eE`. -/
lemma edgeCoeff_cone (s : ℤ) (A : H) (a : H) (L : List H) (hcl : L.getLastD a = a) (x y : H) :
    Chain2.edgeCoeff (((a :: L).zip L).map fun p => (s, A, p.1, p.2)) x y =
      s * (((a :: L).zip L).map fun p => eE x y p.1 p.2).sum := by
  rw [edgeCoeff_eq, List.map_map]
  have h : ∀ p : H × H, ((fun T : ℤ × H × H × H =>
      T.1 * (eE x y T.2.2.1 T.2.2.2 - eE x y T.2.1 T.2.2.2 + eE x y T.2.1 T.2.2.1)) ∘
      fun p : H × H => (s, A, p.1, p.2)) p =
      s * (eE x y p.1 p.2) + s * (eE x y A p.1 - eE x y A p.2) := by
    intro p; simp only [Function.comp]; ring
  rw [List.map_congr_left (fun p _ => h p), List.sum_map_add]
  have := tele_sum (fun q => eE x y A q) L a
  have h2 : (((a :: L).zip L).map fun p => s * (eE x y A p.1 - eE x y A p.2)).sum =
      s * (eE x y A a - eE x y A (L.getLastD a)) := by
    rw [← this, List.sum_map_mul_left]
  have h1 : (((a :: L).zip L).map fun p => s * eE x y p.1 p.2).sum =
      s * (((a :: L).zip L).map fun p => eE x y p.1 p.2).sum := List.sum_map_mul_left _ _ _
  rw [h1, h2, hcl]; simp
end EinsteinSmallDiameter.Construction.PrequantumCert
