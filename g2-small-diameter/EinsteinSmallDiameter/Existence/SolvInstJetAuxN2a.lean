import EinsteinSmallDiameter.Existence.CoreVectorVAux2

/-!
# `wedge_curry_zero`, evaluated form (helper of `SolvInstJetAuxN`)

Kept in a file of its own with minimal imports: with the imports of `SolvInstJetAuxG` the same proof
hits the elaborator's recursion limit (instance search changes the defeq path); see `SolvInstJetAuxN2`.
-/

open scoped Manifold ContDiff
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvJetAux
open G2 E7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `(k, l) = (3, 3 + 1)` wedge at `v ∘ Fin.cast` is the `(3, 4)` wedge at `v` (abstract atoms). -/
theorem nj_cast_a (A : Alt 3) (b : Alt 4) (v : Fin 7 → E7) (h : 3 + (3 + 1) = 3 + 1 + 3) :
    ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b (v ∘ Fin.cast h) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b : Alt 7) v := by
  have hc : (v ∘ Fin.cast h : Fin (3 + (3 + 1)) → E7) = v := rfl
  refine (congrArg (fun u : Fin (3 + (3 + 1)) → E7 =>
    ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b u) hc).trans ?_
  exact congrArg (fun F : Alt (3 + 4) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b : Alt (3 + 4)) =
      ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `(k, l) = (3 + 1, 3)` wedge is the `(4, 3)` wedge (abstract atoms). -/
theorem nj_cast_b (a : Alt 4) (B : Alt 3) (v : Fin 7 → E7) :
    ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) a B v =
      (ContinuousAlternatingMap.wedge (k := 4) (l := 3) a B : Alt 7) v :=
  congrArg (fun F : Alt (4 + 3) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) a B : Alt (4 + 3)) =
      ContinuousAlternatingMap.wedge (k := 4) (l := 3) a B)

/-- Generic (any degrees) form of `ι_Z (a ∧ b) = 0` when `a ∧ b = 0`, evaluated on `w`. -/
theorem nj_clpw_gen {k l : ℕ} (A : Alt (k + 1)) (b : Alt (l + 1)) (Z : E7)
    (hz : ContinuousAlternatingMap.wedge A b = 0) (w : Fin (k + 1 + l) → E7) :
    ContinuousAlternatingMap.wedge (k := k) (l := l + 1) (A.curryLeft Z) b
        (w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) +
      (-1 : ℝ) ^ (k + 1) • ContinuousAlternatingMap.wedge (k := k + 1) (l := l) A (b.curryLeft Z) w = 0 := by
  rw [ContinuousAlternatingMap.wedge_def] at hz
  have key := ContinuousAlternatingMap.curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) A b Z w
  rw [hz] at key
  have hk0 : (ContinuousAlternatingMap.curryLeft
      (0 : E7 [⋀^Fin (k + 1 + (l + 1))]→L[ℝ] ℝ) Z) w = 0 := by simp
  rw [hk0] at key
  rw [← ContinuousAlternatingMap.wedge_def, ← ContinuousAlternatingMap.wedge_def] at key
  exact key.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `(ι_Z a) ∧ b + a ∧ (ι_Z b) = 0` on a tuple `w : Fin 7 → E7`, for 4-forms `a, b`
(an 8-form vanishes in dimension 7). -/
theorem nj_wcz_apply (a b : Alt 4) (Z : E7) (w : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge (a.curryLeft Z) b : Alt 7) w +
      (ContinuousAlternatingMap.wedge a (b.curryLeft Z) : Alt 7) w = 0 := by
  have hz : ContinuousAlternatingMap.wedge (k := 4) (l := 4) a b = 0 :=
    ContinuousAlternatingMap.eq_zero_of_finrank_lt _ (by rw [G2.finrank_E7.out]; simp)
  have key := nj_clpw_gen (k := 3) (l := 3) a b Z hz w
  have h4 : ((-1 : ℝ)) ^ (3 + 1) = 1 := by norm_num
  rw [h4, one_smul] at key
  rw [nj_cast_a, nj_cast_b] at key
  exact key

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- 8-forms vanish in dimension 7: `ι_Z(a ∧ b) = 0` for 4-forms, i.e.
`(ι_Z a) ∧ b + a ∧ (ι_Z b) = 0` (proved evaluated on `v : Fin 7 → E7`). -/
theorem nj_wedge_curry_zero (a b : Alt 4) (Z : E7) :
    (ContinuousAlternatingMap.wedge (a.curryLeft Z) b : Alt 7) +
      (ContinuousAlternatingMap.wedge a (b.curryLeft Z) : Alt 7) = 0 := by
  refine ContinuousAlternatingMap.ext fun (v : Fin 7 → E7) => ?_
  exact (ContinuousAlternatingMap.add_apply _ _ _).trans (nj_wcz_apply a b Z v)

end SolvJetAux
end Existence
end EinsteinSmallDiameter
