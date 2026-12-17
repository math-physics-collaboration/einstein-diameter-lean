import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux6

/-!
# Helpers (6b): the antisymmetry for `4`-forms with the degree `3 + 4`

`Aux6` proves the Leibniz step for a generic normed space `E` and degrees `3 + (3 + 1)`.  Instantiating
it at `E7` produces `wedge` applications whose implicit instance arguments differ syntactically from the
ones of `Alt k`, and the conversion to the degree `3 + 4` of `sdoW44` then dies in the kernel (deep
recursion).  Here the Leibniz step is proved directly for `Alt` on `E7` (same proof as `Aux6.leib_gen`),
and converted to degree `3 + 4` by cast lemmas of the type
`wedge (k := 3 + 1) … = wedge (k := 4) …` (`rfl` inside `Alt (4 + 3)`, as in `GrpE.cast43`).
-/

open scoped Manifold ContDiff
open TauCeti

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

theorem alt_vanish_E7 {n : ℕ} (hn : 7 < n) (f : Alt n) (v : Fin n → E7) : f v = 0 :=
  alt_vanish_gen (E := E7) finrank_euclideanSpace_fin hn f v

theorem leib_E7 {k l : ℕ} (hkl : 7 < k + 1 + (l + 1))
    (a : Alt (k + 1)) (b : Alt (l + 1)) (Z : E7) (w : Fin (k + 1 + l) → E7) :
    ContinuousAlternatingMap.wedge (a.curryLeft Z) b (w ∘ Fin.cast (show k + (l + 1) = k + 1 + l by omega)) +
      (-1 : ℝ) ^ (k + 1) • ContinuousAlternatingMap.wedge a (b.curryLeft Z) w = 0 := by
  have h := ContinuousAlternatingMap.curryLeft_pairedWedge (ContinuousLinearMap.mul ℝ ℝ) a b Z w
  have h0 : (ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℝ).continuous₂ a b).curryLeft Z w = 0 := by
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    exact alt_vanish_E7 hkl _ _
  rw [h0] at h
  exact h.symm

theorem cast34_gen (A : Alt 3) (b : Alt 4) (v : Fin 7 → E7)
    (h : 3 + (3 + 1) = 3 + 1 + 3) :
    ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b (v ∘ Fin.cast h) =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b : Alt 7) v := by
  have hc : (v ∘ Fin.cast h : Fin (3 + (3 + 1)) → E7) = v := rfl
  refine (congrArg (fun u : Fin (3 + (3 + 1)) → E7 =>
    ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b u) hc).trans ?_
  exact congrArg (fun F : Alt (3 + 4) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 3) (l := 3 + 1) A b : Alt (3 + 4)) =
      ContinuousAlternatingMap.wedge (k := 3) (l := 4) A b)

theorem cast43_gen (A : Alt 4) (b : Alt 3) (v : Fin 7 → E7) :
    ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) A b v =
      (ContinuousAlternatingMap.wedge (k := 4) (l := 3) A b : Alt 7) v :=
  congrArg (fun F : Alt (4 + 3) => F v)
    (rfl : (ContinuousAlternatingMap.wedge (k := 3 + 1) (l := 3) A b : Alt (4 + 3)) =
      ContinuousAlternatingMap.wedge (k := 4) (l := 3) A b)

theorem swap43_gen (A : Alt 4) (F : Alt 3) (v : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge (k := 4) (l := 3) A F : Alt 7) v =
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) F A : Alt 7) v := by
  have h := ContinuousAlternatingMap.wedge_comm (k := 4) (l := 3) A F v
  have h2 : (-1 : ℝ) ^ (4 * 3) = 1 := by norm_num
  rw [h2, one_smul] at h
  refine h.trans ?_
  have hc : (v ∘ Fin.cast (Nat.add_comm 3 4) : Fin (3 + 4) → E7) = v := rfl
  exact congrArg (fun u : Fin (3 + 4) → E7 => (ContinuousAlternatingMap.wedge (k := 3) (l := 4) F A) u) hc

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
/-- `ι_Z a ∧ b + ι_Z b ∧ a = 0` for `4`-forms on `E7` (degree `7`). -/
theorem leib44_aux (a b : Alt 4) (Z : E7) (w : Fin 7 → E7) :
    (ContinuousAlternatingMap.wedge (k := 3) (l := 4) (a.curryLeft Z) b : Alt 7) w +
      (ContinuousAlternatingMap.wedge (k := 3) (l := 4) (b.curryLeft Z) a : Alt 7) w = 0 := by
  have h := leib_E7 (k := 3) (l := 3) (by norm_num) a b Z w
  rw [cast34_gen, cast43_gen, swap43_gen] at h
  have h2 : (-1 : ℝ) ^ (3 + 1) = 1 := by norm_num
  rw [h2, one_smul] at h
  exact h

/-- `ι_Z a ∧ b + ι_Z b ∧ a = 0` for `4`-forms on `E7`, in the degree `3 + 4` of `sdoW44`. -/
theorem leib44 (a b : Alt 4) (Z : E7) (w : Fin (3 + 4) → E7) :
    ContinuousAlternatingMap.wedge (a.curryLeft Z) b w +
      ContinuousAlternatingMap.wedge (b.curryLeft Z) a w = 0 :=
  leib44_aux a b Z w

end GrpF
end Existence
end EinsteinSmallDiameter
