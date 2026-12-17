import EinsteinSmallDiameter.Existence.SolvInstSteps
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux2

/-!
# Helpers (1): easy lemmas of `SolvInstStepsSplit.lean`

`regF_of_nat_aux`, `regV_of_nat_aux`, `transfer_identity_aux`, `smooth_sol_of_reg_aux`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- Regularity at integer orders gives every order (forms). -/
theorem regF_of_nat_aux {D : SevenManifold} {k : ℕ} {r : ℝ} (u : HF D k r)
    (h : ∀ n : ℕ, 1 ≤ n → RegF (n : ℝ) u) (hr : r ≤ 1) : ∀ s : ℝ, 1 ≤ s → RegF s u := by
  intro s hs
  have h1 : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have h2 : 1 ≤ ⌈s⌉₊ := by
    have : (0 : ℝ) < s := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  exact GrpC.regF_mono u (hr.trans hs) h1 (h _ h2)

/-- The same for vector fields. -/
theorem regV_of_nat_aux {D : SevenManifold} {r : ℝ} (V : HVF D r)
    (h : ∀ n : ℕ, 1 ≤ n → RegV (n : ℝ) V) (hr : r ≤ 1) : ∀ s : ℝ, 1 ≤ s → RegV s V := by
  intro s hs
  have h1 : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
  have h2 : 1 ≤ ⌈s⌉₊ := by
    have : (0 : ℝ) < s := by linarith
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  exact GrpC.regV_mono V (hr.trans hs) h1 (h _ h2)

/-- The transfer identity. -/
theorem transfer_identity_aux (Φ : XH O ≃L[ℝ] XTH O) (WT : XH O →L[ℝ] HVF D.toSevenManifold 2)
    (hΦ : ∀ x, XTH.val O (Φ x) = XH.val O x - O.gmap2 (WT x))
    (Pg : HVF D.toSevenManifold 2 →L[ℝ] YH O)
    (hPg : ∀ W, (YH.val O (Pg W)).fst = O.P (O.gmap2 W) ∧ (YH.val O (Pg W)).snd = O.dP (O.gmap2 W))
    (x : XH O) : PTc O (Φ x) = Pc O x - Pg (WT x) := by
  have e1 : ((YH.val O (PTc O (Φ x))).fst = O.P (XTH.val O (Φ x))) ∧
      (YH.val O (PTc O (Φ x))).snd = O.dP (XTH.val O (Φ x)) := (exists_PTc O).choose_spec (Φ x)
  have e2 : ((YH.val O (Pc O x)).fst = O.P (XH.val O x)) ∧
      (YH.val O (Pc O x)).snd = O.dP (XH.val O x) := (exists_Pc O).choose_spec x
  have e3 := hPg (WT x)
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
  refine Prod.ext ?_ ?_
  · show (YH.val O (PTc O (Φ x))).fst = (YH.val O (Pc O x)).fst - (YH.val O (Pg (WT x))).fst
    rw [e1.1, e2.1, e3.1, hΦ, map_sub]
  · show (YH.val O (PTc O (Φ x))).snd = (YH.val O (Pc O x)).snd - (YH.val O (Pg (WT x))).snd
    rw [e1.2, e2.2, e3.2, hΦ, map_sub]

end GrpF
end Existence
end EinsteinSmallDiameter
