import EinsteinSmallDiameter.Existence.CoreProduct

/-!
# Helpers of `CoreHodgeN.lean` (first group of lemmas)

Elementary algebra for 1-forms on `ℝ⁷` (additivity, splitting along `ℝ³ × E4`), and `x`-independence of
the pieces `dxⁱ`, `Wᵢ` of `φ_N`. Names carry the prefix `chna_`.
-/

open scoped ContDiff Manifold Topology
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxA

open Construction CoreProduct

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (Y : CoreY)

theorem chna_upd1 (z : E7) : Function.update (![0] : Fin 1 → E7) 0 z = ![z] := by
  ext i; fin_cases i; simp

/-- A `1`-form is additive on the single argument. -/
theorem chna_one_lin (f : Alt 1) (x y : E7) : f ![x + y] = f ![x] + f ![y] := by
  have h := f.map_update_add ![0] 0 x y
  rwa [chna_upd1, chna_upd1, chna_upd1] at h

theorem chna_one_smul (f : Alt 1) (c : ℝ) (x : E7) : f ![c • x] = c * f ![x] := by
  have h := f.map_update_smul ![0] 0 c x
  rwa [chna_upd1, chna_upd1] at h

theorem chna_one_sum (f : Alt 1) (a : Fin 3 → ℝ) (X : Fin 3 → E7) :
    f ![∑ i, a i • X i] = ∑ i, a i * f ![X i] := by
  have : ∀ s : Finset (Fin 3), f ![∑ i ∈ s, a i • X i] = ∑ i ∈ s, a i * f ![X i] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have := chna_one_smul f 0 0
      simpa using this
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.sum_insert hj, chna_one_lin, ih, chna_one_smul]
  exact this _

/-- Every vector of `ℝ⁷` is `∑ aᵢ Xᵢ + ι b`. -/
theorem chna_v0_decomp (a : E3) (b : E4) :
    e37 (a, b) = (∑ i : Fin 3, a i • Xv i) + incYL b := by
  have ha : ((a, b) : E3 × E4) = (∑ i : Fin 3, a i • ((EuclideanSpace.single i 1 : E3), (0 : E4))) +
      ((0 : E3), b) := by
    refine Prod.ext ?_ ?_
    · ext j
      simp [Prod.fst_sum, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [ha, map_add, map_sum]
  simp only [map_smul, Xv, incYL]
  rfl

/-- `dxⁱ` does not depend on `x`. -/
theorem chna_dx_indep (x x' : E3) (y : Y.ah.Y) (i : Fin 3) :
    atPoint (dxN Y i) (x', y) = atPoint (dxN Y i) (x, y) := by
  ext v
  have hv : v = ![v 0] := by ext j; fin_cases j; rfl
  rw [hv, dxN_apply, dxN_apply]

/-- `Wᵢ` (pulled back from `Y`) does not depend on `x`. -/
theorem chna_W_indep (x x' : E3) (y : Y.ah.Y) (i : Fin 3) :
    atPoint (WN Y i) (x', y) = atPoint (WN Y i) (x, y) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext j; fin_cases j <;> rfl
  rw [hv, WN_apply, WN_apply]

end CoreHodgeNAuxA
end Existence
end EinsteinSmallDiameter
