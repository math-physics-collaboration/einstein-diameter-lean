import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDt
import EinsteinSmallDiameter.Existence.SpacesFlat

/-!
# Helpers 2: pointwise algebra: `⟨α, Z♭⟩ = α(Z)`, `inner3φ = innerKφ`

Proofs for `SolvInstStepsSplitR.lean`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- Helper `grpD_altInnerK_one` (statement and use: see the module docstring). -/
theorem grpD_altInnerK_one (ℓ ℓ' : E7 →L[ℝ] ℝ) :
    altInnerK 1 (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) ℓ') =
      ∑ i : Fin 7, ℓ (E7.e i) * ℓ' (E7.e i) := by
  unfold altInnerK
  rw [Nat.factorial_one]
  simp only [Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, one_mul]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 7)) _ _ (fun f => ?_)
  simp [Equiv.funUnique]

/-- Helper `grpD_innerK_flat` (statement and use: see the module docstring). -/
theorem grpD_innerK_flat (A : E7 ≃L[ℝ] E7) (α : Alt 1) (Z : E7) :
    altInnerK 1 (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) α)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
        (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
          ((innerSL ℝ (A Z)).comp (A : E7 →L[ℝ] E7)))) = α (fun _ => Z) := by
  obtain ⟨ℓ, rfl⟩ := (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).surjective α
  have hp : ∀ (B : E7 →L[ℝ] E7) (m : E7 →L[ℝ] ℝ),
      pullAlt B (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) m) =
        ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (m.comp B) := by
    intro B m; ext v; simp [pullAlt]
  rw [hp, hp, grpD_altInnerK_one]
  have h1 : ∀ i : Fin 7, (((innerSL ℝ (A Z)).comp (A : E7 →L[ℝ] E7)).comp
      ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) (E7.e i) = E7.coord i (A Z) := by
    intro i
    simp [E7.inner_e_right]
  simp only [h1]
  have h2 : ∑ i : Fin 7, (ℓ.comp ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) (E7.e i) *
      E7.coord i (A Z) = ℓ (A.symm (A Z)) := by
    conv_rhs => rw [E7.eq_sum_e (A Z)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [mul_comm]
  rw [h2]
  simp

/-- Helper `grpD_altInner3_eq` (statement and use: see the module docstring). -/
theorem grpD_altInner3_eq (a b : Alt 3) : altInner3 a b = altInnerK 3 a b := by
  unfold altInner3 altInnerK
  rw [G2.sum_pi_three]
  norm_num [Nat.factorial]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  have : (fun m : Fin 3 => E7.e (![i, j, k] m)) = ![E7.e i, E7.e j, E7.e k] := by
    ext m; fin_cases m <;> rfl
  rw [this]

/-- Helper `grpD_inner3_eq` (statement and use: see the module docstring). -/
theorem grpD_inner3_eq (w a b : Alt 3) : inner3φ w a b = innerKφ w a b := by
  unfold inner3φ innerKφ
  exact grpD_altInner3_eq _ _

end Existence
end EinsteinSmallDiameter
