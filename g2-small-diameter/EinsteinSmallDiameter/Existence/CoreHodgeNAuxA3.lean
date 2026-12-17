import EinsteinSmallDiameter.Existence.CoreFrame
import EinsteinSmallDiameter.Existence.CoreProduct

/-!
# Helpers of `CoreHodgeN.lean` (first group), part 3: `Xᵢ` is a unit vector of `g_{φ_N}`

`chna_adaptedMap_Xv_norm`: `‖Ξ_p Xᵢ‖ = 1`, and the norm bound `formNorm (φ_N) (ι_{Xᵢ} η) ≤ formNorm (φ_N) η`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreHodgeNAuxA3

open Construction CoreProduct CoreFrame

variable (Y : CoreY)

theorem chna_adaptedCoords_Xv (p : E3 × Y.ah.Y) (m : Fin 7) (i : Fin 3) :
    adaptedCoords Y p m (Xv i) = if (m : ℕ) = (i : ℕ) then 1 else 0 := by
  unfold adaptedCoords Xv
  by_cases h : (m : ℕ) < 3
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    simp [Fin.ext_iff]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
    have : ¬ (m : ℕ) = (i : ℕ) := by have := i.2; omega
    simp only [this, ite_false]
    exact inner_zero_right _

/-- `Ξ_p Xᵢ` is a unit vector. -/
theorem chna_adaptedMap_Xv_norm (p : E3 × Y.ah.Y) (i : Fin 3) : ‖adaptedMap Y p (Xv i)‖ = 1 := by
  have h2 : ‖adaptedMap Y p (Xv i)‖ ^ 2 = 1 := by
    rw [E7.norm_sq_eq]
    simp only [adaptedMap_apply, adaptedFun, E7.coord_ofFun, chna_adaptedCoords_Xv, Fin.sum_univ_seven]
    fin_cases i <;> simp [signN, permN]
  have h0 : 0 ≤ ‖adaptedMap Y p (Xv i)‖ := norm_nonneg _
  nlinarith

/-- Contraction with `Xᵢ` does not increase the `formNorm` of `φ_N`. -/
theorem chna_formNorm_curryLeft_le {k : ℕ} (p : E3 × Y.ah.Y) (η : Alt (k + 1)) (i : Fin 3) :
    formNorm (phiN Y p) (η.curryLeft (Xv i)) ≤ formNorm (phiN Y p) η := by
  rw [formNorm_phiN, formNorm_phiN]
  set Ξ := adaptedMap Y p
  set A : E7 →L[ℝ] E7 := ((Ξ.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
  have key : pullAlt A (η.curryLeft (Xv i)) = (pullAlt A η).curryLeft (Ξ (Xv i)) := by
    ext v
    have hA : A (Ξ (Xv i)) = Xv i := Ξ.symm_apply_apply _
    show η.curryLeft (Xv i) (A ∘ v) = η (A ∘ (Fin.cons (Ξ (Xv i)) v : Fin (k + 1) → E7))
    rw [ContinuousAlternatingMap.curryLeft_apply_apply]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa using hA.symm
    · simp
  rw [key]
  calc ‖(pullAlt A η).curryLeft (Ξ (Xv i))‖
      ≤ ‖(pullAlt A η).curryLeft‖ * ‖Ξ (Xv i)‖ := ((pullAlt A η).curryLeft).le_opNorm _
    _ = ‖pullAlt A η‖ := by
      rw [ContinuousAlternatingMap.norm_curryLeft, chna_adaptedMap_Xv_norm, mul_one]

end CoreHodgeNAuxA3
end Existence
end EinsteinSmallDiameter
