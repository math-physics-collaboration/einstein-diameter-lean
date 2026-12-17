import EinsteinSmallDiameter.Existence.CoreAsdAux1
import Mathlib.Analysis.InnerProductSpace.Orientation

open Module TauCeti Set
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open AsdAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [_i : Fact (finrank ℝ V = 4)] (o : Orientation ℝ V (Fin 4))
  (F : OrthonormalBasis (Fin 4) ℝ V) (s : ℝ) (hs : o.volumeForm ⇑F = s)

include hs in
theorem vol_perm_s (σ : Equiv.Perm (Fin 4)) :
    o.volumeForm (fun i => F (σ i)) = s * (Equiv.Perm.sign σ : ℤ) := by
  have h := o.volumeForm.map_perm (⇑F) σ
  simp only [Function.comp_def] at h
  rw [h, hs, Units.smul_def]
  simp [mul_comm]

include hs in
theorem vol_swap_s (v : Fin 4 → V) {i j : Fin 4} (h : i ≠ j) :
    o.volumeForm (v ∘ Equiv.swap i j) = - o.volumeForm v :=
  o.volumeForm.map_swap v h

include hs in
theorem v0123 : o.volumeForm ![F 0, F 1, F 2, F 3] = s := by
  have := vol_perm_s o F s hs 1
  have e : (fun i => F ((1 : Equiv.Perm (Fin 4)) i)) = ![F 0, F 1, F 2, F 3] := by
    funext i; fin_cases i <;> rfl
  rw [e] at this
  simpa using this

include hs in
theorem v0132 : o.volumeForm ![F 0, F 1, F 3, F 2] = -s := by
  have := vol_swap_s o F s hs (![F 0, F 1, F 2, F 3]) (i := 2) (j := 3) (by decide)
  have e : (![F 0, F 1, F 2, F 3] ∘ Equiv.swap 2 3) = ![F 0, F 1, F 3, F 2] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, v0123 o F s hs] at this
  exact this

include hs in
theorem v0213 : o.volumeForm ![F 0, F 2, F 1, F 3] = -s := by
  have := vol_swap_s o F s hs (![F 0, F 1, F 2, F 3]) (i := 1) (j := 2) (by decide)
  have e : (![F 0, F 1, F 2, F 3] ∘ Equiv.swap 1 2) = ![F 0, F 2, F 1, F 3] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, v0123 o F s hs] at this
  exact this

include hs in
theorem v0231 : o.volumeForm ![F 0, F 2, F 3, F 1] = s := by
  have := vol_swap_s o F s hs (![F 0, F 2, F 1, F 3]) (i := 2) (j := 3) (by decide)
  have e : (![F 0, F 2, F 1, F 3] ∘ Equiv.swap 2 3) = ![F 0, F 2, F 3, F 1] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, v0213 o F s hs] at this
  linarith

include hs in
theorem v0321 : o.volumeForm ![F 0, F 3, F 2, F 1] = -s := by
  have := vol_swap_s o F s hs (![F 0, F 1, F 2, F 3]) (i := 1) (j := 3) (by decide)
  have e : (![F 0, F 1, F 2, F 3] ∘ Equiv.swap 1 3) = ![F 0, F 3, F 2, F 1] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, v0123 o F s hs] at this
  exact this

include hs in
theorem v0312 : o.volumeForm ![F 0, F 3, F 1, F 2] = s := by
  have := vol_swap_s o F s hs (![F 0, F 3, F 2, F 1]) (i := 2) (j := 3) (by decide)
  have e : (![F 0, F 3, F 2, F 1] ∘ Equiv.swap 2 3) = ![F 0, F 3, F 1, F 2] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, v0321 o F s hs] at this
  linarith

include hs in
theorem star_E01_s (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 0, F 1]) = s • E2 ![F 2, F 3] := by
  refine ext_basis2 F fun p q hpq => ?_
  rw [star_apply_E2, ContinuousAlternatingMap.smul_apply, E2_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    first | volzero | exact v0123 o F s hs | exact v0132 o F s hs

include hs in
theorem star_E02_s (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 0, F 2]) = (-s) • E2 ![F 1, F 3] := by
  refine ext_basis2 F fun p q hpq => ?_
  rw [star_apply_E2, ContinuousAlternatingMap.smul_apply, E2_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    first | volzero | exact v0213 o F s hs | exact v0231 o F s hs

include hs in
theorem star_E03_s (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 0, F 3]) = s • E2 ![F 1, F 2] := by
  refine ext_basis2 F fun p q hpq => ?_
  rw [star_apply_E2, ContinuousAlternatingMap.smul_apply, E2_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    first | volzero | exact v0312 o F s hs | exact v0321 o F s hs


section Neg
variable (hs' : o.volumeForm ⇑F = -1)
include hs'

theorem sE01 (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 0, F 1]) = -E2 ![F 2, F 3] := by
  rw [star_E01_s o F (-1) hs']; exact neg_one_smul ℝ (E2 _)
theorem sE02 (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 0, F 2]) = E2 ![F 1, F 3] := by
  rw [star_E02_s o F (-1) hs']; simp
theorem sE03 (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 0, F 3]) = -E2 ![F 1, F 2] := by
  rw [star_E03_s o F (-1) hs']; exact neg_one_smul ℝ (E2 _)

theorem sE23 (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 2, F 3]) = -E2 ![F 0, F 1] := by
  have h := congrArg (o.formHodgeStar hkl) (sE01 o F hs' hkl)
  rw [Orientation.formHodgeStar_formHodgeStar_of_even o even_two, map_neg] at h
  have := neg_eq_iff_eq_neg.mp h.symm
  exact this
theorem sE13 (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 1, F 3]) = E2 ![F 0, F 2] := by
  have h := congrArg (o.formHodgeStar hkl) (sE02 o F hs' hkl)
  rw [Orientation.formHodgeStar_formHodgeStar_of_even o even_two] at h
  exact h.symm
theorem sE12 (hkl : 2 + 2 = finrank ℝ V) :
    o.formHodgeStar hkl (E2 ![F 1, F 2]) = -E2 ![F 0, F 3] := by
  have h := congrArg (o.formHodgeStar hkl) (sE03 o F hs' hkl)
  rw [Orientation.formHodgeStar_formHodgeStar_of_even o even_two, map_neg] at h
  exact neg_eq_iff_eq_neg.mp h.symm

end Neg


section Main
variable (hs' : o.volumeForm ⇑F = -1)
include hs'

theorem W_decomp (W : V [⋀^Fin 2]→L[ℝ] ℝ) (a b c d : Fin 4) (ca cb : ℝ)
    (hW : ∀ p q : Fin 4, p ≠ q → W ![F p, F q] =
      ca * ((if a = p then 1 else 0) * (if b = q then 1 else 0) - (if a = q then 1 else 0) * (if b = p then 1 else 0))
      + cb * ((if c = p then 1 else 0) * (if d = q then 1 else 0) - (if c = q then 1 else 0) * (if d = p then 1 else 0))) :
    W = ca • E2 ![F a, F b] + cb • E2 ![F c, F d] := by
  refine ext_basis2 F fun p q hpq => ?_
  rw [hW p q hpq]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, E2_apply,
    smul_eq_mul]

end Main

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
