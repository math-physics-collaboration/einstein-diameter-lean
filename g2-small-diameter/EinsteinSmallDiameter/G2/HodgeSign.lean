import EinsteinSmallDiameter.G2.HodgeSetup
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The volume form of `o7` on tuples of standard basis vectors

`vol_e_comp : vol(e_{g 0}, …, e_{g 6}) = -sgnProd [g 0, …, g 6]` for every `g : Fin 7 → Fin 7`
(`sgnProd` is the sign function used for `eps7`; it is `0` when two entries coincide).
-/

open scoped RealInnerProductSpace
open Module

namespace EinsteinSmallDiameter
namespace G2
open E7

private theorem Iio_two : Finset.Iio (2 : Fin 7) = {0, 1} := by decide
private theorem Iio_three : Finset.Iio (3 : Fin 7) = {0, 1, 2} := by decide
private theorem Iio_four : Finset.Iio (4 : Fin 7) = {0, 1, 2, 3} := by decide
private theorem Iio_five : Finset.Iio (5 : Fin 7) = {0, 1, 2, 3, 4} := by decide
private theorem Iio_six : Finset.Iio (6 : Fin 7) = {0, 1, 2, 3, 4, 5} := by decide

/-- `sgnProd` of the list of values of `g` is the product of `sign (g j - g i)` over `i < j`. -/
theorem sgnProd_ofFn (g : Fin 7 → Fin 7) :
    sgnProd (List.ofFn fun i => (g i).val) =
      ∏ j : Fin 7, ∏ i ∈ Finset.Iio j, Int.sign ((g j : ℤ) - (g i : ℤ)) := by
  simp only [Fin.prod_univ_seven, Iio_two, Iio_three, Iio_four, Iio_five, Iio_six]
  have h0 : Finset.Iio (0 : Fin 7) = ∅ := by decide
  have h1 : Finset.Iio (1 : Fin 7) = {0} := by decide
  simp [h0, h1, List.ofFn_succ, sgnProd, Finset.prod_insert]
  ring


/-- The standard-basis determinant of a tuple of standard basis vectors. -/
theorem det_e_comp (g : Fin 7 → Fin 7) :
    eb.toBasis.det (fun i => e (g i)) = (sgnProd (List.ofFn fun i => (g i).val) : ℝ) := by
  have hM : eb.toBasis.det (fun i => e (g i)) =
      (Matrix.of fun i j : Fin 7 => if i = g j then (1 : ℝ) else 0).det := by
    rw [Basis.det_apply]
    congr 1
  rw [hM]
  by_cases hg : Function.Injective g
  · set σ := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hg) with hσ
    have hmat : (Matrix.of fun i j : Fin 7 => if i = g j then (1 : ℝ) else 0) =
        (σ⁻¹.toPEquiv.toMatrix : Matrix (Fin 7) (Fin 7) ℝ) := by
      ext i j
      have hiff : (σ.symm i = j) ↔ (i = g j) := by
        rw [Equiv.symm_apply_eq]; exact Iff.rfl
      simp [PEquiv.toMatrix_apply, Equiv.Perm.inv_def, hiff]
    rw [hmat, Matrix.det_permutation, Equiv.Perm.sign_inv, Equiv.Perm.sign_eq_prod_prod_Iio,
      sgnProd_ofFn]
    push_cast
    refine Finset.prod_congr rfl (fun j _ => Finset.prod_congr rfl (fun i hi => ?_))
    have hij : i < j := Finset.mem_Iio.1 hi
    have hne : g i ≠ g j := fun h => (ne_of_lt hij) (hg h)
    have hσg : ∀ i, σ i = g i := fun _ => rfl
    simp only [hσg]
    by_cases hlt : g i < g j
    · have : ((g i : Fin 7) : ℤ) < (g j : ℤ) := by exact_mod_cast hlt
      simp [hlt, Int.sign_eq_one_of_pos (sub_pos.2 this)]
    · have hlt' : g j < g i := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne)
      have : ((g j : Fin 7) : ℤ) < (g i : ℤ) := by exact_mod_cast hlt'
      simp [hlt, Int.sign_eq_neg_one_of_neg (sub_neg.2 this)]
  · obtain ⟨a, b, hab, hne⟩ := by
      simpa [Function.Injective, not_forall] using hg
    have h0 : (Matrix.of fun i j : Fin 7 => if i = g j then (1 : ℝ) else 0).det = 0 :=
      Matrix.det_zero_of_column_eq hne (fun k => by simp [hab])
    have h1 : sgnProd (List.ofFn fun i => (g i).val) = 0 := by
      rw [sgnProd_ofFn]
      rcases lt_or_gt_of_ne hne with h | h
      · exact Finset.prod_eq_zero (Finset.mem_univ b)
          (Finset.prod_eq_zero (Finset.mem_Iio.2 h) (by simp [hab]))
      · exact Finset.prod_eq_zero (Finset.mem_univ a)
          (Finset.prod_eq_zero (Finset.mem_Iio.2 h) (by simp [hab]))
    rw [h0, h1]; simp


/-- **`vol(e_{g 0}, …, e_{g 6}) = -sgnProd [g 0, …, g 6]`** for the orientation `o7`
(`vol = -e⁰¹²³⁴⁵⁶`); in particular it vanishes if two indices coincide. -/
theorem vol_e_comp (g : Fin 7 → Fin 7) :
    o7.volumeForm (fun i => e (g i)) = -(sgnProd (List.ofFn fun i => (g i).val) : ℝ) := by
  rw [vol_o7, neg_apply, det_e_comp]

end G2
end EinsteinSmallDiameter
