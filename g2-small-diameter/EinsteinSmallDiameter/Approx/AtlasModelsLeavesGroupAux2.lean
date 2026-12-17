import EinsteinSmallDiameter.Approx.AtlasModelsLeavesGroupAux1
import Mathlib.Algebra.BigOperators.Fin

/-! Group lemmas G4 (orthonormality of `kbStd`): evaluation of monomials on basis triples. -/

open scoped ContDiff Manifold NNReal ENNReal Topology

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

namespace GroupAux

/-- index triples of the seven monomials. -/
def mono : Fin 7 → Fin 3 → Fin 7 :=
  ![![0, 1, 6], ![0, 2, 4], ![0, 3, 5], ![1, 2, 3], ![1, 4, 5], ![3, 4, 6], ![2, 5, 6]]

theorem kbStd_eq (a : Fin 7) : kbStd a = elemForm (mono a) := by fin_cases a <;> rfl

/-- `0/1` entry. -/
def ind (a b : Fin 7) : ℤ := if a = b then 1 else 0

/-- Integer value of `e^{p0 p1 p2}(e_i,e_j,e_k)`: the 3×3 determinant of `ind`. -/
def detInt (p : Fin 3 → Fin 7) (i j k : Fin 7) : ℤ :=
  ind (p 0) i * ind (p 1) j * ind (p 2) k - ind (p 0) i * ind (p 2) j * ind (p 1) k
  - ind (p 1) i * ind (p 0) j * ind (p 2) k + ind (p 1) i * ind (p 2) j * ind (p 0) k
  + ind (p 2) i * ind (p 0) j * ind (p 1) k - ind (p 2) i * ind (p 1) j * ind (p 0) k

theorem elemForm_basis (p : Fin 3 → Fin 7) (i j k : Fin 7) :
    elemForm p ![E7.e i, E7.e j, E7.e k] = (detInt p i j k : ℝ) := by
  simp only [elemForm, AlternatingMap.coe_toContinuousAlternatingMap,
    AlternatingMap.compLinearMap_apply, Matrix.detRowAlternating_apply, Matrix.det_fin_three,
    detInt, ind]
  simp [coordTuple, Matrix.of_apply, E7.coord_e, eq_comm]

/-- plain seven-term sum -/
def s7 (f : Fin 7 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

theorem orth_int : ∀ a b : Fin 7,
    s7 (fun i => s7 fun j => s7 fun k => detInt (mono a) i j k * detInt (mono b) i j k) =
      if a = b then 6 else 0 := by
  decide +kernel

theorem kbStd_orth' (a b : Fin 7) :
    altInner3 (kbStd a) (kbStd b) = if a = b then 1 else 0 := by
  have h := orth_int a b
  simp only [s7] at h
  unfold altInner3
  simp only [kbStd_eq, elemForm_basis]
  have h' : ∑ i : Fin 7, ∑ j : Fin 7, ∑ k : Fin 7,
      (detInt (mono a) i j k : ℝ) * (detInt (mono b) i j k : ℝ) = if a = b then 6 else 0 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) h
    simp only [Fin.sum_univ_seven]
    push_cast at this
    split_ifs at this ⊢ <;> simpa using this
  rw [h']
  split_ifs <;> norm_num

end GroupAux
end Approx
end EinsteinSmallDiameter
