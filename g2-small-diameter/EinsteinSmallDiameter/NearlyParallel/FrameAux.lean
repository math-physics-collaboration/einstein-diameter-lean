import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# Generic helpers for `Frame.lean`: linearity bookkeeping and basis independence

On an abstract finite-dimensional real inner product space `V`:

* `Lin F` (`F : V → ℝ` is linear) with closure lemmas, so that "both sides of an identity are
  linear in this vector" can be discharged by `fun_prop`;
* `Lin.ext_basis`: two linear functions agreeing on an orthonormal basis agree;
* `Lin.sum_basis_indep`: `∑ l, F (b' l) * G (b' l)` does not depend on the orthonormal basis `b'`;
* slot lemmas: a (continuous) alternating map is linear in each slot.
-/

open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace NearlyParallel

/-- `F : V → ℝ` is a linear function. -/
@[fun_prop] def Lin {V : Type*} [AddCommGroup V] [Module ℝ V] (F : V → ℝ) : Prop := IsLinearMap ℝ F

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

@[fun_prop] theorem Lin.add {F G : V → ℝ} (hF : Lin F) (hG : Lin G) : Lin (fun x => F x + G x) :=
  ⟨fun x y => by rw [hF.map_add, hG.map_add]; ring,
   fun c x => by rw [hF.map_smul, hG.map_smul]; simp [mul_add]⟩

@[fun_prop] theorem Lin.sub {F G : V → ℝ} (hF : Lin F) (hG : Lin G) : Lin (fun x => F x - G x) :=
  ⟨fun x y => by rw [hF.map_add, hG.map_add]; ring,
   fun c x => by rw [hF.map_smul, hG.map_smul]; simp [mul_sub]⟩

@[fun_prop] theorem Lin.neg {F : V → ℝ} (hF : Lin F) : Lin (fun x => -F x) :=
  ⟨fun x y => by rw [hF.map_add]; ring, fun c x => by rw [hF.map_smul]; simp⟩

@[fun_prop] theorem Lin.mul_const {F : V → ℝ} (hF : Lin F) (c : ℝ) : Lin (fun x => F x * c) :=
  ⟨fun x y => by rw [hF.map_add]; ring, fun a x => by rw [hF.map_smul]; simp; ring⟩

@[fun_prop] theorem Lin.const_mul {F : V → ℝ} (hF : Lin F) (c : ℝ) : Lin (fun x => c * F x) :=
  ⟨fun x y => by rw [hF.map_add]; ring, fun a x => by rw [hF.map_smul]; simp; ring⟩

@[fun_prop] theorem Lin.sum {ι : Type*} (s : Finset ι) {F : ι → V → ℝ} (hF : ∀ i, Lin (F i)) :
    Lin (fun x => ∑ i ∈ s, F i x) :=
  ⟨fun x y => by simp [(hF _).map_add, Finset.sum_add_distrib],
   fun c x => by simp [(hF _).map_smul, Finset.mul_sum]⟩

theorem Lin.zero : Lin (fun _ : V => (0 : ℝ)) := ⟨fun _ _ => by simp, fun _ _ => by simp⟩
end

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[fun_prop] theorem Lin.inner_left (c : V) : Lin (fun x : V => ⟪x, c⟫) :=
  ⟨fun x y => inner_add_left x y c, fun a x => by simp [inner_smul_left]⟩

@[fun_prop] theorem Lin.inner_right (c : V) : Lin (fun x : V => ⟪c, x⟫) :=
  ⟨fun x y => inner_add_right c x y, fun a x => by simp [inner_smul_right]⟩

variable [FiniteDimensional ℝ V]

/-- A linear function `V → ℝ` is a continuous linear map. -/
theorem Lin.exists_clm {F : V → ℝ} (hF : Lin F) : ∃ α : V →L[ℝ] ℝ, ∀ x, α x = F x :=
  ⟨(IsLinearMap.mk' F (hF : IsLinearMap ℝ F)).toContinuousLinearMap, fun x => rfl⟩

/-- Two linear functions agreeing on an orthonormal basis agree. -/
theorem Lin.ext_basis {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {F G : V → ℝ}
    (hF : Lin F) (hG : Lin G) (h : ∀ i, F (b i) = G (b i)) (x : V) : F x = G x := by
  have hF : IsLinearMap ℝ F := hF
  have hG : IsLinearMap ℝ G := hG
  have e : F = G := by
    have : IsLinearMap.mk' F hF = IsLinearMap.mk' G hG :=
      b.toBasis.ext fun i => by
        rw [IsLinearMap.mk'_apply, IsLinearMap.mk'_apply]; simpa using h i
    funext y
    have := congrArg (fun L => L y) this
    simpa only [IsLinearMap.mk'_apply] using this
  rw [e]

/-- The contraction `∑ l, F (b' l) * G (b' l)` of two linear functions does not depend on the
orthonormal basis `b'`. -/
theorem Lin.sum_basis_indep {ι : Type*} [Fintype ι] (b b' : OrthonormalBasis ι ℝ V) {F G : V → ℝ}
    (hF : Lin F) (hG : Lin G) :
    ∑ l, F (b' l) * G (b' l) = ∑ l, F (b l) * G (b l) := by
  obtain ⟨α, hα⟩ := hF.exists_clm
  obtain ⟨β, hβ⟩ := hG.exists_clm
  have key : ∀ c : OrthonormalBasis ι ℝ V, ∑ l, F (c l) * G (c l) =
      ⟪(InnerProductSpace.toDual ℝ V).symm α, (InnerProductSpace.toDual ℝ V).symm β⟫ := by
    intro c
    rw [← c.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [InnerProductSpace.toDual_symm_apply, real_inner_comm,
      InnerProductSpace.toDual_symm_apply, hα, hβ]
  rw [key b', key b]
end

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A continuous alternating map is linear in each slot. -/
theorem Lin.slot {n : ℕ} (f : V [⋀^Fin n]→L[ℝ] ℝ) (m : Fin n → V) (s : Fin n) :
    Lin (fun x => f (Function.update m s x)) :=
  ⟨fun x y => f.map_update_add m s x y, fun c x => f.map_update_smul m s c x⟩

theorem Lin.slot3_0 (f : V [⋀^Fin 3]→L[ℝ] ℝ) (y z : V) : Lin (fun x => f ![x, y, z]) := by
  have h := Lin.slot f ![0, y, z] 0
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

theorem Lin.slot3_1 (f : V [⋀^Fin 3]→L[ℝ] ℝ) (y z : V) : Lin (fun x => f ![y, x, z]) := by
  have h := Lin.slot f ![y, 0, z] 1
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

theorem Lin.slot3_2 (f : V [⋀^Fin 3]→L[ℝ] ℝ) (y z : V) : Lin (fun x => f ![y, z, x]) := by
  have h := Lin.slot f ![y, z, 0] 2
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

theorem Lin.slot4_0 (f : V [⋀^Fin 4]→L[ℝ] ℝ) (y z w : V) : Lin (fun x => f ![x, y, z, w]) := by
  have h := Lin.slot f ![0, y, z, w] 0
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

theorem Lin.slot4_1 (f : V [⋀^Fin 4]→L[ℝ] ℝ) (y z w : V) : Lin (fun x => f ![y, x, z, w]) := by
  have h := Lin.slot f ![y, 0, z, w] 1
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

theorem Lin.slot4_2 (f : V [⋀^Fin 4]→L[ℝ] ℝ) (y z w : V) : Lin (fun x => f ![y, z, x, w]) := by
  have h := Lin.slot f ![y, z, 0, w] 2
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

theorem Lin.slot4_3 (f : V [⋀^Fin 4]→L[ℝ] ℝ) (y z w : V) : Lin (fun x => f ![y, z, w, x]) := by
  have h := Lin.slot f ![y, z, w, 0] 3
  convert h using 3 with x
  ext i; fin_cases i <;> simp [Function.update]

end


section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Two functions linear in each of 2 vector variables that agree on all 2-tuples of
basis vectors agree everywhere. -/
theorem Lin.ext_basis2 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {F G : V → V → ℝ}
    (hF1 : ∀ x2, Lin (fun y => F y x2))
    (hG1 : ∀ x2, Lin (fun y => G y x2))
    (hF2 : ∀ x1, Lin (fun y => F x1 y))
    (hG2 : ∀ x1, Lin (fun y => G x1 y))
    (h : ∀ i1 i2, F (b i1) (b i2) = G (b i1) (b i2)) :
    ∀ x1 x2, F x1 x2 = G x1 x2 := by
  intro x1 x2
  refine Lin.ext_basis b (hF1 x2) (hG1 x2) (fun i1 => ?_) x1
  refine Lin.ext_basis b (hF2 (b i1)) (hG2 (b i1)) (fun i2 => ?_) x2
  exact h i1 i2

/-- Two functions linear in each of 4 vector variables that agree on all 4-tuples of
basis vectors agree everywhere. -/
theorem Lin.ext_basis4 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {F G : V → V → V → V → ℝ}
    (hF1 : ∀ x2 x3 x4, Lin (fun y => F y x2 x3 x4))
    (hG1 : ∀ x2 x3 x4, Lin (fun y => G y x2 x3 x4))
    (hF2 : ∀ x1 x3 x4, Lin (fun y => F x1 y x3 x4))
    (hG2 : ∀ x1 x3 x4, Lin (fun y => G x1 y x3 x4))
    (hF3 : ∀ x1 x2 x4, Lin (fun y => F x1 x2 y x4))
    (hG3 : ∀ x1 x2 x4, Lin (fun y => G x1 x2 y x4))
    (hF4 : ∀ x1 x2 x3, Lin (fun y => F x1 x2 x3 y))
    (hG4 : ∀ x1 x2 x3, Lin (fun y => G x1 x2 x3 y))
    (h : ∀ i1 i2 i3 i4, F (b i1) (b i2) (b i3) (b i4) = G (b i1) (b i2) (b i3) (b i4)) :
    ∀ x1 x2 x3 x4, F x1 x2 x3 x4 = G x1 x2 x3 x4 := by
  intro x1 x2 x3 x4
  refine Lin.ext_basis b (hF1 x2 x3 x4) (hG1 x2 x3 x4) (fun i1 => ?_) x1
  refine Lin.ext_basis b (hF2 (b i1) x3 x4) (hG2 (b i1) x3 x4) (fun i2 => ?_) x2
  refine Lin.ext_basis b (hF3 (b i1) (b i2) x4) (hG3 (b i1) (b i2) x4) (fun i3 => ?_) x3
  refine Lin.ext_basis b (hF4 (b i1) (b i2) (b i3)) (hG4 (b i1) (b i2) (b i3)) (fun i4 => ?_) x4
  exact h i1 i2 i3 i4

/-- Two functions linear in each of 5 vector variables that agree on all 5-tuples of
basis vectors agree everywhere. -/
theorem Lin.ext_basis5 {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {F G : V → V → V → V → V → ℝ}
    (hF1 : ∀ x2 x3 x4 x5, Lin (fun y => F y x2 x3 x4 x5))
    (hG1 : ∀ x2 x3 x4 x5, Lin (fun y => G y x2 x3 x4 x5))
    (hF2 : ∀ x1 x3 x4 x5, Lin (fun y => F x1 y x3 x4 x5))
    (hG2 : ∀ x1 x3 x4 x5, Lin (fun y => G x1 y x3 x4 x5))
    (hF3 : ∀ x1 x2 x4 x5, Lin (fun y => F x1 x2 y x4 x5))
    (hG3 : ∀ x1 x2 x4 x5, Lin (fun y => G x1 x2 y x4 x5))
    (hF4 : ∀ x1 x2 x3 x5, Lin (fun y => F x1 x2 x3 y x5))
    (hG4 : ∀ x1 x2 x3 x5, Lin (fun y => G x1 x2 x3 y x5))
    (hF5 : ∀ x1 x2 x3 x4, Lin (fun y => F x1 x2 x3 x4 y))
    (hG5 : ∀ x1 x2 x3 x4, Lin (fun y => G x1 x2 x3 x4 y))
    (h : ∀ i1 i2 i3 i4 i5, F (b i1) (b i2) (b i3) (b i4) (b i5) = G (b i1) (b i2) (b i3) (b i4) (b i5)) :
    ∀ x1 x2 x3 x4 x5, F x1 x2 x3 x4 x5 = G x1 x2 x3 x4 x5 := by
  intro x1 x2 x3 x4 x5
  refine Lin.ext_basis b (hF1 x2 x3 x4 x5) (hG1 x2 x3 x4 x5) (fun i1 => ?_) x1
  refine Lin.ext_basis b (hF2 (b i1) x3 x4 x5) (hG2 (b i1) x3 x4 x5) (fun i2 => ?_) x2
  refine Lin.ext_basis b (hF3 (b i1) (b i2) x4 x5) (hG3 (b i1) (b i2) x4 x5) (fun i3 => ?_) x3
  refine Lin.ext_basis b (hF4 (b i1) (b i2) (b i3) x5) (hG4 (b i1) (b i2) (b i3) x5) (fun i4 => ?_) x4
  refine Lin.ext_basis b (hF5 (b i1) (b i2) (b i3) (b i4)) (hG5 (b i1) (b i2) (b i3) (b i4)) (fun i5 => ?_) x5
  exact h i1 i2 i3 i4 i5

end

/-- Prove `Lin F` for an explicit expression `F` built from slots of alternating maps, inner
products, sums, differences, products with constants. -/
syntax "lin" : tactic
macro_rules
  | `(tactic| lin) => `(tactic| first
      | (with_reducible_and_instances apply Lin.sum; intro _; lin)
      | (with_reducible_and_instances apply Lin.add <;> lin) | (with_reducible_and_instances apply Lin.sub <;> lin)
      | (with_reducible_and_instances apply Lin.neg; lin)
      | (with_reducible_and_instances apply Lin.mul_const; lin) | (with_reducible_and_instances apply Lin.const_mul; lin)
      | with_reducible_and_instances exact Lin.inner_left _ | with_reducible_and_instances exact Lin.inner_right _
      | with_reducible_and_instances exact Lin.slot3_0 _ _ _ | with_reducible_and_instances exact Lin.slot3_1 _ _ _
      | with_reducible_and_instances exact Lin.slot3_2 _ _ _
      | with_reducible_and_instances exact Lin.slot4_0 _ _ _ _ | with_reducible_and_instances exact Lin.slot4_1 _ _ _ _
      | with_reducible_and_instances exact Lin.slot4_2 _ _ _ _ | with_reducible_and_instances exact Lin.slot4_3 _ _ _ _)

end NearlyParallel
end EinsteinSmallDiameter
