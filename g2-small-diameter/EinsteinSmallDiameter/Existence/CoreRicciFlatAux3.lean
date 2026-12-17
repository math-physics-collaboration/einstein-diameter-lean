import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2

/-!
# Product-rule helpers for fields parallel at a point, dimension 4
(Copy of the helper block of `NearlyParallel/Derivative.lean` with `E7 -> E4`.)
-/

open scoped ContDiff Manifold RealInnerProductSpace
open Bundle CovariantDerivative

set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace Form4
open EinsteinSmallDiameter.Construction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold 𝓘(ℝ, E4) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun x : M ↦ TangentSpace 𝓘(ℝ, E4) x)]

/-- **D8.** For smooth fields `A, C` parallel at `x`, the function `⟨A, C⟩` has zero
differential at `x` (metric compatibility, `CovariantDerivative.isMetricCompatible_iff` for
`leviCivitaConnection`, `CovariantDerivative.isMetricCompatible_leviCivitaConnection`). -/
theorem mvfderiv_inner_eq_zero_of_parallelAt {x : M} {A C : Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hA : MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (A y)) x)
    (hC : MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (C y)) x)
    (hA0 : leviCivitaConnection 𝓘(ℝ, E4) M A x = 0)
    (hC0 : leviCivitaConnection 𝓘(ℝ, E4) M C x = 0) :
    mvfderiv 𝓘(ℝ, E4) (fun y ↦ ⟪A y, C y⟫) x = 0 :=
  (isMetricCompatible_leviCivitaConnection (I := 𝓘(ℝ, E4)) (M := M)).mvfderiv_inner_eq_zero_of_cov_eq_zero
    hA hC hA0 hC0

/-- `∇` is linear in the form: `∇(c α) = c ∇α` for a smooth form `α` (both sections are
differentiable; `isCovariantDerivativeOnUniv` with a constant function, or
`continuousMultilinearMap_apply` on both sides). -/
theorem covForm_smul {k : ℕ} (c : ℝ) (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) (x : M)
    (v : TangentSpace 𝓘(ℝ, E4) x) :
    covForm (c • α).val x v = c • covForm α.val x v := by
  have h := (formCov M k).isCovariantDerivativeOnUniv.smul_const c
    ((contMDiff_toMult α).mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x) (x := x)
  unfold covForm
  have e : toMult (c • α).val = c • toMult α.val := rfl
  rw [e, h]
  rfl

/-- `Y` is differentiable at `x` and parallel at `x`. -/
def IsParAt (x : M) (Y : Π y : M, TangentSpace 𝓘(ℝ, E4) y) : Prop :=
  MDifferentiableAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4))
      (fun y ↦ TotalSpace.mk' E4 (E := TangentSpace 𝓘(ℝ, E4)) y (Y y)) x ∧
    leviCivitaConnection 𝓘(ℝ, E4) M Y x = 0

theorem mdiff_apply_parAt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) {x : M}
    {Y : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y} (hY : ∀ i, IsParAt x (Y i)) :
    MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y ↦ α.val y (fun i ↦ Y i y)) x :=
  α.mdifferentiableAt_apply_vectorField (fun i ↦ (hY i).1)

theorem mvfderiv_apply_parAt {k : ℕ} (α : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) {x : M}
    {Y : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y} (hY : ∀ i, IsParAt x (Y i))
    (v : TangentSpace 𝓘(ℝ, E4) x) :
    mvfderiv 𝓘(ℝ, E4) (fun y ↦ α.val y (fun i ↦ Y i y)) x v =
      covForm α.val x v (fun i ↦ Y i x) :=
  (covForm_apply_of_parallelAt α (fun i ↦ (hY i).1) (fun i ↦ (hY i).2) v).symm

theorem mvfderiv_mul_apply_parAt {k : ℕ} (α β : TauCeti.SmoothForm 𝓘(ℝ, E4) M ℝ k) {x : M}
    {Y Z : Fin k → Π y : M, TangentSpace 𝓘(ℝ, E4) y} (hY : ∀ i, IsParAt x (Y i))
    (hZ : ∀ i, IsParAt x (Z i)) (v : TangentSpace 𝓘(ℝ, E4) x) :
    mvfderiv 𝓘(ℝ, E4) (fun y ↦ α.val y (fun i ↦ Y i y) * β.val y (fun i ↦ Z i y)) x v =
      α.val x (fun i ↦ Y i x) * covForm β.val x v (fun i ↦ Z i x) +
        β.val x (fun i ↦ Z i x) * covForm α.val x v (fun i ↦ Y i x) := by
  have h := mvfderiv_fun_mul (mdiff_apply_parAt α hY) (mdiff_apply_parAt β hZ)
  rw [h]
  simp [mvfderiv_apply_parAt α hY, mvfderiv_apply_parAt β hZ]

theorem mvfderiv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → M → ℝ) {x : M}
    (hf : ∀ i ∈ s, MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (f i) x) :
    mvfderiv 𝓘(ℝ, E4) (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, mvfderiv 𝓘(ℝ, E4) (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvfderiv_const (I := 𝓘(ℝ, E4)) (0 : ℝ) (x := x)
  | insert i s hi ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    have hs : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y ↦ ∑ j ∈ s, f j y) x := by
      have := MDifferentiableAt.sum (I := 𝓘(ℝ, E4)) (t := s) (f := f) (z := x) hf.2
      rwa [Finset.sum_fn] at this
    simp only [Finset.sum_insert hi]
    rw [mvfderiv_fun_add hf.1 hs, ih hf.2]


/-- Three vector fields as a family indexed by `Fin 3`. -/
abbrev vec3 (A B C : Π y : M, TangentSpace 𝓘(ℝ, E4) y) : Fin 3 → Π y : M, TangentSpace 𝓘(ℝ, E4) y :=
  ![A, B, C]

theorem vec3_apply (A B C : Π y : M, TangentSpace 𝓘(ℝ, E4) y) (y : M) :
    (fun i ↦ vec3 A B C i y) = ![A y, B y, C y] := by
  funext i; fin_cases i <;> rfl

/-- Four vector fields as a family indexed by `Fin 4`. -/
abbrev vec4 (A B C D : Π y : M, TangentSpace 𝓘(ℝ, E4) y) : Fin 4 → Π y : M, TangentSpace 𝓘(ℝ, E4) y :=
  ![A, B, C, D]

theorem vec4_apply (A B C D : Π y : M, TangentSpace 𝓘(ℝ, E4) y) (y : M) :
    (fun i ↦ vec4 A B C D i y) = ![A y, B y, C y, D y] := by
  funext i; fin_cases i <;> rfl

theorem mvfderiv_inner_mul_eq_zero {x : M} {X Y Z W : Π y : M, TangentSpace 𝓘(ℝ, E4) y}
    (hX : IsParAt x X) (hY : IsParAt x Y) (hZ : IsParAt x Z) (hW : IsParAt x W) :
    mvfderiv 𝓘(ℝ, E4) (fun y ↦ ⟪X y, Y y⟫ * ⟪Z y, W y⟫) x = 0 := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y ↦ ⟪X y, Y y⟫) x :=
    MDifferentiableAt.inner_bundle hX.1 hY.1
  have h2 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ) (fun y ↦ ⟪Z y, W y⟫) x :=
    MDifferentiableAt.inner_bundle hZ.1 hW.1
  rw [mvfderiv_fun_mul h1 h2, mvfderiv_inner_eq_zero_of_parallelAt hX.1 hY.1 hX.2 hY.2,
    mvfderiv_inner_eq_zero_of_parallelAt hZ.1 hW.1 hZ.2 hW.2]
  simp

end Form4
end Existence
end EinsteinSmallDiameter
