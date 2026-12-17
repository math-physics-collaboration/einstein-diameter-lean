import EinsteinSmallDiameter.Existence.SolvInstOpsAux

/-!
# Application of a smooth bundle map to smooth sections (helper of `SolvInstOpsAux2.lean`)

`ptSec A` is `u ↦ (x ↦ A x (u x))` as a linear map of the spaces `Cₛ^∞⟮I; F, V⟯`; it is a
differential operator of order `0` (`ptSec_mem`). Used to assemble the transpose of `d`.
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux
open TauCeti TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, CoordinateSpace n)]


/-- Application of a smooth bundle map to smooth sections, as a linear map. -/
noncomputable def ptSec {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ where
  toFun u := ⟨fun x => A x (u x), hA.apply_mem u.contMDiff⟩
  map_add' u u' := by ext x : 1; show A x (u x + u' x) = _; simp; rfl
  map_smul' c u := by ext x : 1; show A x (c • u x) = _; simp; rfl

@[simp] theorem ptSec_apply {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯) (x : M) : ptSec hA u x = A x (u x) := rfl


theorem ptSec_mem {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    ptSec hA ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ 0 := by
  rw [mem_differentialOperators_zero_iff]
  intro a u
  ext x : 1
  show A x (a x • u x) = a x • A x (u x)
  exact map_smul _ _ _

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
