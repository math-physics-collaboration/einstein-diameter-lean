import EinsteinSmallDiameter.Existence.SolvInstOpsAux

/-!
# Inverse of a smooth bundle isomorphism is smooth (helper of `SolvInstOpsAux2.lean`)

`smoothHom_inverse`: a smooth bundle map which is bijective on every fibre has a smooth inverse
(generic; Tau Ceti `ContMDiff.clm_bundle_equiv_symm`). Used to invert `θ` in `exists_dTranspose`.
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



/-- **A smooth bundle map that is bijective on each fibre has a smooth inverse.** -/
theorem smoothHom_inverse {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A)
    (hb : ∀ x, Function.Bijective (A x)) [∀ x, T2Space (V₂ x)] [∀ x, FiniteDimensional ℝ (V₁ x)] :
    ∃ B : (x : M) → V₂ x →L[ℝ] V₁ x, SmoothHom n F₂ F₁ B ∧ ∀ x v, A x (B x v) = v := by
  let e₀ : ∀ x, V₁ x ≃ₗ[ℝ] V₂ x := fun x => LinearEquiv.ofBijective (A x : V₁ x →ₗ[ℝ] V₂ x) (hb x)
  have hc₀ : ∀ x, Continuous (e₀ x).symm := fun x =>
    haveI : FiniteDimensional ℝ (V₂ x) := LinearEquiv.finiteDimensional (e₀ x)
    LinearMap.continuous_of_finiteDimensional (E := V₂ x) (F' := V₁ x) (e₀ x).symm.toLinearMap
  let Φ : ∀ x, V₁ x ≃L[ℝ] V₂ x := fun x =>
    { e₀ x with
      continuous_toFun := (A x).continuous
      continuous_invFun := hc₀ x }
  refine ⟨fun x => ((Φ x).symm : V₂ x →L[ℝ] V₁ x), ?_, fun x v => (Φ x).apply_symm_apply v⟩
  exact ContMDiff.clm_bundle_equiv_symm (b := id) (Φ := Φ) hA

/-- A constant multiple of a smooth bundle map is a smooth bundle map. -/
theorem smoothHom_smul {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) (c : ℝ) :
    SmoothHom n F₁ F₂ (fun x => c • A x) :=
  hA.const_smul_section

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
