import EinsteinSmallDiameter.Existence.SolvInstBackOpPAbs

/-!
# Backward operators, Dirac pair: pairing on a bundle isomorphic to one with a pairing

`pairPullbackJ`: if `c : V₁ → V₂` is a smooth bundle isomorphism (with smooth inverse `c'`) and `V₂` has a
smooth pairing `J` with smooth right inverse `Ji`, then so has `V₁` (`J₁ v = (J (c v)) ∘ c`).
Used for `TM ≅ Λ¹` through `♭`.
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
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

/-- Pairing and inverse pulled back along a bundle isomorphism. -/
theorem pairPullbackJ
    {c : (x : M) → V₁ x →L[ℝ] V₂ x} {c' : (x : M) → V₂ x →L[ℝ] V₁ x}
    (hc : SmoothHom n F₁ F₂ c) (hc' : SmoothHom n F₂ F₁ c')
    (hcc' : ∀ x v, c x (c' x v) = v) (hc'c : ∀ x v, c' x (c x v) = v)
    {JW : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    {JiW : (x : M) → (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₂ x}
    (hJ : SmoothHom n F₂ (F₂ →L[ℝ] ℝ) JW) (hJi : SmoothHom n (F₂ →L[ℝ] ℝ) F₂ JiW)
    (hJJ : ∀ x χ, JW x (JiW x χ) = χ) :
    ∃ (J : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (Ji : (x : M) → (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₁ x),
      SmoothHom n F₁ (F₁ →L[ℝ] ℝ) J ∧ SmoothHom n (F₁ →L[ℝ] ℝ) F₁ Ji ∧
      ∀ x χ, J x (Ji x χ) = χ := by
  refine ⟨fun x => (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (c x)).comp
      ((JW x).comp (c x)),
    fun x => (c' x).comp ((JiW x).comp
      (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (c' x))), ?_, ?_, ?_⟩
  · refine smoothHom_of_forall _ fun u hu => ?_
    have h1 := hJ.apply_mem (hc.apply_mem hu)
    exact hc.contMDiff_precomp ⟨_, h1⟩
  · refine smoothHom_of_forall _ fun u hu => ?_
    exact hc'.apply_mem (hJi.apply_mem (hc'.contMDiff_precomp ⟨u, hu⟩))
  · intro x χ
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply, hcc', hJJ, hc'c]

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
