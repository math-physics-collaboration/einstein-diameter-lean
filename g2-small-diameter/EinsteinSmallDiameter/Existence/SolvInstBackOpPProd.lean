import EinsteinSmallDiameter.Existence.SolvInstBackOpPAbs
import TauCeti.Geometry.Manifold.VectorBundle.Prod

/-!
# Backward operators, Dirac pair: smooth projections and inclusions of `Bundle.Prod`

`prodSec_iff`: a section of `V₁ ×ᵇ V₂` is smooth iff both components are; the four `SmoothHom`s
`prodHom_fst/snd/inl/inr`.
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


theorem prodSec_iff (u : (x : M) → (V₁ ×ᵇ V₂) x) :
    u ∈ SmoothSec n (F₁ × F₂) (V₁ ×ᵇ V₂) ↔
      ((fun x => (u x).1) ∈ SmoothSec n F₁ V₁ ∧ (fun x => (u x).2) ∈ SmoothSec n F₂ V₂) := by
  unfold SmoothSec
  simp only [Set.mem_setOf_eq, ContMDiff]
  rw [← forall_and]
  exact forall_congr' fun x => Bundle.contMDiffAt_section_prod_iff

theorem zeroSec_mem : (fun x => (0 : V₁ x)) ∈ SmoothSec n F₁ V₁ := by
  unfold SmoothSec
  exact contMDiff_zeroSection ℝ V₁

theorem prodHom_fst : SmoothHom n (F₁ × F₂) F₁
    (fun x => ContinuousLinearMap.fst ℝ (V₁ x) (V₂ x) : (x : M) → (V₁ ×ᵇ V₂) x →L[ℝ] V₁ x) :=
  smoothHom_of_forall _ fun u hu => ((prodSec_iff u).1 hu).1

theorem prodHom_snd : SmoothHom n (F₁ × F₂) F₂
    (fun x => ContinuousLinearMap.snd ℝ (V₁ x) (V₂ x) : (x : M) → (V₁ ×ᵇ V₂) x →L[ℝ] V₂ x) :=
  smoothHom_of_forall _ fun u hu => ((prodSec_iff u).1 hu).2

theorem prodHom_inl : SmoothHom n F₁ (F₁ × F₂)
    (fun x => ContinuousLinearMap.inl ℝ (V₁ x) (V₂ x) : (x : M) → V₁ x →L[ℝ] (V₁ ×ᵇ V₂) x) :=
  smoothHom_of_forall _ fun u hu => (prodSec_iff (fun x => (u x, (0 : V₂ x)))).2 ⟨hu, zeroSec_mem⟩

theorem prodHom_inr : SmoothHom n F₂ (F₁ × F₂)
    (fun x => ContinuousLinearMap.inr ℝ (V₁ x) (V₂ x) : (x : M) → V₂ x →L[ℝ] (V₁ ×ᵇ V₂) x) :=
  smoothHom_of_forall _ fun u hu => (prodSec_iff (fun x => ((0 : V₁ x), u x))).2 ⟨zeroSec_mem, hu⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
