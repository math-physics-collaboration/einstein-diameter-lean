import EinsteinSmallDiameter.Existence.SolvInstOpsAux
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bPt
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bInv
import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap

/-!
# Explicit transposed operators with principal symbols (generic layer)

`ExplT n F₁ F₂ Op` packages, for a first order operator `Op` on smooth sections, a test-side operator
`P` (order `1`) with `ofSection (Op w) = T ↦ T ∘ P` applied to `ofSection w` (the hypothesis form of
`RegAux.regularity_transfer`) and the principal symbol identity
`σ(P)(ξ) ψ = -(ψ ∘ σ(Op)(ξ))` (i.e. `σ(P) = -σ(Op)ᵗ`) with `σ(Op) = symb`.
Closure: `pt` (order 0), `add`, `smul`, `congr`, `ptComp` (`A ∘ Op`), `compPt` (`Op ∘ C`).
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

/-- Smooth sections of the test bundle `V →L |Λ|`. -/
abbrev TSec (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] :=
  Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F →L[ℝ] ℝ,
    fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯

/-- `ptDual` as a map linear over the smooth functions. -/
noncomputable def ptDualC {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    TSec n F₂ V₂ →ₗ[C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯] TSec n F₁ V₁ where
  toFun := ptDual hA
  map_add' := (ptDual hA).map_add
  map_smul' a ψ := by ext x : 1; rfl

/-- Values of `ptDualC`. -/
theorem ptDualC_apply {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) (ψ : TSec n F₂ V₂)
    (x : M) : ptDualC hA ψ x = (ψ x).comp (A x) := rfl

/-- the fibre map `ψ ↦ ψ ∘ B` of test fibres. -/
noncomputable def dualFib {x : M} (B : V₁ x →L[ℝ] V₂ x) :
    (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →ₗ[ℝ]
      (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) where
  toFun ψ := ψ.comp B
  map_add' ψ ψ' := ContinuousLinearMap.add_comp _ _ _
  map_smul' c ψ := ContinuousLinearMap.smul_comp _ _ _

/-- The fibre map of `ptDualC hA` at `x` is `ψ ↦ ψ ∘ A x`. -/
theorem fiberMap_ptDualC {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) (x : M) :
    smoothSectionFiberMap x (ptDualC hA) = dualFib (n := n) (A x) := by
  rw [smoothSectionFiberMap_eq_iff]
  intro s
  rfl



section Symb
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, CoordinateSpace n)]

/-- Symbol of `P ∘ (ψ ↦ ψ ∘ A)`. -/
theorem symbol_comp_ptDual {P : TSec n F₂ V₂ →ₗ[ℝ] TSec n F₁ V₁}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ (TSec n F₂ V₂) (TSec n F₁ V₁) 1)
    {A : (x : M) → V₂ x →L[ℝ] V₃ x} (hA : SmoothHom n F₂ F₃ A)
    (hQ : P ∘ₗ ptDual hA ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ (TSec n F₃ V₃) (TSec n F₁ V₁) 1)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint ⟨P ∘ₗ ptDual hA, hQ⟩ ξ =
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ ∘ₗ dualFib (n := n) (A x) := by
  have := sectionPrincipalSymbol_of_eq_comp_comp (I := 𝓘(ℝ, CoordinateSpace n))
    (BoundarylessManifold.isInteriorPoint (x := x)) (P := ⟨P, hP⟩) (Q := ⟨P ∘ₗ ptDual hA, hQ⟩)
    (L := ptDualC hA) (R := LinearMap.id) (fun s => rfl) ξ
  rw [this, fiberMap_ptDualC]
  simp

/-- Symbol of `(ψ ↦ ψ ∘ C) ∘ P`. -/
theorem symbol_ptDual_comp {P : TSec n F₂ V₂ →ₗ[ℝ] TSec n F₃ V₃}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ (TSec n F₂ V₂) (TSec n F₃ V₃) 1)
    {C : (x : M) → V₁ x →L[ℝ] V₃ x} (hC : SmoothHom n F₁ F₃ C)
    (hQ : ptDual hC ∘ₗ P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ (TSec n F₂ V₂) (TSec n F₁ V₁) 1)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint ⟨ptDual hC ∘ₗ P, hQ⟩ ξ =
      dualFib (n := n) (C x) ∘ₗ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ := by
  have := sectionPrincipalSymbol_of_eq_comp_comp (I := 𝓘(ℝ, CoordinateSpace n))
    (BoundarylessManifold.isInteriorPoint (x := x)) (P := ⟨P, hP⟩) (Q := ⟨ptDual hC ∘ₗ P, hQ⟩)
    (L := LinearMap.id) (R := ptDualC hC) (fun s => rfl) ξ
  rw [this, fiberMap_ptDualC]
  simp

end Symb
variable (n) in
/-- Explicit transposed operator of a first order operator `Op` on sections, with symbols. -/
structure ExplT (F₁ F₂ : Type*) [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)]
  (Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)) where
  P : TSec n F₂ V₂ →ₗ[ℝ] TSec n F₁ V₁
  mem : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ (TSec n F₂ V₂) (TSec n F₁ V₁) 1
  rep : ∀ w ∈ SmoothSec n F₁ V₁, Op w ∈ SmoothSec n F₂ V₂ ∧
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₂ (Op w) =
      localOperatorDualCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq mem)
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w)
  symb : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → (V₁ x →ₗ[ℝ] V₂ x)
  symb_eq : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ)
    (ψ : V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (v : V₁ x),
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
      ⟨P, mem⟩ ξ ψ v = -(ψ (symb x ξ v))


namespace ExplT

/-- Order-zero operators: `Op w x = A x (w x)`, `P = ψ ↦ ψ ∘ A`, symbol `0`. -/
noncomputable def pt {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    ExplT n F₁ F₂ (fun (w : (x : M) → V₁ x) x => A x (w x)) where
  P := ptDual hA
  mem := differentialOperators_mono (Nat.zero_le 1) (ptDual_mem hA)
  rep := fun w hw => ⟨hA.apply_mem hw, dist_pt hA (SmoothSec.locallyIntegrable hw)
      (SmoothSec.locallyIntegrable (hA.apply_mem hw))⟩
  symb := fun _ _ => 0
  symb_eq := by
    intro x ξ ψ v
    have := sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators (I := 𝓘(ℝ, CoordinateSpace n))
      (BoundarylessManifold.isInteriorPoint (x := x)) ⟨ptDual hA, differentialOperators_mono (Nat.zero_le 1) (ptDual_mem hA)⟩
      (ptDual_mem hA) ξ
    simp [this]

variable {Op Op' : ((x : M) → V₁ x) → ((x : M) → V₂ x)}

/-- Sum. -/
noncomputable def add (E : ExplT n F₁ F₂ Op) (E' : ExplT n F₁ F₂ Op') :
    ExplT n F₁ F₂ (fun w x => Op w x + Op' w x) where
  P := E.P + E'.P
  mem := Submodule.add_mem _ E.mem E'.mem
  rep := fun w hw => by
    obtain ⟨h1, h2⟩ := E.rep w hw
    obtain ⟨h3, h4⟩ := E'.rep w hw
    refine ⟨ContMDiff.add_section h1 h3, ?_⟩
    rw [BundleDistribution.ofSection_add (SmoothSec.locallyIntegrable h1) (SmoothSec.locallyIntegrable h3),
      h2, h4, localOperatorDualCLM_add]
    rfl
  symb := fun x ξ => E.symb x ξ + E'.symb x ξ
  symb_eq := by
    intro x ξ ψ v
    have := sectionPrincipalSymbol_add (I := 𝓘(ℝ, CoordinateSpace n))
      (BoundarylessManifold.isInteriorPoint (x := x)) ⟨E.P, E.mem⟩ ⟨E'.P, E'.mem⟩ ξ
    have h2 := E.symb_eq x ξ ψ v
    have h3 := E'.symb_eq x ξ ψ v
    refine (congrArg (fun T => T ψ v) this).trans ?_
    simp only [LinearMap.add_apply, ContinuousLinearMap.add_apply, h2, h3, map_add]
    abel

/-- Operators agreeing on smooth sections. -/
noncomputable def congr (E : ExplT n F₁ F₂ Op) (he : ∀ w ∈ SmoothSec n F₁ V₁, Op w = Op' w) :
    ExplT n F₁ F₂ Op' where
  P := E.P
  mem := E.mem
  rep := fun w hw => by rw [← he w hw]; exact E.rep w hw
  symb := E.symb
  symb_eq := E.symb_eq

end ExplT


section Comp
variable {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, CoordinateSpace n)]

namespace ExplT

/-- Post-composition with a bundle map: `A ∘ Op`, test side `P ∘ (ψ ↦ ψ ∘ A)`, symbol `A ∘ σ`. -/
noncomputable def ptComp {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)} (E : ExplT n F₁ F₂ Op)
    {A : (x : M) → V₂ x →L[ℝ] V₃ x} (hA : SmoothHom n F₂ F₃ A) :
    ExplT n F₁ F₃ (fun (w : (x : M) → V₁ x) x => A x (Op w x)) where
  P := E.P ∘ₗ ptDual hA
  mem := comp_mem_differentialOperators E.mem (ptDual_mem hA)
  rep := fun w hw => by
    obtain ⟨h1, h2⟩ := E.rep w hw
    refine ⟨hA.apply_mem h1, ?_⟩
    have h3 := dist_pt hA (SmoothSec.locallyIntegrable h1)
      (SmoothSec.locallyIntegrable (hA.apply_mem h1))
    have h4 := localOperatorDualCLM_comp (G := ℝ) (P := ptDual hA) (Q := E.P)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (comp_mem_differentialOperators E.mem (ptDual_mem hA)))
    rw [h3, h2, h4]
    rfl
  symb := fun x ξ => (A x : V₂ x →ₗ[ℝ] V₃ x) ∘ₗ E.symb x ξ
  symb_eq := by
    intro x ξ ψ v
    have h := symbol_comp_ptDual (n := n) E.mem hA (comp_mem_differentialOperators E.mem (ptDual_mem hA)) x ξ
    refine (congrArg (fun T => T ψ v) h).trans ?_
    simp only [LinearMap.comp_apply]
    exact E.symb_eq x ξ (ψ.comp (A x)) v

/-- Precomposition with a bundle map: `Op ∘ C`, test side `(ψ ↦ ψ ∘ C) ∘ P`, symbol `σ ∘ C`. -/
noncomputable def compPt {Op : ((x : M) → V₃ x) → ((x : M) → V₂ x)} (E : ExplT n F₃ F₂ Op)
    {C : (x : M) → V₁ x →L[ℝ] V₃ x} (hC : SmoothHom n F₁ F₃ C) :
    ExplT n F₁ F₂ (fun (w : (x : M) → V₁ x) x => Op (fun y => C y (w y)) x) where
  P := ptDual hC ∘ₗ E.P
  mem := comp_mem_differentialOperators (ptDual_mem hC) E.mem
  rep := fun w hw => by
    have hCw := hC.apply_mem hw
    obtain ⟨h1, h2⟩ := E.rep _ hCw
    refine ⟨h1, ?_⟩
    have h3 := dist_pt hC (SmoothSec.locallyIntegrable hw)
      (SmoothSec.locallyIntegrable hCw)
    have h4 := localOperatorDualCLM_comp (G := ℝ) (P := E.P) (Q := ptDual hC)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hC))
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (comp_mem_differentialOperators (ptDual_mem hC) E.mem))
    rw [h2, h3, h4]
    rfl
  symb := fun x ξ => E.symb x ξ ∘ₗ (C x : V₁ x →ₗ[ℝ] V₃ x)
  symb_eq := by
    intro x ξ ψ v
    have h := symbol_ptDual_comp (n := n) E.mem hC (comp_mem_differentialOperators (ptDual_mem hC) E.mem) x ξ
    refine (congrArg (fun T => T ψ v) h).trans ?_
    simp only [LinearMap.comp_apply]
    exact E.symb_eq x ξ ψ (C x v)


/-- Constant multiple `c • Op` (as `(c • id) ∘ Op`). -/
noncomputable def smul {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)} (c : ℝ) (E : ExplT n F₁ F₂ Op) :
    ExplT n F₁ F₂ (fun w x => c • Op w x) :=
  (E.ptComp (A := fun x => c • ContinuousLinearMap.id ℝ (V₂ x))
    (smoothHom_smul (smoothHom_of_forall (fun x => ContinuousLinearMap.id ℝ (V₂ x))
      (fun u hu => hu)) c)).congr (fun w _ => rfl)

end ExplT
end Comp
end SolvOpsAux
end Existence
end EinsteinSmallDiameter
