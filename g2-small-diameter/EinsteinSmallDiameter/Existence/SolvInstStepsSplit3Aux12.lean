import EinsteinSmallDiameter.Existence.SolvInstBackOpAbs
import EinsteinSmallDiameter.Existence.SolvInstSymbSqReg

/-!
# `ddReg`, auxiliary file 1: order-2 regularity for a three-term square system (abstract bundles)

`DDR.isLocallySobolevAt_of_sq3_sum`: variant of `SolvSymbSqReg.isLocallySobolevAt_of_sq3` whose hypothesis is on the
SUM `∑ (T ∘ Pₖ) ∘ Bₖ`; `DDR.ddr_sq3_abs`: variant of `SolvOpsAux.backSq3_abs` (three explicit transposes `Eₖ`,
primal first order `Qₖ` of the same symbols, positive pairings `Jₖ`): `∑ (T ∘ Eₖᵖ) ∘ (Jₖ Qₖ J⁻¹) ∈ Hˢ` near `x`
and stacked symbol injective give `T ∈ H^{s+2}` near `x`.  (Three-term version of `GGR.ggr_sq_abs`.)
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
namespace EinsteinSmallDiameter
namespace Existence
namespace DDR
open TauCeti TauCeti.BundleTest SolvOpsAux

section Sum

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [LindelofSpace M]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {U : M → Type*} [TopologicalSpace (TotalSpace G U)]
  [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
  [FiberBundle G U] [VectorBundle ℝ G U] [ContMDiffVectorBundle ∞ G U 𝓘(ℝ, CoordinateSpace n)]
  {H₁ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] [FiniteDimensional ℝ H₁]
  {X₁ : M → Type*} [TopologicalSpace (TotalSpace H₁ X₁)]
  [∀ x, AddCommGroup (X₁ x)] [∀ x, Module ℝ (X₁ x)] [∀ x, TopologicalSpace (X₁ x)]
  [FiberBundle H₁ X₁] [VectorBundle ℝ H₁ X₁] [ContMDiffVectorBundle ∞ H₁ X₁ 𝓘(ℝ, CoordinateSpace n)]
  {H₂ : Type*} [NormedAddCommGroup H₂] [NormedSpace ℝ H₂] [FiniteDimensional ℝ H₂]
  {X₂ : M → Type*} [TopologicalSpace (TotalSpace H₂ X₂)]
  [∀ x, AddCommGroup (X₂ x)] [∀ x, Module ℝ (X₂ x)] [∀ x, TopologicalSpace (X₂ x)]
  [FiberBundle H₂ X₂] [VectorBundle ℝ H₂ X₂] [ContMDiffVectorBundle ∞ H₂ X₂ 𝓘(ℝ, CoordinateSpace n)]
  {H₃ : Type*} [NormedAddCommGroup H₃] [NormedSpace ℝ H₃] [FiniteDimensional ℝ H₃]
  {X₃ : M → Type*} [TopologicalSpace (TotalSpace H₃ X₃)]
  [∀ x, AddCommGroup (X₃ x)] [∀ x, Module ℝ (X₃ x)] [∀ x, TopologicalSpace (X₃ x)]
  [FiberBundle H₃ X₃] [VectorBundle ℝ H₃ X₃] [ContMDiffVectorBundle ∞ H₃ X₃ 𝓘(ℝ, CoordinateSpace n)]

local notation "𝓘ₙ" => 𝓘(ℝ, CoordinateSpace n)

theorem isLocallySobolevAt_of_sq3_sum (hn : 0 < n)
    {P₁ : Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘ₙ; G, U⟯} {p b : ℕ}
    (hP₁ : P₁ ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ p)
    {B₁ : Cₛ^∞⟮𝓘ₙ; G, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯}
    (hB₁ : B₁ ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯ b)
    {P₂ : Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘ₙ; G, U⟯}
    (hP₂ : P₂ ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ p)
    {B₂ : Cₛ^∞⟮𝓘ₙ; G, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯}
    (hB₂ : B₂ ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯ b)
    {P₃ : Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘ₙ; G, U⟯}
    (hP₃ : P₃ ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ p)
    {B₃ : Cₛ^∞⟮𝓘ₙ; G, U⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯}
    (hB₃ : B₃ ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯ b)
    (hσ : ∀ (x : M) (ξ : TangentSpace 𝓘ₙ x →L[ℝ] ℝ), ξ ≠ 0 → Function.Bijective
      (sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨P₁, hP₁⟩ ξ ∘ₗ
        sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨B₁, hB₁⟩ ξ +
       sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨P₂, hP₂⟩ ξ ∘ₗ
        sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨B₂, hB₂⟩ ξ +
       sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨P₃, hP₃⟩ ξ ∘ₗ
        sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨B₃, hB₃⟩ ξ))
    {T : BundleTest 𝓘ₙ G U →L_c[ℝ] ℝ} {x : M} {t : ℝ}
    (hsum : IsLocallySobolevAt t (
      localOperatorDualCLM B₁
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₁)
        (localOperatorDualCLM P₁
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₁) T) +
      localOperatorDualCLM B₂
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₂)
        (localOperatorDualCLM P₂
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₂) T) +
      localOperatorDualCLM B₃
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₃)
        (localOperatorDualCLM P₃
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₃) T)) x) :
    IsLocallySobolevAt (t + (p + b : ℕ)) T x := by
  have hR : (P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃) ∈ differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯
      Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ (p + b) :=
    add_mem (add_mem (comp_mem_differentialOperators hP₁ hB₁)
      (comp_mem_differentialOperators hP₂ hB₂)) (comp_mem_differentialOperators hP₃ hB₃)
  have hsym : ∀ (x : M) (ξ : TangentSpace 𝓘ₙ x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint
        (⟨P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃, hR⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯
          Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ (p + b)) ξ =
      sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨P₁, hP₁⟩ ξ ∘ₗ
        sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨B₁, hB₁⟩ ξ +
       sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨P₂, hP₂⟩ ξ ∘ₗ
        sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨B₂, hB₂⟩ ξ +
       sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨P₃, hP₃⟩ ξ ∘ₗ
        sectionPrincipalSymbol 𝓘ₙ BoundarylessManifold.isInteriorPoint ⟨B₃, hB₃⟩ ξ := by
    intro x ξ
    have e : (⟨P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃, hR⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯
          Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ (p + b)) =
        ⟨P₁ ∘ₗ B₁, comp_mem_differentialOperators hP₁ hB₁⟩ +
        ⟨P₂ ∘ₗ B₂, comp_mem_differentialOperators hP₂ hB₂⟩ +
        ⟨P₃ ∘ₗ B₃, comp_mem_differentialOperators hP₃ hB₃⟩ := rfl
    have c1 := sectionPrincipalSymbol_comp (I := 𝓘ₙ) (BoundarylessManifold.isInteriorPoint (x := x))
      (⟨P₁, hP₁⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ p)
      (⟨B₁, hB₁⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯ b) ξ
    have c2 := sectionPrincipalSymbol_comp (I := 𝓘ₙ) (BoundarylessManifold.isInteriorPoint (x := x))
      (⟨P₂, hP₂⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ p)
      (⟨B₂, hB₂⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯ b) ξ
    have c3 := sectionPrincipalSymbol_comp (I := 𝓘ₙ) (BoundarylessManifold.isInteriorPoint (x := x))
      (⟨P₃, hP₃⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ p)
      (⟨B₃, hB₃⟩ : differentialOperators ℝ C^∞⟮𝓘ₙ, M; ℝ⟯ Cₛ^∞⟮𝓘ₙ; G, U⟯ Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯ b) ξ
    rw [e, sectionPrincipalSymbol_add, sectionPrincipalSymbol_add]
    exact congrArg₂ _ (congrArg₂ _ c1 c2) c3
  have hd : localOperatorDualCLM (P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hR) T =
      localOperatorDualCLM B₁
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₁)
        (localOperatorDualCLM P₁
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₁) T) +
      localOperatorDualCLM B₂
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₂)
        (localOperatorDualCLM P₂
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₂) T) +
      localOperatorDualCLM B₃
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₃)
        (localOperatorDualCLM P₃
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₃) T) := by
    have lP₁ : ∀ (s : Cₛ^∞⟮𝓘ₙ; H₁, X₁⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) → P₁ s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₁
    have lP₂ : ∀ (s : Cₛ^∞⟮𝓘ₙ; H₂, X₂⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) → P₂ s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₂
    have lP₃ : ∀ (s : Cₛ^∞⟮𝓘ₙ; H₃, X₃⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) → P₃ s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₃
    have lB₁ : ∀ (s : Cₛ^∞⟮𝓘ₙ; G, U⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) → B₁ s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₁
    have lB₂ : ∀ (s : Cₛ^∞⟮𝓘ₙ; G, U⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) → B₂ s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₂
    have lB₃ : ∀ (s : Cₛ^∞⟮𝓘ₙ; G, U⟯) (x : M), (∀ᶠ y in nhds x, s y = 0) → B₃ s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₃
    have d1 := localOperatorDualCLM_comp (G := ℝ) (P := B₁) (Q := P₁) lP₁ lB₁
    have d2 := localOperatorDualCLM_comp (G := ℝ) (P := B₂) (Q := P₂) lP₂ lB₂
    have d3 := localOperatorDualCLM_comp (G := ℝ) (P := B₃) (Q := P₃) lP₃ lB₃
    have d12 := localOperatorDualCLM_add (G := ℝ) (P := P₁ ∘ₗ B₁) (P' := P₂ ∘ₗ B₂)
      (apply_eq_zero_of_local_comp lP₁ lB₁) (apply_eq_zero_of_local_comp lP₂ lB₂)
    have d123 := localOperatorDualCLM_add (G := ℝ) (P := P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂) (P' := P₃ ∘ₗ B₃)
      (apply_eq_zero_of_local_add (apply_eq_zero_of_local_comp lP₁ lB₁)
        (apply_eq_zero_of_local_comp lP₂ lB₂)) (apply_eq_zero_of_local_comp lP₃ lB₃)
    rw [show localOperatorDualCLM (P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hR) =
      localOperatorDualCLM (G := ℝ) (P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃) _ from rfl, d123, d12, d1, d2, d3]
    rfl
  have hreg : IsLocallySobolevAt t (localOperatorDualCLM (P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hR) T) x := by
    rw [hd]
    exact hsum
  have key := Elliptic.isLocallySobolevAt_of_localOperatorDualCLM_of_bijective hn hR
    (fun ξ hξ => by rw [hsym x ξ]; exact hσ x ξ hξ) hreg
  exact key

end Sum

section Abs

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)]
  [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, IsTopologicalAddGroup (V₀ x)] [∀ x, ContinuousSMul ℝ (V₀ x)]
  [FiberBundle F₀ V₀] [VectorBundle ℝ F₀ V₀] [ContMDiffVectorBundle ∞ F₀ V₀ 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, FiniteDimensional ℝ (V₀ x)] [∀ x, T2Space (V₀ x)]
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

set_option maxHeartbeats 800000 in
/-- **`ddr_sq3_abs`.** Order-2 version of `backSq3_abs`: `(T ∘ E₁ᵖ) ∘ B₁ + (T ∘ E₂ᵖ) ∘ B₂ + (T ∘ E₃ᵖ) ∘ B₃ ∈ Hˢ`
near `x` gives `T ∈ H^{s+2}` near `x`, with `Bᵢ = Jᵢ ∘ Qᵢ ∘ J⁻¹`. -/
theorem ddr_sq3_abs (hn : 0 < n)
    {Op₁ : ((x : M) → V₀ x) → ((x : M) → V₁ x)} {Op₂ : ((x : M) → V₀ x) → ((x : M) → V₂ x)}
    {Op₃ : ((x : M) → V₀ x) → ((x : M) → V₃ x)}
    (E₁ : ExplT n F₀ F₁ Op₁) (E₂ : ExplT n F₀ F₂ Op₂) (E₃ : ExplT n F₀ F₃ Op₃)
    (Q₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯)
    (Q₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯)
    (Q₃ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃, V₃⟯)
    (hQ₁ : Q₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ 1)
    (hQ₂ : Q₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ 1)
    (hQ₃ : Q₃ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃, V₃⟯ 1)
    (hs₁ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨Q₁, hQ₁⟩ ξ = E₁.symb x ξ)
    (hs₂ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨Q₂, hQ₂⟩ ξ = E₂.symb x ξ)
    (hs₃ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨Q₃, hQ₃⟩ ξ = E₃.symb x ξ)
    (J₁ : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (J₂ : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (J₃ : (x : M) → V₃ x →L[ℝ] (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hJ₁ : SmoothHom n F₁ (F₁ →L[ℝ] ℝ) J₁) (hJ₂ : SmoothHom n F₂ (F₂ →L[ℝ] ℝ) J₂)
    (hJ₃ : SmoothHom n F₃ (F₃ →L[ℝ] ℝ) J₃)
    (J : (x : M) → V₀ x →L[ℝ] (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (Ji : (x : M) → (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₀ x)
    (hJis : SmoothHom n (F₀ →L[ℝ] ℝ) F₀ Ji)
    (hJi : ∀ x χ, J x (Ji x χ) = χ)
    (ρ : (x : M) → DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (hρ : ∀ x, ρ x ≠ 0)
    (hp₁ : ∀ x a, ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → a = 0) ∧ J₁ x a a = m • ρ x)
    (hp₂ : ∀ x a, ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → a = 0) ∧ J₂ x a a = m • ρ x)
    (hp₃ : ∀ x a, ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → a = 0) ∧ J₃ x a a = m • ρ x)
    (hfd : ∀ x, FiniteDimensional ℝ (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hinj : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ u : V₀ x, E₁.symb x ξ u = 0 → E₂.symb x ξ u = 0 → E₃.symb x ξ u = 0 → u = 0)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₀ →L[ℝ] ℝ)
      (fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ}
    {x : M} {s : ℝ}
    (hsum : IsLocallySobolevAt s (
      localOperatorDualCLM (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (comp_mem_differentialOperators (ptSec_mem hJ₁)
            (comp_mem_differentialOperators hQ₁ (ptSec_mem hJis))))
        (localOperatorDualCLM E₁.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem) T) +
      localOperatorDualCLM (ptSec (n := n) hJ₂ ∘ₗ Q₂ ∘ₗ ptSec (n := n) hJis)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (comp_mem_differentialOperators (ptSec_mem hJ₂)
            (comp_mem_differentialOperators hQ₂ (ptSec_mem hJis))))
        (localOperatorDualCLM E₂.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₂.mem) T) +
      localOperatorDualCLM (ptSec (n := n) hJ₃ ∘ₗ Q₃ ∘ₗ ptSec (n := n) hJis)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
          (comp_mem_differentialOperators (ptSec_mem hJ₃)
            (comp_mem_differentialOperators hQ₃ (ptSec_mem hJis))))
        (localOperatorDualCLM E₃.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₃.mem) T)) x) :
    IsLocallySobolevAt (s + 2) T x := by
  have hB₁ := comp_mem_differentialOperators (ptSec_mem hJ₁)
    (comp_mem_differentialOperators hQ₁ (ptSec_mem hJis))
  have hB₂ := comp_mem_differentialOperators (ptSec_mem hJ₂)
    (comp_mem_differentialOperators hQ₂ (ptSec_mem hJis))
  have hB₃ := comp_mem_differentialOperators (ptSec_mem hJ₃)
    (comp_mem_differentialOperators hQ₃ (ptSec_mem hJis))
  have key := DDR.isLocallySobolevAt_of_sq3_sum (p := 1) (b := 1) hn
    E₁.mem hB₁ E₂.mem hB₂ E₃.mem hB₃ ?_ hsum
  · have e2 : s + (((1 + 1 : ℕ)) : ℝ) = s + 2 := by norm_num
    rwa [e2] at key
  · intro x ξ hξ
    haveI := hfd x
    have t₁ : ∀ (χ : V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (v : V₀ x),
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₁.P, E₁.mem⟩ ξ (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₁⟩ ξ χ) v =
        -(J₁ x (E₁.symb x ξ (Ji x χ)) (E₁.symb x ξ v)) := by
      intro χ v
      rw [E₁.symb_eq, symbol_ptSec_conj (n := n) hQ₁ hJis hJ₁ hB₁ x ξ]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hs₁ x ξ]
    have t₂ : ∀ (χ : V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (v : V₀ x),
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₂.P, E₂.mem⟩ ξ (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₂⟩ ξ χ) v =
        -(J₂ x (E₂.symb x ξ (Ji x χ)) (E₂.symb x ξ v)) := by
      intro χ v
      rw [E₂.symb_eq, symbol_ptSec_conj (n := n) hQ₂ hJis hJ₂ hB₂ x ξ]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hs₂ x ξ]
    have t₃ : ∀ (χ : V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (v : V₀ x),
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₃.P, E₃.mem⟩ ξ (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₃⟩ ξ χ) v =
        -(J₃ x (E₃.symb x ξ (Ji x χ)) (E₃.symb x ξ v)) := by
      intro χ v
      rw [E₃.symb_eq, symbol_ptSec_conj (n := n) hQ₃ hJis hJ₃ hB₃ x ξ]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hs₃ x ξ]
    set S := sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₁.P, E₁.mem⟩ ξ ∘ₗ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₁⟩ ξ +
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₂.P, E₂.mem⟩ ξ ∘ₗ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₂⟩ ξ +
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₃.P, E₃.mem⟩ ξ ∘ₗ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₃⟩ ξ with hS
    have hbij := back_alg (LinearMap.toContinuousLinearMap (E₁.symb x ξ))
      (LinearMap.toContinuousLinearMap (E₂.symb x ξ)) (LinearMap.toContinuousLinearMap (E₃.symb x ξ))
      (J₁ x) (J₂ x) (J₃ x) (J x) (Ji x) (hJi x) (ρ x) (hρ x) (hp₁ x) (hp₂ x) (hp₃ x)
      (fun u h1 h2 h3 => hinj x ξ hξ u h1 h2 h3) (-S) (fun χ => by
        ext v
        simp only [hS, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.comp_apply,
          ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
          t₁, t₂, t₃, LinearMap.coe_toContinuousLinearMap']
        abel)
    have : S = -(-S) := (neg_neg S).symm
    rw [this]
    exact (neg_involutive.bijective).comp hbij


end Abs

end DDR
end Existence
end EinsteinSmallDiameter
