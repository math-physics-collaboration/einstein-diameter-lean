import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegAux

/-!
# Square-ization on the test side (item 6): the composite `∑ Pₖ Bₖ`

Generic analytic lemma, independent of the concrete operators.  The non-square systems (`dReg`,
`dtReg`, `gmap_garding`, `DiracReg`) all have the form: unknown `u` (a distribution on the tests of
a bundle `U`), several test-side transposes `Pₖ : Γ(Xₖ) → Γ(U)` of order `p` (so `u ∘ Pₖ` is the
distribution of the `k`-th component of the system), whose stacked principal symbol is *onto* `U`.
Choose `Bₖ : Γ(U) → Γ(Xₖ)` of order `b` with `∑ σ(Pₖ)σ(Bₖ)` bijective (for instance `Bₖ` with symbol
the transpose of a left inverse `K` of the primal symbol, `K A = |ξ|²`).  Then `R = ∑ Pₖ Bₖ` is a
square operator of order `p + b` with bijective symbol and
`u ∘ R = ∑ (u ∘ Pₖ) ∘ Bₖ` is `H^{t-b}` when each `u ∘ Pₖ` is `Hᵗ`; `Elliptic` regularity gives
`u ∈ H^{t+p}`.  `isLocallySobolevAt_of_sq3` is the local statement (three terms).
-/
open Bundle Set
open scoped ContDiff Manifold Distributions CompactConvergenceCLM
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvSymbSqReg
open TauCeti TauCeti.BundleTest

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

/-- **Squaring on the test side (three terms).** Let `u` be a distribution on the tests of `U`,
`Pₖ : Γ(Xₖ) → Γ(U)` operators of order `p` (the test-side transposes of the system) and
`Bₖ : Γ(U) → Γ(Xₖ)` operators of order `b` such that `R = ∑ Pₖ Bₖ` has bijective principal symbol
`∑ σ(Pₖ)σ(Bₖ)`. If every `u ∘ Pₖ` is `Hᵗ` near `x`, then `u` is `H^{t+p}` near `x`:
`u ∘ R = ∑ (u ∘ Pₖ) ∘ Bₖ` is `H^{t-b}` and `R` is elliptic of order `p+b`. -/
theorem isLocallySobolevAt_of_sq3 (hn : 0 < n)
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
    (h₁ : IsLocallySobolevAt t (localOperatorDualCLM P₁
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₁) T) x)
    (h₂ : IsLocallySobolevAt t (localOperatorDualCLM P₂
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₂) T) x)
    (h₃ : IsLocallySobolevAt t (localOperatorDualCLM P₃
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP₃) T) x) :
    IsLocallySobolevAt (t + p) T x := by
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
  have hreg : IsLocallySobolevAt (t - b) (localOperatorDualCLM (P₁ ∘ₗ B₁ + P₂ ∘ₗ B₂ + P₃ ∘ₗ B₃)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hR) T) x := by
    rw [hd]
    exact (h₁.localOperatorDualCLM hB₁).add (h₂.localOperatorDualCLM hB₂) |>.add
      (h₃.localOperatorDualCLM hB₃)
  have key := Elliptic.isLocallySobolevAt_of_localOperatorDualCLM_of_bijective hn hR
    (fun ξ hξ => by rw [hsym x ξ]; exact hσ x ξ hξ) hreg
  have : t - b + ((p + b : ℕ) : ℝ) = t + p := by push_cast; ring
  rwa [this] at key

end SolvSymbSqReg
end Existence
end EinsteinSmallDiameter
