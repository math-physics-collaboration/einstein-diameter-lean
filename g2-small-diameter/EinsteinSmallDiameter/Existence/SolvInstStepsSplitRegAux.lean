import EinsteinSmallDiameter.Elliptic.BundleSystems
open Bundle Set
open scoped ContDiff Manifold Distributions CompactConvergenceCLM
namespace EinsteinSmallDiameter
namespace Existence
namespace RegAux

/-!
# Helper: generic regularity transfer (`SolvInstStepsSplitReg` lemmas)

`regularity_transfer`: if `u ∈ Hˢ` and its transpose image `T ∘ P` (explicit differential operator
`P` of order `r` on the test side, bijective principal symbol) lies in `Hᵗ`, then `u ∈ H^{t+r}`.
This is the only generic analytic input of the five hard lemmas; what remains is to exhibit `P`
and its symbol for each concrete operator.
-/
open TauCeti TauCeti.BundleTest

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [LindelofSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯} {r : ℕ}

/-- Regularity transfer: `u ∈ Hˢ`, `T ∘ P ∈ Hᵗ` imply `u ∈ H^{t+r}` as a class. -/
theorem regularity_transfer (hn : 0 < n) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) F' W)
    (A' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) F V)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    (hσ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ))
    {s t : ℝ} (u : A.sobolevSpace s) (y : A'.sobolevSpace t)
    (hy : A'.toDistribution t y = localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
      (A.toDistribution s u)) :
    ∃ u' : A.sobolevSpace (t + r), A.toDistribution (t + r) u' = A.toDistribution s u := by
  have hm : A.MemSobolev (t + r) (A.toDistribution s u) :=
    Elliptic.memSobolev_of_memSobolev_localOperatorDualCLM hn A A' hP hσ
      (by rw [← hy]; exact A'.memSobolev_toDistribution t y)
  exact ⟨A.ofMemSobolev _ hm, A.toDistribution_ofMemSobolev _ hm⟩

/-- The same in the form `RegF`: `u` is the image of an element of `H^{t+r}`. -/
theorem regularity_transfer_incl (hn : 0 < n) {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) F' W)
    (A' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) F V)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    (hσ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ))
    {s t : ℝ} (hst : s ≤ t + r) (u : A.sobolevSpace s) (y : A'.sobolevSpace t)
    (hy : A'.toDistribution t y = localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
      (A.toDistribution s u)) :
    ∃ u' : A.sobolevSpace (t + r), A.inclusion hst u' = u := by
  obtain ⟨u', hu'⟩ := regularity_transfer hn A A' hP hσ u y hy
  exact ⟨u', A.toDistribution_injective s (by rw [A.toDistribution_inclusion, hu'])⟩
end RegAux
end Existence
end EinsteinSmallDiameter
