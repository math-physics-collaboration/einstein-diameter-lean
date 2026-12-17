import TauCeti.Geometry.Manifold.DifferentialOperator.LocalRegularity
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import EinsteinSmallDiameter.Elliptic.BundleSystemsAux

/-!
# G-C: elliptic regularity for systems of differential operators on bundles (generic)

**Vocabulary.** Tau Ceti's distributional sections of
bundles: a distributional section is a real functional `T : BundleTest I F' W →L_c[ℝ] ℝ` on the
tests of a bundle `W` (for sections of a bundle `𝔼`, `W` is its dual density bundle and
`TauCeti.BundleDistribution.ofSection` embeds locally integrable sections); a differential
operator `P : Γ(V) → Γ(W)` (Grothendieck, `TauCeti.differentialOperators`) acts on such
functionals by transposition `T ↦ T ∘ P` (`TauCeti.BundleTest.localOperatorDualCLM`); local Sobolev
regularity is `TauCeti.BundleTest.IsLocallySobolevAt`; the global Sobolev spaces are
`TauCeti.SquareChartPartition.sobolevSpace` (real Hilbert spaces, compact inclusions
`TauCeti.SquareChartPartition.isCompactOperator_inclusion`, independent of the partition).

Tau Ceti proves local regularity only when `W` has rank one
(`TauCeti.BundleTest.IsLocallySobolevAt.of_localOperatorDualCLM`). This file states the
generalisation to **square systems** (principal symbol bijective at every nonzero covector),
which is the one missing generic theorem of the route, and its global consequence.

Proved: G-C2loc `isLocallySobolevAt_of_localOperatorDualCLM_of_bijective` (from the Euclidean
systems theorem; proof in `BundleSystemsAux.lean`), and G-C2 `memSobolev_of_memSobolev_localOperatorDualCLM`
(global, from G-C2loc).
-/

open Bundle Set
open scoped ContDiff Manifold Distributions CompactConvergenceCLM

namespace EinsteinSmallDiameter
namespace Elliptic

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

/-- **G-C2loc. Interior elliptic regularity for square systems on bundles.** Let
`P : Γ(V) → Γ(W)` be a differential operator of order at most `r` whose principal symbol
`σ(P)(ξ) : V_x → W_x` is bijective at every covector `ξ ≠ 0` at `x`. If the transpose `T ∘ P` of
a functional `T` on the bundle tests of `W` is `H^s` near `x`, then `T` is `H^{s+r}` near `x`.
(For `rank W = 1` this is Tau Ceti's `IsLocallySobolevAt.of_localOperatorDualCLM`.)

TRUE: standard local elliptic regularity for a square system; the transposed operator acting on
`T` has principal symbol `±σ(P)(ξ)ᵀ`, invertible.

Proof plan (mirror of the rank-one proof in
`TauCeti/Geometry/Manifold/DifferentialOperator/LocalRegularity.lean`, `IsLocallyAt.of_localOperatorDualCLM`).
1. Chart `c` at `x` over which both bundles are trivial
   (`exists_mem_maximalAtlas_source_subset_baseSet`), cutoff `χ = 1` near `c x`
   (`TestFunction.exists_opens_le_forall_eq_one`).
2. With bases `b` of `F'` and `b'` of `F` (`Module.finBasisOfFinrankEq`; `finrank F = finrank F'`
   by `TauCeti.IsSectionEllipticAt.finrank_eq`-type argument from bijectivity), the `N × N` matrix of
   entries `D i j = c.sectionChartCompressionDifferentialOperators … (b.coord i) (b' j) r ⟨P, hP⟩`
   (one entry per pair, as `D` in the rank-one proof). Its principal symbols at `c x` form the
   matrix of `σ(P)(ξ)` in the frames (`smoothPrincipalSymbol_sectionChartCompressionDifferentialOperators…`,
   used there for one entry), invertible for `ξ ≠ 0`.
3. Over the neighbourhood `U` of `c x`, the components satisfy the transposed system
   `(T ∘ P)_{b' j} = ∑ᵢ (T_{b i}) ∘ D i j` (`restrictCLM_chartComponent_localOperatorDualCLM_apply`,
   summed over a basis expansion of the output).
4. Apply the Euclidean systems theorem `IsLocallySobolevAt.of_matrix_differentialOperators`
   (`Elliptic/LocalSystems.lean`) to the `N` components, and conclude with
   `isLocallyAt_iff` / `chartComponent_of_basis` as in the rank-one proof. -/
theorem isLocallySobolevAt_of_localOperatorDualCLM_of_bijective (hn : 0 < n)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {x : M} {s : ℝ}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ))
    (h : IsLocallySobolevAt s (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T) x) :
    IsLocallySobolevAt (s + r) T x :=
  isLocallySobolevAt_of_localOperatorDualCLM_of_bijective_aux hn hP hσ h

/-- **G-C2 (from G-C2loc). Global elliptic regularity on a compact manifold.** If the
principal symbol of `P` is bijective at every nonzero covector at every point, and `T ∘ P` is
`H^s` with respect to a square chart partition `A'` of `V`, then `T` is `H^{s+r}` with respect to
any square chart partition `A` of `W`. -/
theorem memSobolev_of_memSobolev_localOperatorDualCLM (hn : 0 < n) {ι κ : Type*} [Fintype ι]
    [Fintype κ]
    (A : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) F' W)
    (A' : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) F V)
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', W⟯ r)
    (hσ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ))
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) F' W →L_c[ℝ] ℝ} {s : ℝ}
    (h : A'.MemSobolev s (localOperatorDualCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) T)) :
    A.MemSobolev (s + r) T := by
  rw [SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt] at h ⊢
  exact fun x ↦ isLocallySobolevAt_of_localOperatorDualCLM_of_bijective hn hP (hσ x) (h x)

end Elliptic
end EinsteinSmallDiameter
