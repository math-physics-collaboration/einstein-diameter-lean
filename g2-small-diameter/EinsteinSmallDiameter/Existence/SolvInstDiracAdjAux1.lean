import EinsteinSmallDiameter.Existence.SolvInstGGRegAux3

/-!
# `exists_c_diracAdjReg`, auxiliary file 1: first-order regularity for the test-side operator `J ∘ Q ∘ Ji`

`adj_first_order_reg`: let `Q` be a first order operator `V₀ → V₁` with bijective principal symbol at
every nonzero covector at `x`, `J : V₁ → (V₁)* ⊗ |Λ|` and `Ji : (V₀)* ⊗ |Λ| → V₀` smooth fibrewise
bijective bundle maps.  If `T ∘ (J Q Ji)` is `Hˢ` near `x`, then `T` is `H^{s+1}` near `x`.
(No formal adjoint of `Q` is needed: this is the square-system theorem `G-C2loc` applied to the
operator `J Q Ji`, acting between spaces of test sections of different bundles.)
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
namespace EinsteinSmallDiameter
namespace Existence
namespace DiracAdj
open TauCeti TauCeti.BundleTest SolvOpsAux

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)]
  [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, IsTopologicalAddGroup (V₀ x)] [∀ x, ContinuousSMul ℝ (V₀ x)]
  [FiberBundle F₀ V₀] [VectorBundle ℝ F₀ V₀] [ContMDiffVectorBundle ∞ F₀ V₀ 𝓘(ℝ, CoordinateSpace n)]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]

set_option maxHeartbeats 800000 in
/-- **`adj_first_order_reg`.** -/
theorem adj_first_order_reg (hn : 0 < n)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯)
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ 1)
    (J : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hJ : SmoothHom n F₁ (F₁ →L[ℝ] ℝ) J)
    (Ji : (x : M) → (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₀ x)
    (hJi : SmoothHom n (F₀ →L[ℝ] ℝ) F₀ Ji)
    (hJb : ∀ x, Function.Bijective (J x)) (hJib : ∀ x, Function.Bijective (Ji x))
    {x : M} {s : ℝ}
    (hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨Q, hQ⟩ ξ))
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x : M => V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ}
    (k₁ : IsLocallySobolevAt s (localOperatorDualCLM
      (ptSec (n := n) hJ ∘ₗ Q ∘ₗ ptSec (n := n) hJi)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (comp_mem_differentialOperators (ptSec_mem hJ)
          (comp_mem_differentialOperators hQ (ptSec_mem hJi)))) T) x) :
    IsLocallySobolevAt (s + 1) T x := by
  have hB := comp_mem_differentialOperators (ptSec_mem hJ)
    (comp_mem_differentialOperators hQ (ptSec_mem hJi))
  have hσ' : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint
        (⟨ptSec (n := n) hJ ∘ₗ Q ∘ₗ ptSec (n := n) hJi, hB⟩ :
          differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ,
              fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
              fun x : M => V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ 1) ξ) := by
    intro ξ hξ
    have e := symbol_ptSec_conj (n := n) hQ hJi hJ hB x ξ
    rw [e]
    simp only [LinearMap.coe_comp, ContinuousLinearMap.coe_coe]
    exact (hJb x).comp ((hσ ξ hξ).comp (hJib x))
  have key := Elliptic.isLocallySobolevAt_of_localOperatorDualCLM_of_bijective hn hB hσ' k₁
  simpa using key

end DiracAdj
end Existence
end EinsteinSmallDiameter
