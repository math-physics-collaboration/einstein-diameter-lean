import EinsteinSmallDiameter.Existence.SolvInstBackOpAlg

/-!
# Backward operators: the squaring step in an abstract bundle context

`backSq3_abs`: three explicit transposes `Eᵢ : ExplT n F₀ Fᵢ Opᵢ` with primal first order operators
`Qᵢ` of the same symbols, smooth positive pairings `Jᵢ` and a smooth pairing `J` with smooth right
inverse on the domain bundle; if the stacked symbol is injective, `T ∘ Eᵢ.P ∈ Hᵗ` near `x` for all `i`
gives `T ∈ H^{t+1}` near `x`.  (Stated for abstract bundles so that elaboration is cheap; the form
concrete instance: `SolvInstBackOpDT.lean`.)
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
/-- **`backSq3_abs`.** -/
theorem backSq3_abs (hn : 0 < n)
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
    {x : M} {t : ℝ}
    (k₁ : IsLocallySobolevAt t (localOperatorDualCLM E₁.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem) T) x)
    (k₂ : IsLocallySobolevAt t (localOperatorDualCLM E₂.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₂.mem) T) x)
    (k₃ : IsLocallySobolevAt t (localOperatorDualCLM E₃.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₃.mem) T) x) :
    IsLocallySobolevAt (t + 1) T x := by
  have hB₁ := comp_mem_differentialOperators (ptSec_mem hJ₁)
    (comp_mem_differentialOperators hQ₁ (ptSec_mem hJis))
  have hB₂ := comp_mem_differentialOperators (ptSec_mem hJ₂)
    (comp_mem_differentialOperators hQ₂ (ptSec_mem hJis))
  have hB₃ := comp_mem_differentialOperators (ptSec_mem hJ₃)
    (comp_mem_differentialOperators hQ₃ (ptSec_mem hJis))
  have key := SolvSymbSqReg.isLocallySobolevAt_of_sq3 (p := 1) (b := 1) hn
    E₁.mem hB₁ E₂.mem hB₂ E₃.mem hB₃ ?_ k₁ k₂ k₃
  · simpa using key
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

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
