import EinsteinSmallDiameter.Existence.SolvInstGGRegAux2

/-!
# `gg_reg`, auxiliary file 3: one-operator order-2 regularity in an abstract bundle context

`ggr_sq_abs`: `E : ExplT` (test-side transpose of a first order operator `Op`), `Q` a primal first order
operator with `σ(Q) = σ(Op)` and a smooth positive pairing `J₁` on the target.  If the symbol of `Op` is
injective, and `(T ∘ Eᵖ) ∘ B ∈ Hˢ` near `x` with `B = J₁ ∘ Q ∘ J⁻¹`, then `T ∈ H^{s+2}` near `x`.
(The composite `Eᵖ ∘ B` is a square operator of order 2 with symbol `-σᵗ J₁ σ J⁻¹`, bijective.)
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
namespace EinsteinSmallDiameter
namespace Existence
namespace GGR
open TauCeti TauCeti.BundleTest SolvOpsAux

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

set_option maxHeartbeats 800000 in
/-- **`ggr_sq_abs`.** -/
theorem ggr_sq_abs (hn : 0 < n)
    {Op₁ : ((x : M) → V₀ x) → ((x : M) → V₁ x)}
    (E₁ : ExplT n F₀ F₁ Op₁)
    (Q₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯)
    (hQ₁ : Q₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ 1)
    (hs₁ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨Q₁, hQ₁⟩ ξ = E₁.symb x ξ)
    (J₁ : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hJ₁ : SmoothHom n F₁ (F₁ →L[ℝ] ℝ) J₁)
    (J : (x : M) → V₀ x →L[ℝ] (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (Ji : (x : M) → (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₀ x)
    (hJis : SmoothHom n (F₀ →L[ℝ] ℝ) F₀ Ji)
    (hJi : ∀ x χ, J x (Ji x χ) = χ)
    (ρ : (x : M) → DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (hρ : ∀ x, ρ x ≠ 0)
    (hp₁ : ∀ x a, ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → a = 0) ∧ J₁ x a a = m • ρ x)
    (hfd : ∀ x, FiniteDimensional ℝ (V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hinj : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ u : V₀ x, E₁.symb x ξ u = 0 → u = 0)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₀ →L[ℝ] ℝ)
      (fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ}
    {x : M} {s : ℝ}
    (k₁ : IsLocallySobolevAt s (localOperatorDualCLM
      (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (comp_mem_differentialOperators (ptSec_mem hJ₁)
          (comp_mem_differentialOperators hQ₁ (ptSec_mem hJis))))
      (localOperatorDualCLM E₁.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem) T)) x) :
    IsLocallySobolevAt (s + 2) T x := by
  have hB₁ := comp_mem_differentialOperators (ptSec_mem hJ₁)
    (comp_mem_differentialOperators hQ₁ (ptSec_mem hJis))
  have hR := comp_mem_differentialOperators E₁.mem hB₁
  have hσ : ∀ ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ, ξ ≠ 0 →
      Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint
        (⟨E₁.P ∘ₗ (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis), hR⟩ :
          differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ _) ξ) := by
    intro ξ hξ
    haveI := hfd x
    have hc := sectionPrincipalSymbol_comp (I := 𝓘(ℝ, CoordinateSpace n))
      (BoundarylessManifold.isInteriorPoint (x := x))
      (⟨E₁.P, E₁.mem⟩ : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ, fun x : M => V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ 1)
      (⟨ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis, hB₁⟩ :
        differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ, fun x : M => V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ _) ξ
    have t₁ : ∀ (χ : V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (v : V₀ x),
        sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₁.P, E₁.mem⟩ ξ (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₁⟩ ξ χ) v =
        -(J₁ x (E₁.symb x ξ (Ji x χ)) (E₁.symb x ξ v)) := by
      intro χ v
      rw [E₁.symb_eq, symbol_ptSec_conj (n := n) hQ₁ hJis hJ₁ hB₁ x ξ]
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hs₁ x ξ]
    set S := sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
          ⟨E₁.P, E₁.mem⟩ ξ ∘ₗ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
            BoundarylessManifold.isInteriorPoint ⟨_, hB₁⟩ ξ with hS
    have hbij := ggr_back_alg1 (LinearMap.toContinuousLinearMap (E₁.symb x ξ))
      (J₁ x) (J x) (Ji x) (hJi x) (ρ x) (hρ x) (hp₁ x)
      (fun u h1 => hinj x ξ hξ u h1) (-S) (fun χ => by
        refine ContinuousLinearMap.ext fun v => ?_
        simp only [hS, LinearMap.neg_apply, LinearMap.comp_apply,
          ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
          t₁, LinearMap.coe_toContinuousLinearMap', neg_neg])
    have : S = -(-S) := (neg_neg S).symm
    have hc2 : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        (⟨E₁.P ∘ₗ (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis), hR⟩ :
          differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
            Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ _) ξ = S := hc
    rw [hc2, this]
    exact (neg_involutive.bijective).comp hbij
  have hd : localOperatorDualCLM (E₁.P ∘ₗ (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis))
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hR) T =
      localOperatorDualCLM (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₁)
        (localOperatorDualCLM E₁.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem) T) := by
    have lP : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ, fun x : M => V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯) (x : M),
        (∀ᶠ y in nhds x, s y = 0) → E₁.P s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem
    have lB : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀ →L[ℝ] ℝ, fun x : M => V₀ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯) (x : M),
        (∀ᶠ y in nhds x, s y = 0) → (ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis) s x = 0 :=
      fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hB₁
    have d1 := localOperatorDualCLM_comp (G := ℝ) (P := ptSec (n := n) hJ₁ ∘ₗ Q₁ ∘ₗ ptSec (n := n) hJis)
      (Q := E₁.P) lP lB
    exact congrArg (fun L => L T) d1
  have key := Elliptic.isLocallySobolevAt_of_localOperatorDualCLM_of_bijective hn hR hσ
    (by rw [hd]; exact k₁)
  have e2 : s + (((1 + (0 + (1 + 0)) : ℕ)) : ℝ) = s + 2 := by norm_num
  rwa [e2] at key

end GGR
end Existence
end EinsteinSmallDiameter
