import EinsteinSmallDiameter.Existence.SolvInstBackOpAlg

/-!
# Backward operators: the squaring step for systems of explicit transposes on `Λ³`

Statement (`backSq3`): let `Eᵢ : ExplT 7 (FormFibre 3) (FormFibre aᵢ) Opᵢ` (`i = 1,2,3`) be explicit
transposes (test-side operators `Eᵢ.P`, symbols `Eᵢ.symb`) of first order operators on `Γ(Λ³)`,
`Qᵢ` first order differential operators on sections with `σ(Qᵢ)(ξ) = Eᵢ.symb x ξ` (the primal
operator, which is `A ∘ d ∘ C` for the concrete operators), and suppose the stacked symbol
`u ↦ (E₁.symb u, E₂.symb u, E₃.symb u)` is injective at every `x` and `ξ ≠ 0`.  If `T ∘ Eᵢ.P` is
`Hᵗ` near `x` for each `i`, then `T` is `H^{t+1}` near `x`.

Route (replaces the factor `K` of `ChartSystemFactor`): the backward operator is
`Bᵢ = J_{aᵢ} ∘ Qᵢ ∘ J₃⁻¹` with `J_a u (v) = ν(v ∧ ⋆_φ u)` (`SolvInstBackOpJ`); its symbol is
`J σ(Qᵢ) J⁻¹`, and `∑ σ(Eᵢ.P) σ(Bᵢ) = -(χ ↦ ∑ J (Aᵢ J⁻¹χ) ∘ Aᵢ)` is bijective when the stacked symbol
is injective (`back_alg`).  Only injectivity of the symbol is needed: no left inverse table.
-/

open scoped Manifold ContDiff
open Bundle TauCeti TauCeti.BundleTest

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- The backward operator `J_a ∘ Q ∘ J₃⁻¹`. -/
noncomputable def backOp {a b : ℕ} (h : a + b = 7)
    {Ji : (x : D.M) → TestBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x}
    (hJi : SmoothHom (V₁ := TestBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3 →L[ℝ] ℝ) (FormFibre 3) Ji)
    (Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a, FormBundle D.toSevenManifold a⟯) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3 →L[ℝ] ℝ, TestBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a →L[ℝ] ℝ, TestBundle D.toSevenManifold a⟯ :=
  ptSec (jMap_smooth D o h) ∘ₗ Q ∘ₗ ptSec hJi

theorem backOp_mem {a b : ℕ} (h : a + b = 7)
    {Ji : (x : D.M) → TestBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x}
    (hJi : SmoothHom (V₁ := TestBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3 →L[ℝ] ℝ) (FormFibre 3) Ji)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a, FormBundle D.toSevenManifold a⟯}
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a, FormBundle D.toSevenManifold a⟯ 1) :
    backOp D o h hJi Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3 →L[ℝ] ℝ, TestBundle D.toSevenManifold 3⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a →L[ℝ] ℝ, TestBundle D.toSevenManifold a⟯ 1 := by
  have := comp_mem_differentialOperators (ptSec_mem (jMap_smooth D o h))
    (comp_mem_differentialOperators hQ (ptSec_mem hJi))
  exact this

theorem backOp_symbol {a b : ℕ} (h : a + b = 7)
    {Ji : (x : D.M) → TestBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x}
    (hJi : SmoothHom (V₁ := TestBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3 →L[ℝ] ℝ) (FormFibre 3) Ji)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a, FormBundle D.toSevenManifold a⟯}
    (hQ : Q ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre a, FormBundle D.toSevenManifold a⟯ 1)
    (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨backOp D o h hJi Q, backOp_mem D o h hJi hQ⟩ ξ =
    (jMap D o h x : FormBundle D.toSevenManifold a x →ₗ[ℝ] TestBundle D.toSevenManifold a x) ∘ₗ
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨Q, hQ⟩ ξ ∘ₗ
      (Ji x : TestBundle D.toSevenManifold 3 x →ₗ[ℝ] FormBundle D.toSevenManifold 3 x) :=
  symbol_ptSec_conj (n := 7) hQ hJi (jMap_smooth D o h) _ x ξ

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
