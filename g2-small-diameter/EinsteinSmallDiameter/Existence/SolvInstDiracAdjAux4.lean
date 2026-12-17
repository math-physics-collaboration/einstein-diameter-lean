import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux1
import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux2

/-!
# `exists_c_diracAdjReg`, auxiliary file 4: the test-side operator `PP = J ∘ Q ∘ Ji` and its values

`PP t = ptSec (jWu) ∘ qDom t ∘ ptSec (jiDom)` maps test sections of `TM ×ᵇ Λ⁰` to test sections of
`Λ¹ ×ᵇ Λ⁰`.  For a test section `σ`, with `V = Ji_V (σ ∘ inl)`, `u = Ji₀ (σ ∘ inr)`:
`(PP σ)(x) ∘ inl = ψ_{𝔻⁽ᵗ⁾(V,u)}` and `(PP σ)(x) ∘ inr = ψ_{d*V♭}` (`psiSec`).
`adj_pair_localReg`: local regularity (`T ∘ PP ∈ H⁰ ⇒ T ∈ H¹`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracAdj

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux GGR

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (c : ℝ) (t : ℝ)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- The test-side operator `J ∘ Q ∘ Ji`. -/
noncomputable def PP :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (FormFibre 1 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (WuB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯ :=
  ptSec (jWu_smooth D o c) ∘ₗ qDom D t ∘ₗ ptSec (jiDom_smooth D o)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem PP_mem : PP D o c t ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (FormFibre 1 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (WuB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem _)
    (comp_mem_differentialOperators (qDom_mem D t) (ptSec_mem _))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- **Local regularity for the test-side Dirac pair operator.** -/
theorem adj_pair_localReg (hc0 : c ≠ 0)
    (hI : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D t x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D t x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0)
    {TW : BundleTest 𝓘(ℝ, CoordinateSpace 7) ((FormFibre 1 × FormFibre 0) →L[ℝ] ℝ)
      (fun x : D.M => (WuB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ}
    {x : D.M}
    (k : IsLocallySobolevAt 0 (localOperatorDualCLM (PP D o c t)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (PP_mem D o c t)) TW) x) :
    IsLocallySobolevAt 1 TW x := by
  have := adj_first_order_reg (n := 7) (by norm_num) (qDom D t) (qDom_mem D t) (jWu D o c)
    (jWu_smooth D o c) (jiDom D o) (jiDom_smooth D o) (jWu_bij D o c hc0) (jiDom_bij D o)
    (x := x) (s := 0) (fun ξ hξ => qDom_symb_bij D t hI x ξ hξ) (T := TW) k
  simpa using this

end DiracAdj
end Existence
end EinsteinSmallDiameter
