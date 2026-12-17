import EinsteinSmallDiameter.Existence.SolvInstSymbD
import EinsteinSmallDiameter.Existence.SolvInstOpsAux7

/-!
# Explicit transposes and symbols of the concrete operators

For each operator of the linear theory written as (bundle map) ∘ d ∘ (bundle map) + (bundle map) in
`SolvInstOpsAux3-7.lean`, an `ExplT` package: the test-side operator `P_T` with the transposition identity
(`rep`), the order, and the principal symbol `σ(P_T)(ξ) = -σ(Op)(ξ)ᵗ` with `σ(Op)(ξ) = A ∘ (ξ∧) ∘ C`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- `σ(d : Ω^k → Ω^(k+1))(ξ)` at `x`: the symbol that all the operators below are built from. -/
noncomputable abbrev dSymb (k : ℕ) (x : D.M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) :
    FormBundle D.toSevenManifold k x →ₗ[ℝ] FormBundle D.toSevenManifold (k + 1) x :=
  sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
    ⟨dSec D.toSevenManifold k, dSec_mem D.toSevenManifold k⟩ ξ

set_option maxHeartbeats 800000 in
/-- `P_φ η = dη - τ₀ Θ'_φ η` (`D.P`): `P_T = dᵗ - τ₀ (Θ')ᵗ`, symbol `σ(d)`. -/
noncomputable def explT_P :
    ExplT 7 (FormFibre 3) (FormFibre 4) (V₁ := FormBundle D.toSevenManifold 3)
      (V₂ := FormBundle D.toSevenManifold 4) (fun w => D.P w) :=
  ((explT_d (D := D.toSevenManifold) o (k := 3) (by norm_num)).add
    ((ExplT.pt (smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D))).smul (-D.τ₀))).congr
    fun w _ => by
      funext x
      simp only [G2Datum.P, atPoint, neg_smul]
      rfl


set_option maxHeartbeats 800000 in
/-- `η ↦ d (P_φ η) = -τ₀ d (Θ'_φ η)`: `P_T = -τ₀ (Θ')ᵗ ∘ d₄ᵗ`, symbol `-τ₀ σ(d₄) ∘ Θ'`. -/
noncomputable def explT_dP :
    ExplT 7 (FormFibre 3) (FormFibre 5) (V₁ := FormBundle D.toSevenManifold 3)
      (V₂ := FormBundle D.toSevenManifold 5) (fun w => TauCeti.mextDeriv (D.P w)) :=
  (((explT_d (D := D.toSevenManifold) o (k := 4) (by norm_num)).compPt
    (smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D))).smul (-D.τ₀)).congr
    fun w hw => by
      have hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from w) := hw
      exact (sdo_dP_eq D w hw').symm

set_option maxHeartbeats 800000 in
/-- `ζ ↦ 𝔤*_φ ζ = G₁ ζ + G₂ (d (⋆ ζ))`. -/
noncomputable def explT_gauge :
    ExplT 7 (FormFibre 3) (FormFibre 1) (V₁ := FormBundle D.toSevenManifold 3)
      (V₂ := FormBundle D.toSevenManifold 1) (fun w => gaugeForm1 D.φ w) :=
  ((((explT_d (D := D.toSevenManifold) o (k := 4) (by norm_num)).compPt
    (smoothHom_form (starL D) (isSmoothForm_starL D))).ptComp
      (smoothHom_form (sdoG2 D) (sdoG2_smooth D))).add
    (ExplT.pt (smoothHom_form (sdoG1 D) (sdoG1_smooth D)))).congr
    fun w _ => by
      funext x
      exact (sdo_gauge_pt (D.φ x) (D.φ x) _ _ _).trans rfl

set_option maxHeartbeats 800000 in
/-- `ζ ↦ 𝔤*_φ (𝖳_φ ζ)`. -/
noncomputable def explT_gaugeT :
    ExplT 7 (FormFibre 3) (FormFibre 1) (V₁ := FormBundle D.toSevenManifold 3)
      (V₂ := FormBundle D.toSevenManifold 1) (fun w => gaugeForm1 D.φ (opTForm D.φ w)) :=
  ((explT_gauge D o).compPt (smoothHom_form (opTL D) (isSmoothForm_opTL D))).congr
    fun w _ => rfl

set_option maxHeartbeats 800000 in
/-- `η ↦ 𝔞(η) = A₁ η + A₂ (dη)` (uses the upstream `sdo_aForm_eq`). -/
noncomputable def explT_a :
    ExplT 7 (FormFibre 3) (FormFibre 1) (V₁ := FormBundle D.toSevenManifold 3)
      (V₂ := FormBundle D.toSevenManifold 1) (fun w => aForm D w) :=
  ((ExplT.pt (smoothHom_form (sdoA1 D) (sdoA1_smooth D))).add
    ((explT_d (D := D.toSevenManifold) o (k := 3) (by norm_num)).ptComp
      (smoothHom_form (sdoA2 D) (sdoA2_smooth D)))).congr
    fun w _ => by
      funext x
      exact (sdo_aForm_eq D w x).symm

set_option maxHeartbeats 800000 in
/-- `Z ↦ 𝔤_φ Z = d(ι_Z φ) + ι_Z dφ` on vector fields. -/
noncomputable def explT_gmap :
    ExplT 7 (CoordinateSpace 7) (FormFibre 3)
      (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (V₂ := FormBundle D.toSevenManifold 3) (fun V => D.gaugeMap V) :=
  (((explT_d (D := D.toSevenManifold) o (k := 2) (by norm_num)).compPt
      (smoothHom_intL D D.φ D.smooth)).add
    (ExplT.pt (smoothHom_intL D (TauCeti.mextDeriv D.φ) (isSmoothForm_mextDeriv' D.smooth)))).congr
    fun V _ => by
      funext x
      exact (congrFun (gaugeMap_eq D (fun y => show TangentSpace 𝓘₇ y from V y)) x).symm

set_option maxHeartbeats 800000 in
/-- `V ↦ d(ι_V ψ)` (vector field part of `μ`). -/
noncomputable def explT_muVec :
    ExplT 7 (CoordinateSpace 7) (FormFibre 4)
      (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (V₂ := FormBundle D.toSevenManifold 4)
      (fun V => TauCeti.mextDeriv (fun x => intL D D.ψ x (V x))) :=
  (explT_d (D := D.toSevenManifold) o (k := 3) (by norm_num)).compPt
    (smoothHom_intL D D.ψ (sdo_ψ_smooth D))

set_option maxHeartbeats 800000 in
/-- `u ↦ d(u φ)` (function part of `μ`). -/
noncomputable def explT_muFun :
    ExplT 7 (FormFibre 0) (FormFibre 4) (V₁ := FormBundle D.toSevenManifold 0)
      (V₂ := FormBundle D.toSevenManifold 4)
      (fun w => TauCeti.mextDeriv (fun x => scalL D x (w x))) :=
  (explT_d (D := D.toSevenManifold) o (k := 3) (by norm_num)).compPt
    (smoothHom_form (scalL D) (isSmoothForm_scalL D))

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
