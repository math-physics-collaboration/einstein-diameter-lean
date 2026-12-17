import EinsteinSmallDiameter.Existence.SolvInstBackOpD
import EinsteinSmallDiameter.Existence.SolvInstSymbSymb
import EinsteinSmallDiameter.Existence.SolvInstGGRegAux4

/-!
# `ddReg`, auxiliary file 2: the full primal operators of `𝒟 = (P, dP, 𝔤*)`

`ddQ1, ddQ2, ddQ3`: first order operators on sections of `Λ³` with
`ddQk Z x = (k-th component of 𝒟) Z x` pointwise (the FULL operators, so that the test-side composites are
exactly `ψ_{𝒟ₖ Z}`), and `σ(ddQk) = σ(explT_*)`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DDR

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open SolvOpsAux

variable (D : G2Datum)

theorem ddr_hΘ : SmoothHom 7 (FormFibre 3) (FormFibre 4) (dThetaL D) :=
  smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D)

theorem ddr_hΘc : SmoothHom 7 (FormFibre 3) (FormFibre 4) (fun x => (-D.τ₀) • dThetaL D x) :=
  smoothHom_smul (ddr_hΘ D) _

theorem ddr_hc : SmoothHom 7 (FormFibre 5) (FormFibre 5)
    (fun x => (-D.τ₀) • ContinuousLinearMap.id ℝ (FormBundle D.toSevenManifold 5 x)) :=
  smoothHom_smul (smoothHom_of_forall (fun x => ContinuousLinearMap.id ℝ _) (fun u hu => hu)) _

theorem ddr_hST : SmoothHom 7 (FormFibre 3) (FormFibre 4) (fun x => starL D x) :=
  smoothHom_form (starL D) (isSmoothForm_starL D)

theorem ddr_hG1 : SmoothHom 7 (FormFibre 3) (FormFibre 1) (sdoG1 D) :=
  smoothHom_form (sdoG1 D) (sdoG1_smooth D)

theorem ddr_hG2 : SmoothHom 7 (FormFibre 5) (FormFibre 1) (sdoG2 D) :=
  smoothHom_form (sdoG2 D) (sdoG2_smooth D)

/-- Full `P = d - τ₀ Θ'` on sections of `Λ³`. -/
noncomputable def ddQ1 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 4, FormBundle D.toSevenManifold 4⟯ :=
  dSec D.toSevenManifold 3 + ptSec (ddr_hΘc D)

theorem ddQ1_mem : ddQ1 D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 4, FormBundle D.toSevenManifold 4⟯ 1 :=
  Submodule.add_mem _ (dSec_mem D.toSevenManifold 3)
    (differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ddr_hΘc D)))

/-- Full `dP` on sections of `Λ³`: `-τ₀ d(Θ' ·)`. -/
noncomputable def ddQ2 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 5, FormBundle D.toSevenManifold 5⟯ :=
  ptSec (ddr_hc D) ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec (ddr_hΘ D)

theorem ddQ2_mem : ddQ2 D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 5, FormBundle D.toSevenManifold 5⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem (ddr_hc D))
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 4) (ptSec_mem (ddr_hΘ D)))

/-- Full `𝔤* = G₂ d ⋆ + G₁` on sections of `Λ³`. -/
noncomputable def ddQ3 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ :=
  ptSec (ddr_hG2 D) ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec (ddr_hST D) + ptSec (ddr_hG1 D)

theorem ddQ3_mem : ddQ3 D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ 1 :=
  Submodule.add_mem _
    (comp_mem_differentialOperators (ptSec_mem (ddr_hG2 D))
      (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 4) (ptSec_mem (ddr_hST D))))
    (differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ddr_hG1 D)))

set_option maxHeartbeats 800000 in
theorem ddQ1_apply (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯)
    (x : D.M) : ddQ1 D t x = D.P (fun y => (t y : FormBundle D.toSevenManifold 3 y)) x := by
  show dSec D.toSevenManifold 3 t x + ptSec (ddr_hΘc D) t x = _
  rw [ptSec_apply, dSec_apply]
  simp only [G2Datum.P, atPoint]
  rw [ContinuousLinearMap.smul_apply]
  exact (sdo_sub_smul_eq _ _ _).symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem ddQ2_apply (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯)
    (x : D.M) : ddQ2 D t x = TauCeti.mextDeriv (D.P (fun y => (t y : FormBundle D.toSevenManifold 3 y))) x := by
  have hw : (fun y => (t y : FormBundle D.toSevenManifold 3 y)) ∈ SmF D.toSevenManifold 3 := t.contMDiff
  have hs : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun y => (t y : FormBundle D.toSevenManifold 3 y)) := (mem_SmF_iff _).1 hw
  rw [congrFun (sdo_dP_eq D _ hs) x]
  show (-D.τ₀) • dSec D.toSevenManifold 4 (ptSec (ddr_hΘ D) t) x = _
  rw [dSec_apply]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem ddQ3_apply (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯)
    (x : D.M) : ddQ3 D t x = gaugeForm1 D.φ (fun y => (t y : FormBundle D.toSevenManifold 3 y)) x := by
  show sdoG2 D x (dSec D.toSevenManifold 4 (ptSec (ddr_hST D) t) x) + sdoG1 D x (t x) = _
  rw [dSec_apply]
  exact (sdo_gauge_pt (D.φ x) (D.φ x) _ _ _).trans rfl

variable (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem ddQ1_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨ddQ1 D, ddQ1_mem D⟩ ξ = (explT_P D o).symb x ξ := by
  have e : (⟨ddQ1 D, ddQ1_mem D⟩ : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 4, FormBundle D.toSevenManifold 4⟯ 1) =
      ⟨dSec D.toSevenManifold 3, dSec_mem D.toSevenManifold 3⟩ + ⟨ptSec (ddr_hΘc D),
        differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ddr_hΘc D))⟩ := rfl
  rw [e, sectionPrincipalSymbol_add]
  have h0 := sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators
    (I := 𝓘(ℝ, CoordinateSpace 7)) (BoundarylessManifold.isInteriorPoint (x := x)) (m := 0)
    ⟨ptSec (ddr_hΘc D), differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ddr_hΘc D))⟩
    (ptSec_mem (ddr_hΘc D)) ξ
  rw [h0, add_zero]
  ext v
  rw [explT_P_symb]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem ddQ2_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨ddQ2 D, ddQ2_mem D⟩ ξ = (explT_dP D o).symb x ξ := by
  have hQ₂ := ddQ2_mem D
  show sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨ptSec (ddr_hc D) ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec (ddr_hΘ D), hQ₂⟩ ξ = _
  rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 4) (ddr_hΘ D) (ddr_hc D) hQ₂ x ξ]
  ext v
  rw [explT_dP_symb]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem ddQ3_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨ddQ3 D, ddQ3_mem D⟩ ξ = (explT_gauge D o).symb x ξ := by
  have hQ₃ := comp_mem_differentialOperators (ptSec_mem (ddr_hG2 D))
      (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 4) (ptSec_mem (ddr_hST D)))
  have e : (⟨ddQ3 D, ddQ3_mem D⟩ : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ 1) =
      ⟨ptSec (ddr_hG2 D) ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec (ddr_hST D), hQ₃⟩ +
        ⟨ptSec (ddr_hG1 D), differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ddr_hG1 D))⟩ := rfl
  rw [e, sectionPrincipalSymbol_add]
  have h0 := sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators
    (I := 𝓘(ℝ, CoordinateSpace 7)) (BoundarylessManifold.isInteriorPoint (x := x)) (m := 0)
    ⟨ptSec (ddr_hG1 D), differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ddr_hG1 D))⟩
    (ptSec_mem (ddr_hG1 D)) ξ
  rw [h0, add_zero]
  rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 4) (ddr_hST D) (ddr_hG2 D) hQ₃ x ξ]
  ext v
  rw [explT_gauge_symb]
  rfl

end DDR
end Existence
end EinsteinSmallDiameter
