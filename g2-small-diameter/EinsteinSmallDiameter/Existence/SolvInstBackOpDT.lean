import EinsteinSmallDiameter.Existence.SolvInstBackOpAbs
import EinsteinSmallDiameter.Existence.SolvInstBackOp

/-!
# Backward operators: the local regularity step for `𝒟_𝖳 = (P, dP, 𝔤*𝖳)`

`dtLocalReg`: if the stacked manifold symbol `u ↦ (σ(d)u, -τ₀ σ(d)Θ'u, G₂ σ(d)⋆𝖳u)` is injective at
all `x`, `ξ ≠ 0`, and the three images `T ∘ Pᵗ`, `T ∘ (dP)ᵗ`, `T ∘ (𝔤*𝖳)ᵗ` are `Hᵗ` near `x`, then
`T` is `H^{t+1}` near `x`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti TauCeti.BundleTest

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxHeartbeats 800000 in
/-- Local regularity of `𝒟_𝖳` from injectivity of the stacked manifold symbol. -/
theorem dtLocalReg
    (hinj : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ u : FormBundle D.toSevenManifold 3 x, dSymb D 3 x ξ u = 0 →
        (-D.τ₀) • dSymb D 4 x ξ (dThetaL D x u) = 0 →
        sdoG2 D x (dSymb D 4 x ξ (starL D x (opTL D x u))) = 0 → u = 0)
    {T : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 3 →L[ℝ] ℝ)
      (fun x : D.M => FormBundle D.toSevenManifold 3 x →L[ℝ]
        DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) →L_c[ℝ] ℝ}
    {x : D.M} {t : ℝ}
    (k₁ : IsLocallySobolevAt t (localOperatorDualCLM (explT_P D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_P D o).mem) T) x)
    (k₂ : IsLocallySobolevAt t (localOperatorDualCLM (explT_dP D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dP D o).mem) T) x)
    (k₃ : IsLocallySobolevAt t (localOperatorDualCLM (explT_gaugeT D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gaugeT D o).mem) T) x) :
    IsLocallySobolevAt (t + 1) T x := by
  obtain ⟨Ji, hJiS, hJi⟩ := jInv_ex D o (a := 3) (b := 4) (by norm_num)
  have hJi' : ∀ x χ, jMap D o (a := 3) (b := 4) (by norm_num) x (Ji x χ) = χ := hJi
  have hc : SmoothHom 7 (FormFibre 5) (FormFibre 5)
      (fun x => (-D.τ₀) • ContinuousLinearMap.id ℝ (FormBundle D.toSevenManifold 5 x)) :=
    smoothHom_smul (smoothHom_of_forall (fun x => ContinuousLinearMap.id ℝ _) (fun u hu => hu)) _
  have hΘ := smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D)
  have hG2 := smoothHom_form (sdoG2 D) (sdoG2_smooth D)
  have hST : SmoothHom 7 (FormFibre 3) (FormFibre 4) (fun x => (starL D x).comp (opTL D x)) :=
    backJ_smoothHom_comp D (smoothHom_form (opTL D) (isSmoothForm_opTL D))
      (smoothHom_form (starL D) (isSmoothForm_starL D))
  have hQ₁ := dSec_mem D.toSevenManifold 3
  have hQ₂ := comp_mem_differentialOperators (ptSec_mem hc)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 4) (ptSec_mem hΘ))
  have hQ₃ := comp_mem_differentialOperators (ptSec_mem hG2)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 4) (ptSec_mem hST))
  have hs₁ : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨dSec D.toSevenManifold 3, hQ₁⟩ ξ = (explT_P D o).symb x ξ := by
    intro x ξ; ext v; rw [explT_P_symb]
  have hs₂ : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hc ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec hΘ, hQ₂⟩ ξ = (explT_dP D o).symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 4) hΘ hc hQ₂ x ξ]
    ext v
    rw [explT_dP_symb]
    rfl
  have hs₃ : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hG2 ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec hST, hQ₃⟩ ξ = (explT_gaugeT D o).symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 4) hST hG2 hQ₃ x ξ]
    ext v
    rw [explT_gaugeT_symb]
    rfl
  refine backSq3_abs (n := 7) (by norm_num) (explT_P D o) (explT_dP D o) (explT_gaugeT D o)
    (dSec D.toSevenManifold 3) (ptSec hc ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec hΘ)
    (ptSec hG2 ∘ₗ dSec D.toSevenManifold 4 ∘ₗ ptSec hST) hQ₁ hQ₂ hQ₃ hs₁ hs₂ hs₃
    (jMap D o (a := 4) (b := 3) (by norm_num)) (jMap D o (a := 5) (b := 2) (by norm_num))
    (jMap D o (a := 1) (b := 6) (by norm_num))
    (jMap_smooth D o _) (jMap_smooth D o _) (jMap_smooth D o _)
    (jMap D o (a := 3) (b := 4) (by norm_num)) Ji hJiS hJi' (jRho D o) (jRho_ne_zero D o)
    (fun x a => jMap_self D o _ x a) (fun x a => jMap_self D o _ x a) (fun x a => jMap_self D o _ x a)
    (fun x => finite_test o x 3) ?_ k₁ k₂ k₃
  intro x ξ hξ u h1 h2 h3
  rw [explT_P_symb] at h1
  rw [explT_dP_symb] at h2
  rw [explT_gaugeT_symb] at h3
  exact hinj x ξ hξ u h1 h2 h3

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
