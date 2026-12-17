import EinsteinSmallDiameter.Existence.SolvInstGGRegAux4

/-!
# `gg_reg`, auxiliary file 5: the distributional identity for a weak solution of `𝔤*𝔤W = a♯`
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GGR

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- `𝔤 Z` is smooth for smooth `Z`. -/
theorem ggr_gauge_smooth (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (D.gaugeMap Z) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨_, -, -, hmem⟩ := isWeakOp_gaugeMap D o
  exact (mem_SmF_iff _).1 (hmem _ ((mem_SmVF_iff Z).2 hZ)).1

/-- The pairing `J_S u (v) = ψ_{S u}(v)` as a smooth bundle map. -/
theorem ggr_JS_smooth (c : ℝ)
    (S : (x : D.M) → FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x)
    (hS : SmoothHom (V₁ := FormBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3) (FormFibre 3) S) :
    SmoothHom (V₁ := FormBundle D.toSevenManifold 3) (V₂ := TestBundle D.toSevenManifold 3) 7
      (FormFibre 3) (FormFibre 3 →L[ℝ] ℝ) (fun x => (psiL D o c x (k := 3)).comp (S x)) :=
  backJ_smoothHom_comp D hS (psiL_smooth D o c 3)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 200000 in
/-- **Distributional identity.** -/
theorem ggr_dist_id (O : SolvOps D) (c : ℝ)
    (S : (x : D.M) → FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 3 x)
    (hS : SmoothHom (V₁ := FormBundle D.toSevenManifold 3) (V₂ := FormBundle D.toSevenManifold 3) 7
      (FormFibre 3) (FormFibre 3) S)
    (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g)
    (Ji : (x : D.M) → TestBundleV D.toSevenManifold x →L[ℝ] TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (hJiS : SmoothHom (V₁ := TestBundleV D.toSevenManifold)
        (V₂ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) 7
        (CoordinateSpace 7 →L[ℝ] ℝ) (CoordinateSpace 7) Ji)
    (hM : SmoothHom (V₁ := TestBundleV D.toSevenManifold) (V₂ := TestBundle D.toSevenManifold 1) 7
        (CoordinateSpace 7 →L[ℝ] ℝ) (FormFibre 1 →L[ℝ] ℝ)
        (fun x => (psiL D o c x (k := 1)).comp ((flatL D x).comp (Ji x))))
    (W : HVF D.toSevenManifold 1) (a : HF D.toSevenManifold 1 0)
    (h : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap W), smL D 3 (fun x => S x (D.gaugeMap Z x))⟫ =
        ⟪toL2 D 1 a, smL D 1 (flatφ D.φ Z)⟫) :
    localOperatorDualCLM (ptSec (ggr_JS_smooth D o c S hS) ∘ₗ ggQ D ∘ₗ ptSec hJiS)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (comp_mem_differentialOperators (ptSec_mem (ggr_JS_smooth D o c S hS))
          (comp_mem_differentialOperators (ggQ_mem D) (ptSec_mem hJiS))))
      (localOperatorDualCLM (explT_gmap D o).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gmap D o).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 W)) =
    localOperatorDualCLM (ptSec hM)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptSec_mem hM))
      ((formSCP D.toSevenManifold 1).toDistribution 0 a) := by
  ext φ
  have hd := explT_distV_eq D (explT_gmap D o) O.gmap (fun V hV => O.gmap_sm V hV) W
  rw [← hd]
  rw [localOperatorDualCLM_apply, localOperatorDualCLM_apply]
  set Z : (x : D.M) → TangentSpace 𝓘₇ x := fun y => (Ji y (φ y) : TangentSpace 𝓘₇ y) with hZdef
  have hZ : SmoothVF D.toSevenManifold Z :=
    (mem_SmVF_iff Z).1 (hJiS.apply_mem (u := fun x => φ x) φ.contMDiff)
  have hgS0 := ggr_gauge_smooth D Z hZ
  have hgS : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun x => S x (D.gaugeMap Z x)) :=
    (mem_SmF_iff (D := D.toSevenManifold) _).1
      (hS.apply_mem (u := fun x => D.gaugeMap Z x) ((mem_SmF_iff (D := D.toSevenManifold) _).2 hgS0))
  have hfS : TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ Z) := slv_isSmoothForm_flatφ D Z hZ
  have hψ : ∀ x, (localOperatorCLM (ptSec (ggr_JS_smooth D o c S hS) ∘ₗ ggQ D ∘ₗ ptSec hJiS)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (comp_mem_differentialOperators (ptSec_mem (ggr_JS_smooth D o c S hS))
          (comp_mem_differentialOperators (ggQ_mem D) (ptSec_mem hJiS)))) φ) x =
      psiSec D o (fun x => S x (D.gaugeMap Z x)) c x := by
    intro x
    rw [localOperatorCLM_apply]
    show psiL D o c x (S x (ggQ D (ptSec hJiS ((ofCompactlySupported _ _ _).symm φ).val) x)) = _
    rw [ggQ_apply]
    exact psiL_eq_psiSec D o c (fun x => S x (D.gaugeMap Z x)) x
  have hψ' : ∀ x, (localOperatorCLM (ptSec hM)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptSec_mem hM)) φ) x =
      psiSec D o (flatφ D.φ Z) c x := by
    intro x
    rw [localOperatorCLM_apply]
    exact psiL_eq_psiSec D o c (flatφ D.φ Z) x
  rw [← ggr_l2T D o c hc (fun x => S x (D.gaugeMap Z x)) hgS _ hψ (O.gmap W), h Z hZ,
    ggr_l2T D o c hc (flatφ D.φ Z) hfS _ hψ' a]

end GGR
end Existence
end EinsteinSmallDiameter
