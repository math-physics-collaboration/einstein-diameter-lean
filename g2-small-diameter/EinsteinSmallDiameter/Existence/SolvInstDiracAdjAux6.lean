import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux5

/-!
# `exists_c_diracAdjReg`, auxiliary file 6: the distributional identity

For a weak solution `(z, h)` of the adjoint equation, `T_z ∘ PP = T_h ∘ M` on test sections of `TM ×ᵇ Λ⁰`,
where `T_z = pushD inl T_{z₁} + pushD inr T_{z₂}` and `M` is the pointwise bundle map
`σ ↦ (ψ ∘ ♭ ∘ Ji_V (σ ∘ inl), ψ ∘ Ji₀ (σ ∘ inr))`.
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

theorem hM1_smooth :
    SmoothHom (V₁ := TestBundleV D.toSevenManifold) (V₂ := TestBundle D.toSevenManifold 1) 7
      (CoordinateSpace 7 →L[ℝ] ℝ) (FormFibre 1 →L[ℝ] ℝ)
      (fun x => (psiL D o c x (k := 1)).comp ((flatL D x).comp (iV D o x))) :=
  backJ_smoothHom_comp D (backJ_smoothHom_comp D (iV_smooth D o) (smoothHom_flatL D))
    (psiL_smooth D o c 1)

theorem hM0_smooth :
    SmoothHom (V₁ := TestBundle D.toSevenManifold 0) (V₂ := TestBundle D.toSevenManifold 0) 7
      (FormFibre 0 →L[ℝ] ℝ) (FormFibre 0 →L[ℝ] ℝ)
      (fun x => (psiL D o c x (k := 0)).comp (i0 D o x)) :=
  backJ_smoothHom_comp D (i0_smooth D o) (psiL_smooth D o c 0)

theorem hDinl : SmoothHom (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (V₂ := DomB D) 7
    (CoordinateSpace 7) (CoordinateSpace 7 × FormFibre 0)
    (fun x => ContinuousLinearMap.inl ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (FormBundle D.toSevenManifold 0 x)) :=
  prodHom_inl (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0)

theorem hDinr : SmoothHom (V₁ := FormBundle D.toSevenManifold 0) (V₂ := DomB D) 7
    (FormFibre 0) (CoordinateSpace 7 × FormFibre 0)
    (fun x => ContinuousLinearMap.inr ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (FormBundle D.toSevenManifold 0 x)) :=
  prodHom_inr (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- Right-hand side operator, vector part: `σ ↦ ψ ∘ ♭ ∘ Ji_V (σ ∘ inl)`. -/
noncomputable def R1 :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1 →L[ℝ] ℝ, TestBundle D.toSevenManifold 1⟯ :=
  ptSec (hM1_smooth D o c) ∘ₗ ptDual (hDinl D)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- Right-hand side operator, scalar part: `σ ↦ ψ ∘ Ji₀ (σ ∘ inr)`. -/
noncomputable def R0 :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0 →L[ℝ] ℝ, TestBundle D.toSevenManifold 0⟯ :=
  ptSec (hM0_smooth D o c) ∘ₗ ptDual (hDinr D)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem R1_mem : R1 D o c ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1 →L[ℝ] ℝ, TestBundle D.toSevenManifold 1⟯ 0 :=
  comp_mem_differentialOperators (ptSec_mem _) (ptDual_mem _)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem R0_mem : R0 D o c ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0 →L[ℝ] ℝ, TestBundle D.toSevenManifold 0⟯ 0 :=
  comp_mem_differentialOperators (ptSec_mem _) (ptDual_mem _)


variable (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯)

theorem Vfun_eq (x : D.M) : Vfun D o σ x = iV D o x ((σ x).comp (ContinuousLinearMap.inl ℝ
    (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (FormBundle D.toSevenManifold 0 x))) := by
  show (jiDom D o x (σ x)).1 = _
  rw [jiDom_apply]

theorem τsec_eq (x : D.M) : (τsec D o σ x : FormBundle D.toSevenManifold 0 x) =
    i0 D o x ((σ x).comp (ContinuousLinearMap.inr ℝ
    (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (FormBundle D.toSevenManifold 0 x))) := by
  show (jiDom D o x (σ x)).2 = _
  rw [jiDom_apply]

/-- `L²`-transposition with explicit test, in the direction used below. -/
theorem l2T' (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g)
    {k : ℕ} (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ w')
    (ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre k →L[ℝ] ℝ) (TestBundle D.toSevenManifold k))
    (hψ : ∀ x, ψ x = psiSec D o w' c x) (u : HF D.toSevenManifold k 0) :
    (formSCP D.toSevenManifold k).toDistribution 0 u ψ = ⟪toL2 D k u, smL D k w'⟫ :=
  (ggr_l2T D o c hc w' hw' ψ hψ u).symm

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3200000 in
/-- **The distributional identity.** -/
theorem adj_dist_id (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g)
    (z h : HF D.toSevenManifold 1 0 × HF D.toSevenManifold 0 0)
    (H : ∀ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ), SmoothVF D.toSevenManifold V →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
        ⟪toL2 D 1 z.1, smL D 1 (diracS D t V u)⟫ +
          ⟪toL2 D 0 z.2, smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))⟫ =
        ⟪toL2 D 1 h.1, smL D 1 (flatφ D.φ V)⟫ +
          ⟪toL2 D 0 h.2, smL D 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u)⟫) :
    localOperatorDualCLM (PP D o c t)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (PP_mem D o c t))
      (SolvSymbSq.pushD (hInl D) ((formSCP D.toSevenManifold 1).toDistribution 0 z.1) +
        SolvSymbSq.pushD (hInr D) ((formSCP D.toSevenManifold 0).toDistribution 0 z.2)) =
    localOperatorDualCLM (R1 D o c)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (R1_mem D o c))
      ((formSCP D.toSevenManifold 1).toDistribution 0 h.1) +
    localOperatorDualCLM (R0 D o c)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (R0_mem D o c))
      ((formSCP D.toSevenManifold 0).toDistribution 0 h.2) := by
  have hPP : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯) (x : D.M),
      (∀ᶠ y in nhds x, s y = 0) → PP D o c t s x = 0 :=
    fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (PP_mem D o c t)
  ext φ
  rw [map_add, _root_.add_apply, _root_.add_apply,
    ← pairAbs_dual_ptDual (hInl D) hPP, ← pairAbs_dual_ptDual (hInr D) hPP,
    localOperatorDualCLM_apply, localOperatorDualCLM_apply, localOperatorDualCLM_apply,
    localOperatorDualCLM_apply]
  set σ := ((ofCompactlySupported _ _ _).symm φ).val with hσ
  have hV := Vfun_smooth D o σ
  have hu := ufun_smooth D o σ
  rw [l2T' D o c hc (diracS D t (Vfun D o σ) (ufun D o σ)) (GrpC.diracS_smooth_aux (D := D) t _ _ hV hu) _
      (fun x => by rw [localOperatorCLM_apply]; exact PP_inl D o c t σ x) z.1,
    l2T' D o c hc _ (GrpC.dstar_smooth_aux (D := D) _ hV) _
      (fun x => by rw [localOperatorCLM_apply]; exact PP_inr D o c t σ x) z.2,
    l2T' D o c hc (flatφ D.φ (Vfun D o σ)) (slv_isSmoothForm_flatφ D _ hV) _
      (fun x => by
        rw [localOperatorCLM_apply]
        refine (congrArg (fun a => psiL D o c x a) ?_).trans (psiL_eq_psiSec D o c (flatφ D.φ (Vfun D o σ)) x)
        exact congrArg (flatL D x) (Vfun_eq D o σ x).symm) h.1,
    l2T' D o c hc (TauCeti.RoughForm.ofFunction 𝓘₇ (ufun D o σ))
      (TauCeti.isSmoothForm_ofFunction_iff.2 hu) _
      (fun x => by
        rw [localOperatorCLM_apply]
        refine (congrArg (fun a => psiL D o c x a) ?_).trans
          (psiL_eq_psiSec D o c (TauCeti.RoughForm.ofFunction 𝓘₇ (ufun D o σ)) x)
        rw [ofFunction_ufun]
        exact (τsec_eq D o σ x).symm) h.2]
  exact H _ _ hV hu

end DiracAdj
end Existence
end EinsteinSmallDiameter
