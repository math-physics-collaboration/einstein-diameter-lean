import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux4

/-!
# `exists_c_diracAdjReg`, auxiliary file 5: values of `PP` on a test section

For a test section `σ` of `TM ×ᵇ Λ⁰`, `Vsec σ = Ji_V (σ ∘ inl)`, `τsec σ = Ji₀ (σ ∘ inr)`, and
`(PP σ)(x) ∘ inl = ψ_{𝔻⁽ᵗ⁾(V,u)}`, `(PP σ)(x) ∘ inr = ψ_{d*V♭}`.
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
variable (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); (CoordinateSpace 7 × FormFibre 0) →L[ℝ] ℝ,
      fun x : D.M => (DomB D) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x⟯)

/-- The vector-field section `Ji_V (σ ∘ inl)`. -/
noncomputable def Vsec : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
    fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯ :=
  ptSec (hFst D) (ptSec (jiDom_smooth D o) σ)

/-- The `Λ⁰` section `Ji₀ (σ ∘ inr)`. -/
noncomputable def τsec : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0,
    FormBundle D.toSevenManifold 0⟯ :=
  ptSec (hSnd D) (ptSec (jiDom_smooth D o) σ)

/-- Pointwise vector field. -/
noncomputable def Vfun (y : D.M) : TangentSpace 𝓘(ℝ, CoordinateSpace 7) y := Vsec D o σ y

/-- Pointwise function: the scalar of `τsec`. -/
noncomputable def ufun (y : D.M) : ℝ :=
  (τsec D o σ y : FormBundle D.toSevenManifold 0 y) (![] : Fin 0 → TangentSpace 𝓘₇ y)

theorem Vfun_smooth : SmoothVF D.toSevenManifold (Vfun D o σ) :=
  (mem_SmVF_iff (D := D.toSevenManifold) (Vfun D o σ)).1 (Vsec D o σ).contMDiff

theorem ofFunction_ufun :
    TauCeti.RoughForm.ofFunction 𝓘₇ (ufun D o σ) = fun y => (τsec D o σ y : FormBundle D.toSevenManifold 0 y) := by
  funext y
  ext v
  rw [Subsingleton.elim v ![]]
  rfl

theorem ufun_smooth : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (ufun D o σ) := by
  have h : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun y => (τsec D o σ y : FormBundle D.toSevenManifold 0 y)) :=
    (mem_SmF_iff (D := D.toSevenManifold) (fun y => (τsec D o σ y : FormBundle D.toSevenManifold 0 y))).1
      (τsec D o σ).contMDiff
  rw [← ofFunction_ufun] at h
  exact TauCeti.isSmoothForm_ofFunction_iff.1 h


set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem PP_apply (x : D.M) :
    PP D o c t σ x = jWu D o c x
      (QA D t (Vsec D o σ) x + QB D t (τsec D o σ) x, QC D (Vsec D o σ) x) := by
  have hq : (qDom D t (ptSec (jiDom_smooth D o) σ)) x =
      (QA D t (Vsec D o σ) x + QB D t (τsec D o σ) x, QC D (Vsec D o σ) x) := by
    show (ptSec (hInl D) (QA D t (Vsec D o σ)) x + ptSec (hInl D) (QB D t (τsec D o σ)) x) +
      ptSec (hInr D) (QC D (Vsec D o σ)) x = _
    simp only [ptSec_apply]
    ext <;> simp
  show jWu D o c x ((qDom D t (ptSec (jiDom_smooth D o) σ)) x) = _
  rw [hq]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem diracS_eq_QAB (x : D.M) :
    diracS D t (Vfun D o σ) (ufun D o σ) x = QA D t (Vsec D o σ) x + QB D t (τsec D o σ) x := by
  rw [diracS_eq_add D t _ _ (Vfun_smooth D o σ) (ufun_smooth D o σ), ofFunction_ufun]
  rfl

theorem jWu_comp_inl (x : D.M) (a : FormBundle D.toSevenManifold 1 x) (b : FormBundle D.toSevenManifold 0 x) :
    (jWu D o c x (a, b)).comp (ContinuousLinearMap.inl ℝ (FormBundle D.toSevenManifold 1 x)
      (FormBundle D.toSevenManifold 0 x)) = psiL D o c (k := 1) x a := by
  refine ContinuousLinearMap.ext fun a' => ?_
  rw [ContinuousLinearMap.comp_apply]
  show jWu D o c x (a, b) (a', 0) = _
  rw [jWu_apply]
  simp

theorem jWu_comp_inr (x : D.M) (a : FormBundle D.toSevenManifold 1 x) (b : FormBundle D.toSevenManifold 0 x) :
    (jWu D o c x (a, b)).comp (ContinuousLinearMap.inr ℝ (FormBundle D.toSevenManifold 1 x)
      (FormBundle D.toSevenManifold 0 x)) = psiL D o c (k := 0) x b := by
  refine ContinuousLinearMap.ext fun b' => ?_
  rw [ContinuousLinearMap.comp_apply]
  show jWu D o c x (a, b) (0, b') = _
  rw [jWu_apply]
  simp

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem PP_inl (x : D.M) :
    (PP D o c t σ x).comp (ContinuousLinearMap.inl ℝ (FormBundle D.toSevenManifold 1 x)
      (FormBundle D.toSevenManifold 0 x)) =
    psiSec D o (diracS D t (Vfun D o σ) (ufun D o σ)) c x := by
  rw [PP_apply, jWu_comp_inl, ← diracS_eq_QAB]
  exact psiL_eq_psiSec D o c (diracS D t (Vfun D o σ) (ufun D o σ)) x

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem PP_inr (x : D.M) :
    (PP D o c t σ x).comp (ContinuousLinearMap.inr ℝ (FormBundle D.toSevenManifold 1 x)
      (FormBundle D.toSevenManifold 0 x)) =
    psiSec D o (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ (Vfun D o σ)))) c x := by
  rw [PP_apply, jWu_comp_inr]
  have hcc : QC D (Vsec D o σ) x =
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ (Vfun D o σ))) x :
        FormBundle D.toSevenManifold 0 x) := by
    ext v
    exact dstar_pt D (Vfun D o σ) x v
  rw [hcc]
  exact psiL_eq_psiSec D o c (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ (Vfun D o σ)))) x

end DiracAdj
end Existence
end EinsteinSmallDiameter
