import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux6

/-!
# Helpers (7): `𝔤` compatibility `H² → H¹`, and the weak `d` of an `H¹` 3-form
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpE

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- `𝔤 : H² → H¹` is the order-one-higher copy of `𝔤 : H¹ → H⁰`. -/
theorem incl_gmap2 (W : HVF D.toSevenManifold 2) :
    (formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1) (O.gmap2 W) =
      O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2) W) := by
  let f1 : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 3 0 :=
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1)).comp O.gmap2
  let f2 : HVF D.toSevenManifold 2 →L[ℝ] HF D.toSevenManifold 3 0 :=
    O.gmap.comp ((vecSCP D.toSevenManifold).inclusion (by norm_num : (1 : ℝ) ≤ 2))
  have hcl : IsClosed {W : HVF D.toSevenManifold 2 | f1 W = f2 W} :=
    isClosed_eq f1.continuous f2.continuous
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 2 W)
  rintro _ ⟨Z, hZ, rfl⟩
  show (formSCP D.toSevenManifold 3).inclusion (by norm_num) (O.gmap2 (smV D.toSevenManifold 2 Z)) =
    O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) (smV D.toSevenManifold 2 Z))
  rw [O.gmap2_sm Z hZ, smV_incl (by norm_num) Z hZ, O.gmap_sm Z hZ,
    smH_incl (by norm_num) _ (grpD_smooth_gaugeMap Z hZ)]

/-- On smooth forms `Pw + τ₀Θ'w = dw`, in `L²_φ(Λ⁴)`. -/
theorem P_add_theta_smooth (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    toL2 D 4 (smH D.toSevenManifold 4 0 (D.P w)) +
        D.τ₀ • thetaL2F D (smL D 3 w) = smL D 4 (TauCeti.mextDeriv w) := by
  have hP := isSmoothForm_P w hw
  have hT : TauCeti.IsSmoothForm 𝓘₇ ∞
      (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) :=
    SolvOpsAux.isSmoothForm_dThetaL (D := D) w hw
  have hT' : TauCeti.IsSmoothForm 𝓘₇ ∞
      (fun x => D.τ₀ • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) :=
    hT.smul D.τ₀
  have h1 : (thetaL2F D) (smL D 3 w) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) :=
    (exists_thetaL2F D).choose_spec w hw
  have h2 := SolvOpsAux.smH_smul D.toSevenManifold 0 D.τ₀
    (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) hT
  have h3 := SolvOpsAux.smH_add D.toSevenManifold 0 (D.P w) _ hP hT'
  have h6 : smH D.toSevenManifold 4 0 (D.P w) + smH D.toSevenManifold 4 0
      (fun x => D.τ₀ • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) =
      smH D.toSevenManifold 4 0 (TauCeti.mextDeriv w) := by
    rw [← h3]
    congr 1
    funext x
    show atPoint (k := 4) (TauCeti.mextDeriv w) x - D.τ₀ • fderiv ℝ Theta (D.φ x) (w x) +
      D.τ₀ • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4) = _
    exact sub_add_cancel _ _
  rw [h1]
  show smL D 4 (D.P w) + D.τ₀ • smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) =
    smL D 4 (TauCeti.mextDeriv w)
  unfold smL
  have h7 : toL2 D 4 (smH D.toSevenManifold 4 0 (D.P w)) + toL2 D 4 (smH D.toSevenManifold 4 0
      (fun x => D.τ₀ • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4))) =
      toL2 D 4 (smH D.toSevenManifold 4 0 (TauCeti.mextDeriv w)) := by
    rw [← map_add]; exact congrArg _ h6
  have h8 : toL2 D 4 (smH D.toSevenManifold 4 0
      (fun x => D.τ₀ • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4))) =
      D.τ₀ • toL2 D 4 (smH D.toSevenManifold 4 0 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4))) :=
    (congrArg (toL2 D 4) h2).trans (map_smul _ _ _)
  exact (congrArg (fun t => toL2 D 4 (smH D.toSevenManifold 4 0 (D.P w)) + t) h8).symm.trans h7

set_option maxRecDepth 200000 in
/-- The weak `d` of an `H¹` 3-form: `d η = Pη + τ₀Θ'η` pairs against `χ` like `η` pairs against
the formal codifferential `χ'` (the defining identity of `IsCodiff`, extended from smooth `η`). -/
theorem weakd_H1 (η : HF D.toSevenManifold 3 1) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D 4 (TauCeti.mextDeriv w), smL D 4 χ⟫ = ⟪smL D 3 w, smL D 3 χ'⟫) :
    ⟪toL2 D 4 (O.P η) + D.τ₀ • thetaL2F D (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion
        (by norm_num) η)), smL D 4 χ⟫ =
      ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η), smL D 3 χ'⟫ := by
  let L1 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1))
  let Fa : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 4 :=
    (toL2 D 4 : _ →L[ℝ] L2F D 4).comp O.P + D.τ₀ • (thetaL2F D).comp L1
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 |
      ⟪Fa η, smL D 4 χ⟫ = ⟪L1 η, smL D 3 χ'⟫} :=
    isClosed_eq (Fa.continuous.inner continuous_const) (L1.continuous.inner continuous_const)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hwS, rfl⟩
  have hL1 : L1 (smH D.toSevenManifold 3 1 w) = smL D 3 w := by
    show toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (smH D.toSevenManifold 3 1 w)) = _
    rw [smH_incl (by norm_num) w hwS]
  have hFa : Fa (smH D.toSevenManifold 3 1 w) = smL D 4 (TauCeti.mextDeriv w) := by
    show toL2 D 4 (O.P (smH D.toSevenManifold 3 1 w)) + D.τ₀ • thetaL2F D (L1 (smH D.toSevenManifold 3 1 w)) = _
    rw [hL1, O.P_sm w hwS]
    exact P_add_theta_smooth w hwS
  show ⟪Fa (smH D.toSevenManifold 3 1 w), smL D 4 χ⟫ = ⟪L1 (smH D.toSevenManifold 3 1 w), smL D 3 χ'⟫
  rw [hFa, hL1]
  exact hw w hwS

end GrpE
end Existence
end EinsteinSmallDiameter
