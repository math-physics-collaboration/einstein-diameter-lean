import EinsteinSmallDiameter.Existence.SolvInstPiTAux3
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux7

/-!
# `exists_PiT`, auxiliary file 4: adjointness of `𝔤*𝖳`, orthogonality lemmas
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace PiT

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open G2 E7 L2FormsAux SolvOpsAux

variable {D : G2Datum} (O : SolvOps D)

set_option maxRecDepth 200000 in
/-- **Adjointness of `𝔤*𝖳`.** For `η ∈ H¹(Λ³)` and smooth `Z`: `⟪𝖳η, 𝔤Z⟫ = ⟪𝔤*𝖳η, Z♭⟫`. -/
theorem gaugeT_adj_H1 (TL : L2F D 3 →L[ℝ] L2F D 3)
    (hTL : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TL (smL D 3 w) = smL D 3 (fun x => opTL D x (w x)))
    (η : HF D.toSevenManifold 3 1) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪TL (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η)),
        smL D 3 (D.gaugeMap Z)⟫ =
      ⟪toL2 D 1 (O.gaugeT η), smL D 1 (flatφ D.φ Z)⟫ := by
  let L1 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := TL.comp ((toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1)))
  let L2 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 1 := (toL2 D 1 : _ →L[ℝ] L2F D 1).comp O.gaugeT
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 |
      ⟪L1 η, smL D 3 (D.gaugeMap Z)⟫ = ⟪L2 η, smL D 1 (flatφ D.φ Z)⟫} :=
    isClosed_eq (L1.continuous.inner continuous_const) (L2.continuous.inner continuous_const)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hw, rfl⟩
  show ⟪TL (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
      (smH D.toSevenManifold 3 1 w))), smL D 3 (D.gaugeMap Z)⟫ =
    ⟪toL2 D 1 (O.gaugeT (smH D.toSevenManifold 3 1 w)), smL D 1 (flatφ D.φ Z)⟫
  rw [smH_incl (by norm_num) w hw, O.gaugeT_sm w hw]
  have hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (opTForm D.φ w) := isSmoothForm_opTL D w hw
  show ⟪TL (smL D 3 w), smL D 3 (D.gaugeMap Z)⟫ =
    ⟪smL D 1 (gaugeForm1 D.φ (opTForm D.φ w)), smL D 1 (flatφ D.φ Z)⟫
  rw [hTL w hw]
  show ⟪smL D 3 (opTForm D.φ w), smL D 3 (D.gaugeMap Z)⟫ = _
  rw [real_inner_comm, GrpE.gauge_adj_smooth Z hZ _ hw',
    grpD_inner_one_flat _ (GrpE.isSmoothForm_gaugeForm1_E _ hw') Z hZ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact (GrpE.gaugeForm1_eval _ z.ofWithMetric (Z z.ofWithMetric)).symm

/-- `G (smV Z) = [𝔤Z]` for smooth `Z`. -/
theorem grpD_T_smV (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    grpD_T O (smV D.toSevenManifold 1 Z) = smL D 3 (D.gaugeMap Z) := by
  show toL2 D 3 (O.gmap (smV D.toSevenManifold 1 Z)) = _
  rw [O.gmap_sm Z hZ]

/-- `ker 𝔤*` is `L²`-orthogonal to `𝔤(H¹)`. -/
theorem orth_of_gauge_zero (η : HF D.toSevenManifold 3 1) (h : O.gauge η = 0)
    (Z : HVF D.toSevenManifold 1) :
    ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η), grpD_T O Z⟫ = 0 := by
  have hcl : IsClosed {Z : HVF D.toSevenManifold 1 |
      ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η), grpD_T O Z⟫ = 0} :=
    isClosed_eq (continuous_const.inner (grpD_T O).continuous) continuous_const
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 1 Z)
  rintro _ ⟨Z, hZ, rfl⟩
  show ⟪_, grpD_T O (smV D.toSevenManifold 1 Z)⟫ = 0
  rw [grpD_T_smV O Z hZ, GrpE.gauge_adj_H1 O η Z hZ, h, map_zero, inner_zero_left]

/-- `ker 𝔤*𝖳` is `⟪𝖳·,·⟫`-orthogonal to `𝔤(H¹)`. -/
theorem orth_of_gaugeT_zero (TL : L2F D 3 →L[ℝ] L2F D 3)
    (hTL : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TL (smL D 3 w) = smL D 3 (fun x => opTL D x (w x)))
    (η : HF D.toSevenManifold 3 1) (h : O.gaugeT η = 0) (Z : HVF D.toSevenManifold 1) :
    ⟪TL (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η)), grpD_T O Z⟫ = 0 := by
  have hcl : IsClosed {Z : HVF D.toSevenManifold 1 |
      ⟪TL (toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η)), grpD_T O Z⟫ = 0} :=
    isClosed_eq (continuous_const.inner (grpD_T O).continuous) continuous_const
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 1 Z)
  rintro _ ⟨Z, hZ, rfl⟩
  show ⟪_, grpD_T O (smV D.toSevenManifold 1 Z)⟫ = 0
  rw [grpD_T_smV O Z hZ, gaugeT_adj_H1 O TL hTL η Z hZ, h, map_zero, inner_zero_left]

end PiT
end Existence
end EinsteinSmallDiameter
