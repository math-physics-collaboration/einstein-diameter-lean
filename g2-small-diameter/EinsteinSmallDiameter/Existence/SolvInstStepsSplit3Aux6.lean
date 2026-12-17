import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux5
import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux3

/-!
# Helpers (6): `𝔤*` is the `L²_φ`-adjoint of `𝔤` on `H¹`; the membership `ker 𝔤* ⊆ 𝒮²`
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

set_option maxRecDepth 200000 in
/-- For `η ∈ H¹(Λ³)` and smooth `Z`: `⟪η, 𝔤Z⟫ = ⟪𝔤*η, Z♭⟫` (in `L²_φ`). -/
theorem gauge_adj_H1 (η : HF D.toSevenManifold 3 1) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪toL2 D 1 (O.gauge η), smL D 1 (flatφ D.φ Z)⟫ := by
  let L1 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 3 := (toL2 D 3 : _ →L[ℝ] L2F D 3).comp
    ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1))
  let L2 : HF D.toSevenManifold 3 1 →L[ℝ] L2F D 1 := (toL2 D 1 : _ →L[ℝ] L2F D 1).comp O.gauge
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 |
      ⟪L1 η, smL D 3 (D.gaugeMap Z)⟫ = ⟪L2 η, smL D 1 (flatφ D.φ Z)⟫} :=
    isClosed_eq (L1.continuous.inner continuous_const) (L2.continuous.inner continuous_const)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hw, rfl⟩
  show ⟪toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num)
      (smH D.toSevenManifold 3 1 w)), smL D 3 (D.gaugeMap Z)⟫ =
    ⟪toL2 D 1 (O.gauge (smH D.toSevenManifold 3 1 w)), smL D 1 (flatφ D.φ Z)⟫
  rw [smH_incl (by norm_num) w hw, O.gauge_sm w hw]
  show ⟪smL D 3 w, smL D 3 (D.gaugeMap Z)⟫ = ⟪smL D 1 (gaugeForm1 D.φ w), smL D 1 (flatφ D.φ Z)⟫
  rw [real_inner_comm, gauge_adj_smooth Z hZ w hw,
    grpD_inner_one_flat _ (isSmoothForm_gaugeForm1_E w hw) Z hZ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact (gaugeForm1_eval w z.ofWithMetric (Z z.ofWithMetric)).symm

/-- `ker 𝔤* ⊆ 𝒮²`: an `H¹` form with `𝔤*η = 0` lies in `𝒮²` (as an `L²_φ` class). -/
theorem toL2_mem_Sig_of_gauge (η : HF D.toSevenManifold 3 1) (h : O.gauge η = 0) :
    toL2 D 3 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) ∈ Sig D := by
  intro Z hZ
  rw [gauge_adj_H1 O η Z hZ, h, map_zero, inner_zero_left]

end GrpE
end Existence
end EinsteinSmallDiameter
