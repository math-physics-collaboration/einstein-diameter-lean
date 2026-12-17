import EinsteinSmallDiameter.Existence.SolvInstBackOpBridge
import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstBridgeAux2

/-!
# Backward operators: from an `ExplT` and a Sobolev extension to the distributional identity

`explT_dist_eq`: if `L : Hʳ(Λᵃ) → Hˢ(Λᵇ)` extends the first order operator `Op` on smooth forms and
`E : ExplT … Op`, then `toDistribution (L η) = (toDistribution η) ∘ E.P` for every `η` (density of
smooth forms, continuity of both sides).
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

set_option maxHeartbeats 800000 in
theorem explT_dist_eq (D : G2Datum) {a b : ℕ} {r s : ℝ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (L : HF D.toSevenManifold a r →L[ℝ] HF D.toSevenManifold b s)
    (hL : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      L (smH D.toSevenManifold a r w) = smH D.toSevenManifold b s (fun x => Op (fun y => w y) x))
    (η : HF D.toSevenManifold a r) :
    (formSCP D.toSevenManifold b).toDistribution s (L η) =
      localOperatorDualCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
        ((formSCP D.toSevenManifold a).toDistribution r η) := by
  have hsm : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      (formSCP D.toSevenManifold b).toDistribution s (L (smH D.toSevenManifold a r w)) =
        localOperatorDualCLM E.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
          ((formSCP D.toSevenManifold a).toDistribution r (smH D.toSevenManifold a r w)) := by
    intro w hw
    have hw' : (fun x => w x : (x : D.M) → FormBundle D.toSevenManifold a x) ∈
        SmoothSec 7 (FormFibre a) (FormBundle D.toSevenManifold a) := hw
    obtain ⟨hO, hrep⟩ := E.rep (fun x => w x) hw'
    have hOs := (mem_SmF_iff _).1 hO
    rw [hL w hw]
    have m1 := memSobolev_ofSection D.toSevenManifold w hw r
    have m2 := memSobolev_ofSection D.toSevenManifold (fun x => Op (fun y => w y) x) hOs s
    have t1 : (formSCP D.toSevenManifold a).toDistribution r (smH D.toSevenManifold a r w) =
        distOf D.toSevenManifold w := by
      unfold smH; rw [dif_pos m1]; exact (formSCP D.toSevenManifold a).toDistribution_ofMemSobolev r m1
    have t2 : (formSCP D.toSevenManifold b).toDistribution s
        (smH D.toSevenManifold b s (fun x => Op (fun y => w y) x)) =
        distOf D.toSevenManifold (fun x => Op (fun y => w y) x) := by
      unfold smH; rw [dif_pos m2]; exact (formSCP D.toSevenManifold b).toDistribution_ofMemSobolev s m2
    rw [t1, t2]
    exact hrep
  ext φ
  have hc1 : Continuous fun η : HF D.toSevenManifold a r =>
      (formSCP D.toSevenManifold b).toDistribution s (L η) φ :=
    ((formSCP D.toSevenManifold b).continuous_toDistribution_apply s φ).comp L.continuous
  have hc2 : Continuous fun η : HF D.toSevenManifold a r =>
      localOperatorDualCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
        ((formSCP D.toSevenManifold a).toDistribution r η) φ := by
    simp only [localOperatorDualCLM_apply]
    exact (formSCP D.toSevenManifold a).continuous_toDistribution_apply r _
  have hcl := isClosed_eq hc1 hc2
  have hS : {x | ∃ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w ∧ smH D.toSevenManifold a r w = x} ⊆
      {η | (formSCP D.toSevenManifold b).toDistribution s (L η) φ =
        localOperatorDualCLM E.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
          ((formSCP D.toSevenManifold a).toDistribution r η) φ} := by
    rintro _ ⟨w, hw, rfl⟩
    exact congrArg (fun T => T φ) (hsm w hw)
  exact (closure_minimal hS hcl) (smH_dense D.toSevenManifold a r η)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
