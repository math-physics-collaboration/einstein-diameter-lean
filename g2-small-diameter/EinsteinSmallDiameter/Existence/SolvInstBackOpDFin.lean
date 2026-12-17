import EinsteinSmallDiameter.Existence.SolvInstBackOpD
import EinsteinSmallDiameter.Existence.SolvInstBackOpDm
import EinsteinSmallDiameter.Existence.SolvInstBackOpReg

/-!
# Backward operators: the regularity of `𝒟` (`dReg`)

`dReg_main` is `DReg O` of `SolvInstStepsSplitReg.lean` with `RegF` unfolded (that file imports this one).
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
/-- **`dReg`, unfolded.** -/
theorem dReg_main (D : G2Datum) (O : SolvOps D) (k : ℕ) (η : HF D.toSevenManifold 3 1)
    (h₁ : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 4 (k : ℝ)),
      (formSCP D.toSevenManifold 4).inclusion h u' = O.P η)
    (h₂ : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 5 (k : ℝ)),
      (formSCP D.toSevenManifold 5).inclusion h u' = O.dP η)
    (h₃ : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold 1 (k : ℝ)),
      (formSCP D.toSevenManifold 1).inclusion h u' = O.gauge η) :
    ∃ (h : (1 : ℝ) ≤ (k : ℝ) + 1) (u' : HF D.toSevenManifold 3 ((k : ℝ) + 1)),
      (formSCP D.toSevenManifold 3).inclusion h u' = η := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  set T := (formSCP D.toSevenManifold 3).toDistribution 1 η with hT
  have m : ∀ {b : ℕ} (u : HF D.toSevenManifold b 0)
      (hu : ∃ (h : (0 : ℝ) ≤ k) (u' : HF D.toSevenManifold b (k : ℝ)),
        (formSCP D.toSevenManifold b).inclusion h u' = u),
      (formSCP D.toSevenManifold b).MemSobolev (k : ℝ) ((formSCP D.toSevenManifold b).toDistribution 0 u) := by
    intro b u ⟨h, u', hu'⟩
    rw [← hu', (formSCP D.toSevenManifold b).toDistribution_inclusion]
    exact (formSCP D.toSevenManifold b).memSobolev_toDistribution _ u'
  have d₁ := explT_dist_eq D (explT_P D o) O.P (fun w hw => O.P_sm w hw) η
  have d₂ := explT_dist_eq D (explT_dP D o) O.dP (fun w hw => O.dP_sm w hw) η
  have d₃ := explT_dist_eq D (explT_gauge D o) O.gauge (fun w hw => O.gauge_sm w hw) η
  have g₁ := m _ h₁
  have g₂ := m _ h₂
  have g₃ := m _ h₃
  rw [d₁] at g₁
  rw [d₂] at g₂
  rw [d₃] at g₃
  have hm : (formSCP D.toSevenManifold 3).MemSobolev ((k : ℝ) + 1) T := by
    rw [SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    intro x
    exact dLocalReg D o (d_hinj D)
      (((formSCP D.toSevenManifold 4).memSobolev_iff_forall_isLocallySobolevAt.1 g₁) x)
      (((formSCP D.toSevenManifold 5).memSobolev_iff_forall_isLocallySobolevAt.1 g₂) x)
      (((formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1 g₃) x)
  refine ⟨by linarith, (formSCP D.toSevenManifold 3).ofMemSobolev _ hm, ?_⟩
  apply (formSCP D.toSevenManifold 3).toDistribution_injective 1
  rw [(formSCP D.toSevenManifold 3).toDistribution_inclusion,
    (formSCP D.toSevenManifold 3).toDistribution_ofMemSobolev _ hm]

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
