import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRegW
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux1
import EinsteinSmallDiameter.Existence.SolvInstDiracGardAux3

/-!
# Uniform Gårding inequality for the Dirac family `Q_t`, `t ∈ [0,1]`

From `DiracGard O t` for every `t ∈ [0,1]` (`exists_c_diracGard`) one constant works for all `t`
(`O.dirac` is affine in `t`: `GrpC.dirac_affine`; `DiracGardAux.garding_uniform`). Input to `step1_v`.
-/

open Set

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracGardAux

variable {D : G2Datum} (O : SolvOps D)

/-- **Uniform Gårding for `Q_t`.** -/
theorem diracGard_unif (h : ∀ t ∈ Icc (0 : ℝ) 1, DiracGard O t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1,
      ‖v‖ ≤ C * (‖O.dirac t v‖ + ‖inclDirac D.toSevenManifold v‖) := by
  have key := garding_uniform (O.dirac 0) (O.dirac 1 - O.dirac 0) (inclDirac D.toSevenManifold)
    (fun s hs => by
      obtain ⟨C, hC⟩ := h s hs
      refine ⟨C, fun v => ?_⟩
      have e : O.dirac 0 v + s • (O.dirac 1 - O.dirac 0) v = O.dirac s v := by
        rw [GrpC.dirac_affine O s]
        simp [sub_smul, smul_sub]; abel
      rw [e]; exact hC v)
  obtain ⟨C, hC0, hC⟩ := key
  refine ⟨C, hC0, fun t ht v => ?_⟩
  have e : O.dirac 0 v + t • (O.dirac 1 - O.dirac 0) v = O.dirac t v := by
    rw [GrpC.dirac_affine O t]
    simp [sub_smul, smul_sub]; abel
  have := hC t ht v
  rwa [e] at this

end DiracGardAux
end Existence
end EinsteinSmallDiameter
