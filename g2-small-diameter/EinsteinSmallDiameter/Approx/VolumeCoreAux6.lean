import EinsteinSmallDiameter.Approx.VolumeCoreAux3

/-! Helpers for `VolumeCore` (V4): the split of the standard basis of `E7`. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem vca_tProj_e_inl (a : Fin 3) : tProj (E7.e (vcaσ (Sum.inl a))) = EuclideanSpace.single a (1 : ℝ) := by
  ext j
  fin_cases a <;> fin_cases j <;> simp [tProj, E7.e, vcaσ_inl, Pi.single_apply]

theorem vca_tProj_e_inr (b : Fin 4) : tProj (E7.e (vcaσ (Sum.inr b))) = 0 := by
  ext j
  fin_cases b <;> fin_cases j <;> simp [tProj, E7.e, vcaσ_inr]

theorem vca_wProj_ofLp (x : E7) (j : Fin 4) : (wProj x).ofLp j = E7.coord (![0, 4, 5, 6] j) x := rfl

theorem vca_wProj_e_inl (a : Fin 3) : wProj (E7.e (vcaσ (Sum.inl a))) = 0 := by
  apply PiLp.ext
  intro j
  rw [vca_wProj_ofLp]
  show _ = (0 : EuclideanSpace ℝ (Fin 4)) j
  fin_cases a <;> fin_cases j <;> simp [E7.e, vcaσ_inl]

theorem vca_wProj_e_inr (b : Fin 4) : wProj (E7.e (vcaσ (Sum.inr b))) = EuclideanSpace.single b (1 : ℝ) := by
  apply PiLp.ext
  intro j
  rw [vca_wProj_ofLp]
  show _ = (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) j
  fin_cases b <;> fin_cases j <;> simp [E7.e, vcaσ_inr, Pi.single_apply]

end Approx
end EinsteinSmallDiameter
