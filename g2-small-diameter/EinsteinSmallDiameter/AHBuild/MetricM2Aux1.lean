import EinsteinSmallDiameter.AHBuild.Defs
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Stereo

/-!
# Lemma M2: symmetry of the metric
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.MetricM2

theorem gmat_symm (y : E4) (a b : Fin 4) : gmat y a b = gmat y b a := by
  unfold gmat
  exact Gform_symm (Sinv_symm y) (dSinv_symm y _) (dSinv_symm y _)

theorem gField_symm (y v w : E4) : gField y v w = gField y w v := by
  unfold gField
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [gmat_symm y b a]
  ring

theorem restrict_gField_symm (y : ↥Yset) (v w : TangentSpace 𝓘(ℝ, E4) y) :
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E4)) (fun x => gField x) Yset y v w =
    TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E4)) (fun x => gField x) Yset y w v := by
  exact gField_symm _ _ _

end EinsteinSmallDiameter.AHBuild.MetricM2
