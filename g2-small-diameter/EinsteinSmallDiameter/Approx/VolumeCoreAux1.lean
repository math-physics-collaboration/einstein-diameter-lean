import EinsteinSmallDiameter.Approx.VolumeBulk
import EinsteinSmallDiameter.Existence.CoreY
import EinsteinSmallDiameter.Approx.DiamPartsAux2

/-! Helpers for `VolumeCore` (V4): the product metric `prod_inner_eq`. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem vca_xi_norm (Y : CoreY) (p : E3 × Y.ah.Y) (a : E3) (w' : TangentSpace 𝓘₄ p.2) :
    ‖adaptedMap Y p (e37 (a, w'))‖ ^ 2 = ∑ i : Fin 3, (a i) ^ 2 + ‖w'‖ ^ 2 := by
  refine (EuclideanSpace.norm_sq_eq _).trans ?_
  simp only [Fin.sum_univ_seven, adaptedMap_apply, adaptedFun, E7.ofFun, adaptedCoords, signN, permN]
  have hP := (adaptedBasis Y p.2).sum_sq_norm_inner_right w'
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hP
  rw [← hP]
  simp [Matrix.cons_val, Fin.isValue, Fin.sum_univ_three]
  ring

theorem vca_prod_inner_eq (P : Params) (Y : CoreY) (q : CoreCover P Y.ah) (u : E3)
    (w : TangentSpace 𝓘₄ q.1.2) :
    Assembly.formInner (atPoint (phiProd P Y.ah) q) (e37 (u, w)) (e37 (u, w)) =
      ∑ i : Fin 3, (lam P Y.ah i q ![e37 (u, w)]) ^ 2 + P.gs ^ 2 * ‖w‖ ^ 2 := by
  have h1 := dpa_phiProd_eq P Y q
  have h2 : atPoint (phiN Y) q.1 = pullAlt (adaptedMap Y q.1 : E7 →L[ℝ] E7) stdPhi :=
    phiN_eq_pullAlt_adaptedMap Y q.1
  have h3 : atPoint (phiProd P Y.ah) q =
      pullAlt (((dpaM P Y q).trans (adaptedMap Y q.1) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPhi := by
    rw [h1, h2, ← pullAlt_comp]
    rfl
  rw [h3, Assembly.formInner_frame]
  have hA : ((dpaM P Y q).trans (adaptedMap Y q.1)) (e37 (u, w)) =
      adaptedMap Y q.1 (e37 (dpaLam P q.1.1 u, P.gs • w)) := by
    simp only [ContinuousLinearEquiv.trans_apply, dpaM_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  rw [hA, real_inner_self_eq_norm_sq, vca_xi_norm Y q.1 _ (P.gs • w), norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs]
  simp only [dpa_lam_apply, ContinuousLinearEquiv.symm_apply_apply]

end Approx
end EinsteinSmallDiameter
