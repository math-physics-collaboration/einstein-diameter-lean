import EinsteinSmallDiameter.Approx.AtlasModelsTransHiBoundsAux1

/-!
Helpers for `AtlasModelsTransHiBounds.lean`: B3–B5.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

theorem trhX_aff_dev (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w x : E7) :
    ‖trhAff P s ε δ₀ v w x - (signIso ε x + δ₀)‖ ≤
      4 * Scales.mt P * |s| * (‖v‖ * ‖x‖ + ‖δ₀‖ * ‖x‖ + ‖w‖ * ‖δ₀‖ + ‖w‖ * ‖x‖) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  rw [trh_aff_eq, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have h1 := trhX_B_norm P v x
  have h2 := trhX_B_norm P δ₀ (signIso ε x)
  have h3 := trhX_B_norm P w δ₀
  have h4 := trhX_B_norm P w (signIso ε x)
  simp only [LinearIsometryEquiv.norm_map] at h1 h2 h4
  have h5 : ‖signIso ε (trhB P v x) + trhB P δ₀ (signIso ε x) - trhB P w δ₀ - trhB P w (signIso ε x)‖ ≤
      ‖trhB P v x‖ + ‖trhB P δ₀ (signIso ε x)‖ + ‖trhB P w δ₀‖ + ‖trhB P w (signIso ε x)‖ := by
    have := norm_sub_le (signIso ε (trhB P v x) + trhB P δ₀ (signIso ε x) - trhB P w δ₀) (trhB P w (signIso ε x))
    have := norm_sub_le (signIso ε (trhB P v x) + trhB P δ₀ (signIso ε x)) (trhB P w δ₀)
    have := norm_add_le (signIso ε (trhB P v x)) (trhB P δ₀ (signIso ε x))
    simp only [LinearIsometryEquiv.norm_map] at *
    linarith
  have : 0 ≤ |s| := abs_nonneg s
  calc |s| * _ ≤ |s| * (4 * Scales.mt P * (‖v‖ * ‖x‖ + ‖δ₀‖ * ‖x‖ + ‖w‖ * ‖δ₀‖ + ‖w‖ * ‖x‖)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) this
    _ = _ := by ring

theorem trhX_affL_apply (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w ξ : E7) :
    trhAffL P s ε δ₀ v w ξ = signIso ε ξ + s • (signIso ε (trhB P v ξ) + trhB P δ₀ (signIso ε ξ) -
      trhB P w (signIso ε ξ)) := by
  ext i
  fin_cases i <;> simp [trhAffL, trh_B_coord, GroupAux.coord_signIso, GroupAux.sgn] <;>
    split_ifs <;> ring

theorem trhX_affL_dev (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) :
    ‖trhAffL P s ε δ₀ v w - (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤
      4 * Scales.mt P * |s| * (‖v‖ + ‖δ₀‖ + ‖w‖) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun ξ => ?_)
  have e : (trhAffL P s ε δ₀ v w - (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap) ξ =
      s • (signIso ε (trhB P v ξ) + trhB P δ₀ (signIso ε ξ) - trhB P w (signIso ε ξ)) := by
    rw [ContinuousLinearMap.sub_apply, trhX_affL_apply]
    simp
  rw [e, norm_smul, Real.norm_eq_abs]
  have h1 := trhX_B_norm P v ξ
  have h2 := trhX_B_norm P δ₀ (signIso ε ξ)
  have h4 := trhX_B_norm P w (signIso ε ξ)
  simp only [LinearIsometryEquiv.norm_map] at h1 h2 h4
  have h5 : ‖signIso ε (trhB P v ξ) + trhB P δ₀ (signIso ε ξ) - trhB P w (signIso ε ξ)‖ ≤
      ‖trhB P v ξ‖ + ‖trhB P δ₀ (signIso ε ξ)‖ + ‖trhB P w (signIso ε ξ)‖ := by
    have := norm_sub_le (signIso ε (trhB P v ξ) + trhB P δ₀ (signIso ε ξ)) (trhB P w (signIso ε ξ))
    have := norm_add_le (signIso ε (trhB P v ξ)) (trhB P δ₀ (signIso ε ξ))
    simp only [LinearIsometryEquiv.norm_map] at *
    linarith
  have hs : 0 ≤ |s| := abs_nonneg s
  have hξ := norm_nonneg ξ
  calc |s| * _ ≤ |s| * (4 * Scales.mt P * (‖v‖ + ‖δ₀‖ + ‖w‖) * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (by nlinarith) hs
    _ = _ := by ring

theorem trhX_affL_norm (P : Params) (s : ℝ) (ε : Fin 7 → Bool) (δ₀ v w : E7) :
    ‖trhAffL P s ε δ₀ v w‖ ≤ 1 + 4 * Scales.mt P * |s| * (‖v‖ + ‖δ₀‖ + ‖w‖) := by
  have h1 : ‖(signIso ε).toContinuousLinearEquiv.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
  have h2 := trhX_affL_dev P s ε δ₀ v w
  have := norm_le_insert' (trhAffL P s ε δ₀ v w) (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap
  have h3 := norm_sub_norm_le (trhAffL P s ε δ₀ v w) (signIso ε).toContinuousLinearEquiv.toContinuousLinearMap
  linarith

end Approx
end EinsteinSmallDiameter
