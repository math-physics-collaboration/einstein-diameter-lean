import EinsteinSmallDiameter.Approx.AtlasModelsTransHiCor
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmoothAux1

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

theorem trh_model_IV' (P : Params) (y₀ : H) (s : ℝ) (hs : MdlScale P s) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hne : (mdlLcl P y₀ s (hiW t)).Nonempty) {R : ℝ} (hR : 2 ≤ R) :
    TrhModel P y₀ s (mdlIV P y₀ s (hiW t) hs hne) (min R (modelS t)) := by
  have hS : 2 ≤ modelS t := by
    have h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (show -(1 / 4 : ℝ) ≤ 0 by norm_num)
    unfold modelS
    linarith
  have hR' : 2 ≤ min R (modelS t) := le_min hR hS
  refine ⟨fun v hv y hy => ?_, fun g hg => hg.1⟩
  have hLcl : (mdlIV P y₀ s (hiW t) hs hne).L = ⋃ Q ∈ mdlLcl P y₀ s (hiW t), (Q : Set E7) := rfl
  have hrad : (mdlIV P y₀ s (hiW t) hs hne).rad v =
      min 1 (infDist v (⋃ Q ∈ mdlLcl P y₀ s (hiW t), (Q : Set E7)) / 2) := rfl
  rw [hrad] at hy
  have hd : 1 / min R (modelS t) ≤ infDist v (⋃ Q ∈ mdlLcl P y₀ s (hiW t), (Q : Set E7)) := by
    have := hv.2; rwa [hLcl] at this
  have hy' : dist y v < infDist v (⋃ Q ∈ mdlLcl P y₀ s (hiW t), (Q : Set E7)) / 2 :=
    (mem_ball.1 hy).trans_le (min_le_right _ _)
  have hy1 : dist y v < 1 := (mem_ball.1 hy).trans_le (min_le_left _ _)
  have hall := msm_infDist_all P y₀ s (hiW t) y
  have h1 := Metric.infDist_le_infDist_add_dist (x := v) (y := y)
    (s := ⋃ Q ∈ mdlLcl P y₀ s (hiW t), (Q : Set E7))
  have hnv : ‖v‖ ≤ modelS t := hv.1.trans (min_le_right _ _)
  have hny : ‖y‖ ≤ ‖v‖ + 1 := by
    have := norm_le_norm_add_norm_sub' y v
    rw [← dist_eq_norm] at this; linarith
  have hW : 1 ≤ hiW t - ‖y‖ := by unfold hiW; linarith
  have hq : 1 / (2 * min R (modelS t)) ≤ 1 / min R (modelS t) / 2 := by
    rw [div_div, mul_comm]
  have hq1 : 1 / (2 * min R (modelS t)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  refine le_trans ?_ hall
  rw [dist_comm v y] at h1
  refine le_min ?_ (hq1.trans hW)
  linarith
end Approx
end EinsteinSmallDiameter
