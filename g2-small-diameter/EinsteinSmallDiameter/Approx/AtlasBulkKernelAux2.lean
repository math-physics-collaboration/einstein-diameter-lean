import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux1
import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux5
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux9

/-!
# Bulk kernel clause, auxiliary 2: the reading of `dθ̃` in a bulk chart

For a chart `Φ` of the bulk cover whose base is `abxBase P s u` on an open set `U`:
`Φ^*(dθ̃)_x = (abxLam P s x)^* FF(abxBase P s u x)` (`FF` the frame components of the curvature `F`; `abxLam` the
affine coframe `v ↦ (0, abxE …)`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `Λ^*(frameExp ω)` read off on a pair of vectors: only the coordinates `1..6` of `Λ` enter. -/
theorem abk_pull_frameExp (P : Params) (y : H) (om : E6 [⋀^Fin 2]→L[ℝ] ℝ) (L : E7 →L[ℝ] E7) (ξ ζ : E7) :
    pullAlt L (frameExp P y om) ![ξ, ζ] = ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
      om ![frameVec P y a, frameVec P y b] *
        (E7.coord a.succ (L ξ) * E7.coord b.succ (L ζ) - E7.coord a.succ (L ζ) * E7.coord b.succ (L ξ)) else 0 := by
  unfold frameExp
  rw [pullAlt_apply]
  simp only [ContinuousAlternatingMap.sum_apply]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  split_ifs
  · simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, bt_e2s_ev]
    simp
  · rfl

/-- **Reading of `dθ̃` in a bulk chart.** -/
theorem abk_G_identity (I : ConstructionInput) (Φ : E7 → BulkCover I.D) {U : Set E7} (hU : IsOpen U)
    (hΦ : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φ p) (s : ℝ) (u : E6)
    (hG : ∀ p ∈ U, toE6 (bulkProj I.D (Φ p)) = abxBase I.P s u p) {x : E7} (hx : x ∈ U) :
    chartReading Φ (TauCeti.mextDeriv (thetaCover I.D).val) x =
      pullAlt (abxLam I.P s x) (FF I (abxBase I.P s u x)) := by
  ext v
  have hv : v = ![v 0, v 1] := by ext i; fin_cases i <;> rfl
  rw [hv]
  have hy : bulkProj I.D (Φ x) = toE6.symm (abxBase I.P s u x) := by rw [← hG x hx]; simp
  have hFF : FF I (abxBase I.P s u x) =
      frameExp I.P (bulkProj I.D (Φ x)) (Fval I (bulkProj I.D (Φ x))) := by
    rw [FF_eq, hG x hx]
  rw [hFF, abk_pull_frameExp]
  have hd := (abx_base_hasFDerivAt I.P s u x).1
  set L : E7 →L[ℝ] E7 := show E7 →L[ℝ] E7 from mfderiv 𝓘₇ 𝓘₇ Φ x with hL
  have hpr : ∀ ξ : E7, projD I (Φ x) (L ξ) = fderiv ℝ (abxBase I.P s u) x ξ := fun ξ =>
    abx_projD_chart I Φ hΦ hU _ hG hx hd ξ
  have e1 : chartReading Φ (TauCeti.mextDeriv (thetaCover I.D).val) x ![v 0, v 1] =
      (atPoint (TauCeti.mextDeriv (thetaCover I.D).val) (Φ x) : Alt 2) ![L (v 0), L (v 1)] := by
    have h0 : chartReading Φ (TauCeti.mextDeriv (thetaCover I.D).val) x =
        ContinuousAlternatingMap.compContinuousLinearMap
          (atPoint (TauCeti.mextDeriv (thetaCover I.D).val) (Φ x) : Alt 2) L := rfl
    rw [h0, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i; fin_cases i <;> rfl
  rw [e1, bt_dtheta, bt_pull_frameExp]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hpr, hy]
  rw [abx_base_Fpull]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  split_ifs
  · rw [abxLam_coord, abxLam_coord, abxLam_coord, abxLam_coord]
  · rfl

end Approx
end EinsteinSmallDiameter
