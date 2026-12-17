import EinsteinSmallDiameter.Approx.Gauge8ExtDefs

/-!
# `exists_gaugeExt`: helper file 1: smoothness and closedness of `gaugeG` (lemmas NG1, NG3)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

/-- `gaugeG` is the pull-back by the chart `npd6C` of the form `GlocP - omegaAB`. -/
theorem ngA_gaugeG_eq (P : Params) (Fm : Fam) (a b : ℝ) :
    gaugeG P Fm a b = fun p : NX =>
      ((fun z : E6 => Curv.CM.GlocP P (BulkTorsion.basePlane Fm) z - omegaAB P a b) (npd6C P Fm p)).compContinuousLinearMap
        (fderiv ℝ (npd6C P Fm) p) := rfl

theorem ngA_nu2 (P : Params) (Fm : Fam) (p : NX) (hp : ‖p.2‖ < 3 * P.LT / 8) :
    Curv.CM.nu2P P (BulkTorsion.basePlane Fm) (npd6C P Fm p) < (3 * P.LT / 8) ^ 2 := by
  rw [BulkTorsion.nu2P_chart]
  have h0 := norm_nonneg p.2
  nlinarith

theorem ngA_smoothAt (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (a b : ℝ) (p : NX)
    (hp : ‖p.2‖ < 3 * P.LT / 8) : ContDiffAt ℝ ∞ (gaugeG P Fm a b) p := by
  have hC := npd6_contDiff_chartE6 P Fm
  have hdC : ContDiff ℝ ∞ (fderiv ℝ (npd6C P Fm)) := hC.fderiv_right (by simp)
  have hG : ContDiffAt ℝ ∞ (fun z : E6 => Curv.CM.GlocP P (BulkTorsion.basePlane Fm) z - omegaAB P a b)
      (npd6C P Fm p) :=
    (Curv.CM.contDiffAt_GlocP P h23 _ _ (ngA_nu2 P Fm p hp)).sub contDiffAt_const
  have h := (((ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM (𝕜 := ℝ) (E := E3 × E3) (F := E6)
    (G := ℝ) (ι := Fin 2) ∞).comp hdC).contDiffAt).clm_apply (hG.comp p hC.contDiffAt)
  exact h

theorem ngA_closed (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (Fm : Fam) (a b : ℝ) (p : NX) (hp : ‖p.2‖ < 3 * P.LT / 8) :
    extDeriv (gaugeG P Fm a b) p = 0 := by
  have hC := npd6_contDiff_chartE6 P Fm
  have hnu := ngA_nu2 P Fm p hp
  have hGd : DifferentiableAt ℝ (Curv.CM.GlocP P (BulkTorsion.basePlane Fm)) (npd6C P Fm p) :=
    (Curv.CM.contDiffAt_GlocP P h23 _ _ hnu).differentiableAt (by simp)
  have hω : DifferentiableAt ℝ (fun z : E6 => Curv.CM.GlocP P (BulkTorsion.basePlane Fm) z - omegaAB P a b)
      (npd6C P Fm p) := hGd.sub (differentiableAt_const _)
  rw [ngA_gaugeG_eq]
  rw [extDeriv_pullback (r := ∞) hω hC.contDiffAt (by simp [minSmoothness_of_isRCLikeNormedField])]
  have h := TauCeti.extDeriv_sub (ω₁ := Curv.CM.GlocP P (BulkTorsion.basePlane Fm))
    (ω₂ := fun _ : E6 => omegaAB P a b) hGd (differentiableAt_const _)
  have h0 := Curv.CM.extDeriv_GlocP P h23 hgs (BulkTorsion.basePlane Fm) (npd6C P Fm p) hnu
  have h1 : extDeriv (fun _ : E6 => omegaAB P a b) (npd6C P Fm p) = 0 := by
    rw [ContinuousAlternatingMap.extDeriv_const]; rfl
  have h2 : extDeriv (fun z : E6 => Curv.CM.GlocP P (BulkTorsion.basePlane Fm) z - omegaAB P a b) (npd6C P Fm p) = 0 := by
    have := h
    rw [h0, h1, sub_zero] at this
    exact this
  rw [h2]
  ext v
  simp

end GaugeExtX
end Approx
end EinsteinSmallDiameter
