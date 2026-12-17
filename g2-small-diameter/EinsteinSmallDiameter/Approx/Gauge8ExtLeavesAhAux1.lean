import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8Odd
open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

theorem ahE_symm_apply (α : NX [⋀^Fin 1]→L[ℝ] ℝ) (w : NX) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm α w = α ![w] := by
  have h := (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).apply_symm_apply α
  have h2 := congrArg (fun β : NX [⋀^Fin 1]→L[ℝ] ℝ => β ![w]) h
  simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply] at h2
  simpa using h2

theorem ahE_symm_comp (α : NX [⋀^Fin 1]→L[ℝ] ℝ) (L : NX →L[ℝ] NX) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm α ∘L L =
      (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm (α.compContinuousLinearMap L) := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp only [ContinuousLinearMap.comp_apply, ahE_symm_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  congr 1
  funext i; fin_cases i; rfl

theorem ahE_symm_neg (α : NX [⋀^Fin 1]→L[ℝ] ℝ) :
    (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm (-α) =
      -(ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm α := by
  refine ContinuousLinearMap.ext fun w => ?_
  simp [ahE_symm_apply]

theorem ahE_apply_symm (α : NX →L[ℝ] ℝ) (w : NX) :
    ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) α ![w] = α w := by
  simp

theorem ahE_integral_apply (J : ℝ → NX [⋀^Fin 1]→L[ℝ] ℝ)
    (hJ : IntervalIntegrable J MeasureTheory.volume 0 1) (w : NX) :
    (∫ s in (0:ℝ)..1, J s) ![w] = ∫ s in (0:ℝ)..1, J s ![w] := by
  let ev : (NX [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ w).comp
      ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := NX) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap)
  have hev : ∀ α, ev α = α ![w] := fun α => by
    simp only [ev, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    exact ahE_symm_apply α w
  have := ev.intervalIntegral_comp_comm hJ
  simp only [hev] at this
  exact this.symm


theorem gaugeAh_of_mem (P : Params) (Fm : Fam) (a b : ℝ) (p : NX) (hp : ‖p.2‖ < 3 * P.LT / 8) :
    gaugeAh P Fm a b p =
      (ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1)).symm (endRadialK (gaugeG P Fm a b) p) := by
  unfold gaugeAh; rw [if_pos hp]

theorem gaugeAh_of_not_mem (P : Params) (Fm : Fam) (a b : ℝ) (p : NX) (hp : ¬ ‖p.2‖ < 3 * P.LT / 8) :
    gaugeAh P Fm a b p = 0 := by
  unfold gaugeAh; rw [if_neg hp]

theorem gaugeAh_smooth_aux (P : Params) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    ContDiffOn ℝ ∞ (gaugeAh P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
  have hK := endRadialK_contDiffOn_X3 (gaugeG P Fm a b) (3 * P.LT / 8) hG
  have hs := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := NX) (F := ℝ) (0 : Fin 1)).symm.contDiff
    (n := ∞)
  refine (hs.comp_contDiffOn hK).congr ?_
  intro p hp
  exact gaugeAh_of_mem P Fm a b p hp

theorem gaugeAh_odd_aux (P : Params) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hodd : ∀ p : NX, ‖p.2‖ < 3 * P.LT / 8 →
      (gaugeG P Fm a b (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = -gaugeG P Fm a b p) :
    ∀ p : NX, (gaugeAh P Fm a b (nxSigma p)).comp (fderiv ℝ nxSigma p) = -gaugeAh P Fm a b p := by
  intro p
  have hn : ‖(nxSigma p).2‖ = ‖p.2‖ := by simp [nxSigma]
  by_cases hp : ‖p.2‖ < 3 * P.LT / 8
  · have hσ : ‖(nxSigma p).2‖ < 3 * P.LT / 8 := by rw [hn]; exact hp
    have key := endRadialK_equivar_X5 (gaugeG P Fm a b) nxSigma id (-ContinuousLinearMap.id ℝ E3)
      (fun q => by simp [nxSigma]) (fun X => by simp) differentiable_id (3 * P.LT / 8) hG.continuousOn (-1)
      (fun q hq => by rw [hodd q hq]; ext v; simp) p hp
    rw [gaugeAh_of_mem P Fm a b _ hσ, gaugeAh_of_mem P Fm a b _ hp, ahE_symm_comp, key]
    rw [show ((-1 : ℝ) • endRadialK (gaugeG P Fm a b) p) = -endRadialK (gaugeG P Fm a b) p from by ext v; simp]
    exact ahE_symm_neg _
  · have hσ : ¬ ‖(nxSigma p).2‖ < 3 * P.LT / 8 := by rw [hn]; exact hp
    rw [gaugeAh_of_not_mem P Fm a b _ hσ, gaugeAh_of_not_mem P Fm a b _ hp]
    simp

theorem gaugeAh_eqA_aux (I : ConstructionInput) (hF : HasPaperCurvature I) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG I.P Fm a b) {p : NX | ‖p.2‖ < 3 * I.P.LT / 8})
    (hdA : ∀ p : NX, 0 < ‖p.2‖ → ‖p.2‖ < I.P.r1 → ∀ u v : NX,
      gaugeG I.P Fm a b p ![u, v] = fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u) :
    ∀ p : NX, ‖p.2‖ < I.P.r1 → gaugeAh I.P Fm a b p = I.N.A Fm p := by
  intro p hp
  have hr : I.P.r1 < 3 * I.P.LT / 8 := by
    have := I.P.r1_le; have := I.P.LT_pos; linarith
  have hp' : ‖p.2‖ < 3 * I.P.LT / 8 := hp.trans hr
  have hint := K_integrable_X1 (gaugeG I.P Fm a b) (3 * I.P.LT / 8) hG.continuousOn p hp'
  refine ContinuousLinearMap.ext fun w => ?_
  rw [gaugeAh_of_mem I.P Fm a b p hp', ahE_symm_apply]
  unfold endRadialK
  rw [ahE_integral_apply _ hint w]
  obtain ⟨n, X⟩ := p
  rw [show (n, X) = (n, X) from rfl, Gauge8.gauge8_K_constructed hF Fm n X hp w]
  by_cases hX : X = 0
  · subst hX
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [ContinuousAlternatingMap.map_coord_zero _ (0 : Fin 2) (by simp)]
    rw [show ((0 : E3), (0 : E3)) = (0 : NX) from rfl]
    simp
  · refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hnorm : ‖s • X‖ = s * ‖X‖ := by rw [norm_smul, Real.norm_of_nonneg hs.1.le]
    have h0 : 0 < ‖(n, s • X).2‖ := by
      show 0 < ‖s • X‖
      rw [hnorm]; exact mul_pos hs.1 (norm_pos_iff.2 hX)
    have h1 : ‖(n, s • X).2‖ < I.P.r1 := by
      show ‖s • X‖ < I.P.r1
      rw [hnorm]
      nlinarith [norm_nonneg X, hs.2]
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    have := hdA (n, s • X) h0 h1 (0, X) (w.1, s • w.2)
    rw [← this]
    congr 1
    funext i; fin_cases i <;> rfl

end GaugeExtX
end Approx
end EinsteinSmallDiameter
