import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCurvAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesG
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2

/-!
# D2: `dAh = gaugeG` on the wide tube (proof; `ExtGammaDJetLeavesCurv.dAh_eq_gaugeG` cites it)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX AHEndModel

theorem ofS_smooth' {U : Set NX} {Ah : NX → (NX →L[ℝ] ℝ)} (h : ContDiffOn ℝ ∞ Ah U) :
    ContDiffOn ℝ ∞ (fun q => ExtJet.ofS (Ah q)) U := by
  have := (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1) :
      (NX →L[ℝ] ℝ) ≃ₗᵢ[ℝ] (NX [⋀^Fin 1]→L[ℝ] ℝ)).toContinuousLinearEquiv.contDiff.comp_contDiffOn h
  exact this

theorem dAh_eq_gaugeG_off (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube I.P))
    (hcurv : ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      extDeriv (endAform I.P Ah) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W => endTheta w'.2) w) :
    ∀ p ∈ tube I.P, 0 < ‖p.2‖ →
      (extDeriv (fun q => ExtJet.ofS (Ah q)) p : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG I.P Fm a b p := by
  intro p hp hp0
  obtain ⟨z, hz, hz0, hzn⟩ := exists_Xt_preimage I.P p.2 hp0
  set w : W := (p.1, z) with hw
  have hwp : endXmap I.P w = p := by
    show (p.1, I.P.gs • Xt z) = p
    rw [hz]
  have hlt : I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 := by
    show I.P.gs * sqNorm z < _
    rw [hzn]; exact hp
  have hf : ContDiffOn ℝ 2 (fun q => ExtJet.ofS (Ah q)) {q : NX | ‖q.2‖ < 3 * I.P.LT / 8} :=
    (ofS_smooth' hsm).of_le (by simp)
  have h1 := hcurv w hz0 hlt
  rw [← gaugeG_curv I h23 Fm a b hab w hz0 hlt] at h1
  have e1 : endAform I.P Ah = basicPull I.P (fun q => ExtJet.ofS (Ah q)) :=
    funext (endAform_eq_basicPull_aux I.P Ah)
  rw [e1, basicPull_extDeriv_X1 I.P _ w _ hf hlt] at h1
  unfold basicPull at h1
  rw [hwp] at h1
  exact pull_inj (fderiv_endXmap_surj I.P w hz0) h1

theorem dAh_eq_gaugeG_main (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube I.P))
    (hcurv : ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      extDeriv (endAform I.P Ah) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W => endTheta w'.2) w) :
    ∀ p ∈ tube I.P, (extDeriv (fun q => ExtJet.ofS (Ah q)) p : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG I.P Fm a b p := by
  intro p hp
  by_cases hp0 : 0 < ‖p.2‖
  · exact dAh_eq_gaugeG_off I h23 Fm a b hab Ah hsm hcurv p hp hp0
  have hp2 : p.2 = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 hp0) (norm_nonneg _))
  have hopen : IsOpen (tube I.P) := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hLT := I.P.LT_pos
  set f : NX → NX [⋀^Fin 1]→L[ℝ] ℝ := fun q => ExtJet.ofS (Ah q) with hfdef
  have hf : ContDiffOn ℝ ∞ f (tube I.P) :=
    ofS_smooth' hsm
  have hfa : ContDiffAt ℝ ∞ f p := hf.contDiffAt (hopen.mem_nhds hp)
  have hcd : ContinuousAt (fun q => (extDeriv f q : NX [⋀^Fin 2]→L[ℝ] ℝ)) p := by
    have e : (fun q => (extDeriv f q : NX [⋀^Fin 2]→L[ℝ] ℝ)) =
        fun q => (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ NX ℝ) (fderiv ℝ f q) := rfl
    rw [e]
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ NX ℝ).continuous.continuousAt.comp
      ((hfa.fderiv_right (m := 1) (by simp)).continuousAt)
  have hgc : ContinuousAt (gaugeG I.P Fm a b) p :=
    ((gaugeG_smooth I.P h23 Fm a b).continuousOn).continuousAt (hopen.mem_nhds hp)
  set e0 : E3 := EuclideanSpace.single 0 (1 : ℝ) with he0
  have he : ‖e0‖ = 1 := by simp [he0]
  let c : ℝ → NX := fun t => (p.1, t • e0)
  have hcc : Filter.Tendsto c (nhdsWithin 0 {0}ᶜ) (nhds p) := by
    have : Filter.Tendsto c (nhds 0) (nhds p) := by
      have hct : Continuous c := continuous_const.prodMk (continuous_id.smul continuous_const)
      have h := hct.tendsto 0
      have e : c 0 = p := Prod.ext (by simp [c]) (by simp [c, hp2])
      rwa [e] at h
    exact this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      (extDeriv f (c t) : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG I.P Fm a b (c t) := by
    have hsmall : ∀ᶠ t in nhds (0 : ℝ), |t| < 3 * I.P.LT / 8 :=
      (continuous_abs.tendsto 0).eventually (gt_mem_nhds (by simpa using by positivity))
    filter_upwards [nhdsWithin_le_nhds hsmall, self_mem_nhdsWithin] with t ht ht0
    have hn : ‖(c t).2‖ = |t| := by simp [c, norm_smul, he]
    exact dAh_eq_gaugeG_off I h23 Fm a b hab Ah hsm hcurv (c t) (by show ‖(c t).2‖ < _; rw [hn]; exact ht)
      (by rw [hn]; exact abs_pos.2 ht0)
  have l1 := (hcd.tendsto.comp hcc)
  have l2 := (hgc.tendsto.comp hcc)
  have l1' := l1.congr' hev
  exact tendsto_nhds_unique l1' l2

end DJet
end Approx
end EinsteinSmallDiameter
