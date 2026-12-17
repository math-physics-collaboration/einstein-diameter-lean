import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesComm
import EinsteinSmallDiameter.Approx.ExtGammaExtAux3

/-!
# `dPhiExt_split` (DJ-3): helper lemmas and the proof (`dPhiExt_split_aux`)
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

theorem tube_open (P : Params) : IsOpen (tube P) :=
  isOpen_lt (continuous_norm.comp continuous_snd) continuous_const

theorem hRegChart_eq_hReg (P : Params) (Fm F : Fam) (n₀ : E3) :
    hRegChart P Fm F n₀ = fun η => ExtX4.hReg P Fm F (nxPt P n₀ η) := by
  funext η
  unfold hRegChart ExtX4.hReg
  rw [JFAux.toE6_symm_psiHat]
  rfl

theorem contDiff_nxPt (P : Params) (n₀ : E3) : ContDiff ℝ ∞ (nxPt P n₀) :=
  (contDiff_const.add (((nMulL n₀).comp (lamScale P 1)).contDiff.comp contDiff_fst)).prodMk contDiff_snd

theorem hRegChart_diff (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    DifferentiableAt ℝ (hRegChart P Fm F n₀) ξ := by
  rw [hRegChart_eq_hReg]
  have h1 : ContDiffAt ℝ ∞ (ExtX4.hReg P Fm F) (nxPt P n₀ ξ) := ExtX4.hReg_contDiffAt P h23 Fm F _ hξ
  exact ((h1.comp ξ (contDiff_nxPt P n₀).contDiffAt)).differentiableAt (by simp)

theorem sF_fun (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) :
    sF P Fm n₀ F = fun η => ∑ F' ∈ Curv.CM.S4.erase F, hRegChart P Fm F' n₀ η := by
  funext η
  exact ExtJet.sF_eq P Fm F n₀ η

theorem sF_diff (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    DifferentiableAt ℝ (sF P Fm n₀ F) ξ := by
  rw [sF_fun]
  exact DifferentiableAt.fun_sum fun F' _ => hRegChart_diff P h23 Fm F' n₀ ξ hξ

theorem fderiv_sF (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    ExtJet.ofS (fderiv ℝ (sF P Fm n₀ F) ξ) =
      ∑ F' ∈ Curv.CM.S4.erase F, ExtJet.ofS (fderiv ℝ (hRegChart P Fm F' n₀) ξ) := by
  rw [sF_fun, fderiv_fun_sum (fun F' _ => hRegChart_diff P h23 Fm F' n₀ ξ hξ)]
  ext v
  simp [ExtJet.ofS]

theorem nxFramed_phiExt_eq (P : Params) (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)) (n₀ : E3) (η : NX) :
    nxFramed P n₀ (phiExtNX P Fm Ah) η =
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (aF P Ah n₀ η) (Jp P Fm n₀ η) +
        (sF P Fm n₀ Fam.F0 η • Vp P Fm n₀ Fam.F0 η + sF P Fm n₀ Fam.F3 η • Vp P Fm n₀ Fam.F3 η +
          sF P Fm n₀ Fam.F1 η • Vp P Fm n₀ Fam.F1 η + sF P Fm n₀ Fam.F2 η • Vp P Fm n₀ Fam.F2 η) := by
  rw [ExtJet.framed_phiExt]
  have hJ : Jp P Fm n₀ η = _ := ExtJet.framed_pullJ0 P Fm n₀ η
  have h0 : Vp P Fm n₀ Fam.F0 η = _ := ExtJet.framed_pull3 P Fm n₀ 0 1 2 η
  have h3 : Vp P Fm n₀ Fam.F3 η = _ := ExtJet.framed_pull3 P Fm n₀ 0 3 4 η
  have h1 : Vp P Fm n₀ Fam.F1 η = _ := ExtJet.framed_pull3 P Fm n₀ 2 3 5 η
  have h2 : Vp P Fm n₀ Fam.F2 η = _ := ExtJet.framed_pull3 P Fm n₀ 1 4 5 η
  rw [hJ, h0, h3, h1, h2]
  rfl


theorem nxFramed_diff (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ)
    (hom : ContDiffOn ℝ ∞ om (tube P)) (ξ : NX) (hξ : ξ ∈ tube P) :
    DifferentiableAt ℝ (nxFramed P n₀ om) ξ := by
  have h := ExtJet.contDiffOn_nxFramed_inf P n₀ om (r := 3 * P.LT / 8) hom
  exact (h.contDiffAt ((tube_open P).mem_nhds hξ)).differentiableAt (by simp)

theorem nxFramed_diff_all (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ)
    (hom : ContDiff ℝ ∞ om) (ξ : NX) (hξ : ξ ∈ tube P) :
    DifferentiableAt ℝ (nxFramed P n₀ om) ξ :=
  nxFramed_diff P n₀ om hom.contDiffOn ξ hξ

theorem Jp_diff (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    DifferentiableAt ℝ (Jp P Fm n₀) ξ :=
  nxFramed_diff_all P n₀ _ (ExtX4.contDiff_nxPullB P Fm _ (ExtX4.contDiff_baseJ0 P)) ξ hξ

theorem Vp_diff (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) (hξ : ξ ∈ tube P) :
    DifferentiableAt ℝ (Vp P Fm n₀ F) ξ := by
  have : ContDiff ℝ ∞ (fun w : E6 => baseV P F (toE6.symm w)) := by
    cases F
    · exact ExtX4.contDiff_baseE3 P 0 1 2
    · exact ExtX4.contDiff_baseE3 P 0 3 4
    · exact ExtX4.contDiff_baseE3 P 2 3 5
    · exact ExtX4.contDiff_baseE3 P 1 4 5
  exact nxFramed_diff_all P n₀ _ (ExtX4.contDiff_nxPullB P Fm _ this) ξ hξ

theorem ofSAh_smooth (P : Params) (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube P)) :
    ContDiffOn ℝ ∞ (fun q => ExtJet.ofS (Ah q)) (tube P) :=
  ExtX4.contDiff_ofSub1.comp_contDiffOn hsm

theorem aF_eq (P : Params) (Ah : NX → (NX →L[ℝ] ℝ)) (n₀ : E3) :
    aF P Ah n₀ = nxFramed P n₀ (fun q => ExtJet.ofS (Ah q)) - nxFramed P n₀ (thetaLinNX P) := by
  funext η
  unfold aF nxFramed
  simp only [Pi.sub_apply]
  rfl

theorem extDeriv_aF (P : Params) (Fm : Fam) (a b : ℝ) (Ah : NX → (NX →L[ℝ] ℝ))
    (hsm : ContDiffOn ℝ ∞ Ah (tube P))
    (hdA : ∀ p ∈ tube P, (extDeriv (fun q => ExtJet.ofS (Ah q)) p : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG P Fm a b p)
    (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    (extDeriv (aF P Ah n₀) ξ : NX [⋀^Fin 2]→L[ℝ] ℝ) =
      form2 P Fm n₀ (fun i j η => frameCoef P Fm a b i j (psiHat P Fm n₀ η)) ξ - dTh P n₀ ξ := by
  have hpt : nxPt P n₀ ξ ∈ tube P := hξ
  have hd1 := nxFramed_diff P n₀ _ (ofSAh_smooth P Ah hsm) ξ hξ
  have hd2 := nxFramed_diff_all P n₀ _ (ExtX4.contDiff_thetaLinNX P) ξ hξ
  rw [aF_eq, TauCeti.extDeriv_sub hd1 hd2]
  have hA : DifferentiableAt ℝ (fun q => ExtJet.ofS (Ah q)) (nxPt P n₀ ξ) :=
    ((ofSAh_smooth P Ah hsm).contDiffAt ((tube_open P).mem_nhds hpt)).differentiableAt (by simp)
  have e1 := nxFramed_extDeriv P n₀ (fun q => ExtJet.ofS (Ah q)) ξ hA
  have e2 : (nxFramed P n₀ (fun q => extDeriv (fun q => ExtJet.ofS (Ah q)) q) ξ : NX [⋀^Fin 2]→L[ℝ] ℝ) =
      nxFramed P n₀ (gaugeG P Fm a b) ξ := by
    unfold nxFramed
    exact congrArg (fun T : NX [⋀^Fin 2]→L[ℝ] ℝ => T.compContinuousLinearMap (nxFrameL P n₀)) (hdA _ hpt)
  unfold dTh
  rw [← e1, e2, nxFramed_gaugeG_expand]
  rfl


theorem nxFramed_cd (P : Params) (n₀ : E3) {k : ℕ} (om : NX → NX [⋀^Fin k]→L[ℝ] ℝ)
    (hom : ContDiffOn ℝ ∞ om (tube P)) (ξ : NX) (hξ : ξ ∈ tube P) :
    ContDiffAt ℝ ∞ (nxFramed P n₀ om) ξ :=
  (ExtJet.contDiffOn_nxFramed_inf P n₀ om (r := 3 * P.LT / 8) hom).contDiffAt ((tube_open P).mem_nhds hξ)

theorem Jp_cd (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    ContDiffAt ℝ ∞ (Jp P Fm n₀) ξ :=
  nxFramed_cd P n₀ _ (ExtX4.contDiff_nxPullB P Fm _ (ExtX4.contDiff_baseJ0 P)).contDiffOn ξ hξ

theorem Vp_cd (P : Params) (Fm : Fam) (n₀ : E3) (F : Fam) (ξ : NX) (hξ : ξ ∈ tube P) :
    ContDiffAt ℝ ∞ (Vp P Fm n₀ F) ξ := by
  have : ContDiff ℝ ∞ (fun w : E6 => baseV P F (toE6.symm w)) := by
    cases F
    · exact ExtX4.contDiff_baseE3 P 0 1 2
    · exact ExtX4.contDiff_baseE3 P 0 3 4
    · exact ExtX4.contDiff_baseE3 P 2 3 5
    · exact ExtX4.contDiff_baseE3 P 1 4 5
  exact nxFramed_cd P n₀ _ (ExtX4.contDiff_nxPullB P Fm _ this).contDiffOn ξ hξ

theorem aF_cd (P : Params) (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube P)) (n₀ : E3) (ξ : NX)
    (hξ : ξ ∈ tube P) : ContDiffAt ℝ ∞ (aF P Ah n₀) ξ := by
  rw [aF_eq]
  exact (nxFramed_cd P n₀ _ (ofSAh_smooth P Ah hsm) ξ hξ).sub
    (nxFramed_cd P n₀ _ (ExtX4.contDiff_thetaLinNX P).contDiffOn ξ hξ)

theorem sF_cd (P : Params) (h23 : P.L2 = P.L3) (Fm F : Fam) (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    ContDiffAt ℝ ∞ (sF P Fm n₀ F) ξ := by
  rw [sF_fun]
  refine ContDiffAt.sum fun F' _ => ?_
  rw [hRegChart_eq_hReg]
  have h1 : ContDiffAt ℝ ∞ (ExtX4.hReg P Fm F') (nxPt P n₀ ξ) := ExtX4.hReg_contDiffAt P h23 Fm F' _ hξ
  exact h1.comp ξ (contDiff_nxPt P n₀).contDiffAt

theorem dPhiExt_split_aux (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (Fm : Fam) (a b : ℝ) (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube P))
    (hdA : ∀ p ∈ tube P, (extDeriv (fun q => ExtJet.ofS (Ah q)) p : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG P Fm a b p)
    (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    (nxFramed P n₀ (fun q => extDeriv (phiExtNX P Fm Ah) q) ξ : NX [⋀^Fin 4]→L[ℝ] ℝ) =
      mainD P Fm a b n₀ ξ + crudeD P Fm Ah n₀ ξ := by
  have hpt : nxPt P n₀ ξ ∈ tube P := hξ
  have hphi : DifferentiableAt ℝ (phiExtNX P Fm Ah) (nxPt P n₀ ξ) :=
    ((ExtX4.phiExt_smooth_X4 P h23 Fm Ah hsm).contDiffAt ((tube_open P).mem_nhds hpt)).differentiableAt (by simp)
  rw [nxFramed_extDeriv P n₀ _ ξ hphi]
  have hfun : nxFramed P n₀ (phiExtNX P Fm Ah) = fun η =>
      ContinuousAlternatingMap.wedge (k := 1) (l := 2) (aF P Ah n₀ η) (Jp P Fm n₀ η) +
        (sF P Fm n₀ Fam.F0 η • Vp P Fm n₀ Fam.F0 η + sF P Fm n₀ Fam.F3 η • Vp P Fm n₀ Fam.F3 η +
          sF P Fm n₀ Fam.F1 η • Vp P Fm n₀ Fam.F1 η + sF P Fm n₀ Fam.F2 η • Vp P Fm n₀ Fam.F2 η) :=
    funext (nxFramed_phiExt_eq P Fm Ah n₀)
  rw [hfun]
  have hW : DifferentiableAt ℝ (fun η => ContinuousAlternatingMap.wedge (k := 1) (l := 2) (aF P Ah n₀ η) (Jp P Fm n₀ η)) ξ :=
    (ExtX4.contDiffAt_wedgeG (aF_cd P Ah hsm n₀ ξ hξ) (Jp_cd P Fm n₀ ξ hξ)).differentiableAt (by simp)
  have hS : ∀ F, DifferentiableAt ℝ (fun η => sF P Fm n₀ F η • Vp P Fm n₀ F η) ξ := fun F =>
    ((sF_cd P h23 Fm F n₀ ξ hξ).smul (Vp_cd P Fm n₀ F ξ hξ)).differentiableAt (by simp)
  have hsum : DifferentiableAt ℝ (fun η => sF P Fm n₀ Fam.F0 η • Vp P Fm n₀ Fam.F0 η + sF P Fm n₀ Fam.F3 η • Vp P Fm n₀ Fam.F3 η +
          sF P Fm n₀ Fam.F1 η • Vp P Fm n₀ Fam.F1 η + sF P Fm n₀ Fam.F2 η • Vp P Fm n₀ Fam.F2 η) ξ :=
    (((hS _).add (hS _)).add (hS _)).add (hS _)
  have e4 : extDeriv (fun η => sF P Fm n₀ Fam.F0 η • Vp P Fm n₀ Fam.F0 η + sF P Fm n₀ Fam.F3 η • Vp P Fm n₀ Fam.F3 η +
          sF P Fm n₀ Fam.F1 η • Vp P Fm n₀ Fam.F1 η + sF P Fm n₀ Fam.F2 η • Vp P Fm n₀ Fam.F2 η) ξ =
      extDeriv (fun η => sF P Fm n₀ Fam.F0 η • Vp P Fm n₀ Fam.F0 η) ξ +
      extDeriv (fun η => sF P Fm n₀ Fam.F3 η • Vp P Fm n₀ Fam.F3 η) ξ +
      extDeriv (fun η => sF P Fm n₀ Fam.F1 η • Vp P Fm n₀ Fam.F1 η) ξ +
      extDeriv (fun η => sF P Fm n₀ Fam.F2 η • Vp P Fm n₀ Fam.F2 η) ξ := by
    have := extDeriv_add (𝕜 := ℝ) (x := ξ) ((hS Fam.F0).add (hS Fam.F3) |>.add (hS Fam.F1)) (hS Fam.F2)
    have h2 := extDeriv_add (𝕜 := ℝ) (x := ξ) ((hS Fam.F0).add (hS Fam.F3)) (hS Fam.F1)
    have h3 := extDeriv_add (𝕜 := ℝ) (x := ξ) (hS Fam.F0) (hS Fam.F3)
    exact this.trans (by rw [h2, h3])
  rw [extDeriv_fun_add hW hsum, e4]
  rw [extDeriv_wedge12 _ _ ξ ((aF_cd P Ah hsm n₀ ξ hξ).differentiableAt (by simp)) ((Jp_cd P Fm n₀ ξ hξ).differentiableAt (by simp))]
  rw [extDeriv_smul3 _ _ ξ ((sF_cd P h23 Fm _ n₀ ξ hξ).differentiableAt (by simp)) ((Vp_cd P Fm n₀ _ ξ hξ).differentiableAt (by simp)),
    extDeriv_smul3 _ _ ξ ((sF_cd P h23 Fm _ n₀ ξ hξ).differentiableAt (by simp)) ((Vp_cd P Fm n₀ _ ξ hξ).differentiableAt (by simp)),
    extDeriv_smul3 _ _ ξ ((sF_cd P h23 Fm _ n₀ ξ hξ).differentiableAt (by simp)) ((Vp_cd P Fm n₀ _ ξ hξ).differentiableAt (by simp)),
    extDeriv_smul3 _ _ ξ ((sF_cd P h23 Fm _ n₀ ξ hξ).differentiableAt (by simp)) ((Vp_cd P Fm n₀ _ ξ hξ).differentiableAt (by simp))]
  rw [extDeriv_aF P Fm a b Ah hsm hdA n₀ ξ hξ]
  have hs : ∀ F, ∑ F' ∈ Curv.CM.S4.erase F, ExtJet.ofS (fderiv ℝ (hRegChart P Fm F' n₀) ξ) =
      ExtJet.ofS (fderiv ℝ (sF P Fm n₀ F) ξ) := fun F => (fderiv_sF P h23 Fm F n₀ ξ hξ).symm
  unfold mainD crudeD
  simp only [hs]
  simp [Curv.CM.S4, Finset.sum_insert]
  abel

end DJet
end Approx
end EinsteinSmallDiameter
