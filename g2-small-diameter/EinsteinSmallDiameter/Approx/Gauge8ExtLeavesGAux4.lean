import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux3
import EinsteinSmallDiameter.Approx.ExtGammaCoreAux3

/-!
# `exists_gaugeExt`: helper file 4: oddness and stabiliser invariance of `gaugeG` (lemmas NG4, NG5)
Instances of `ngC_invariance`: `T = nxSigma` with the reflection `σ̂ = Φ σ Φ⁻¹` (`w = -1`), and `T = coreActNX g` with
`h = Φ g Φ⁻¹ ∈ Π` (`w = 1`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

theorem ngD_sigma_fderiv (p : NX) : fderiv ℝ nxSigma p = npd6Sg := by
  have : nxSigma = fun q : NX => npd6Sg q := rfl
  rw [this]; exact npd6Sg.fderiv

theorem ngD_odd (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (p : NX) (hp : ‖p.2‖ < 3 * I.P.LT / 8) :
    (gaugeG I.P Fm a b (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = -gaugeG I.P Fm a b p := by
  obtain ⟨g, hw, hg⟩ := npd6_reflection I.P Fm
  have hT : ContDiff ℝ ∞ nxSigma := contDiff_fst.prodMk contDiff_snd.neg
  have := ngC_invariance I h23 Fm a b hab nxSigma g (-1) (by rw [hw]; simp) hT
    (fun q => (hg q.1 q.2).symm) (fun q => by simp [nxSigma])
    (fun q u v => by
      rw [ngD_sigma_fderiv, npd6Sg_apply, npd6Sg_apply]
      have := npd6_solid_neg q u v
      unfold solidAngleT
      simp only [nxSigma]
      rw [this]; ring) p hp
  refine this.trans ?_
  ext v
  simp

theorem ngD_coreAct_eq (g : coreGroup) : coreActNX g = nph2T g.1 := by
  obtain ⟨h4, h5, h6⟩ := X3b.core_signs g
  funext p
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;>
    simp [coreActNX, nph2T, nph2S_apply, xtOf, xOfXt, Matrix.mulVec, dotProduct, Fin.sum_univ_three, X3b.rho_val,
      rhoMat] <;> ring

theorem ngD_equiv (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (g : coreGroup) (p : NX) (hp : ‖p.2‖ < 3 * I.P.LT / 8) :
    (gaugeG I.P Fm a b (coreActNX g p)).compContinuousLinearMap (fderiv ℝ (coreActNX g) p) =
      gaugeG I.P Fm a b p := by
  rw [ngD_coreAct_eq]
  have hhPi : Phi Fm * g.1 * (Phi Fm)⁻¹ ∈ Pi := nph2_phiConj_mem_Pi g.2.1 Fm
  set h : Pihat := ⟨Phi Fm * g.1 * (Phi Fm)⁻¹, nearPlane_phiConj_mem (Nil.Pi_le_Pihat g.2.1) Fm⟩ with hh
  have hw : ((wPihat h : ℤ) : ℝ) = 1 := by
    have : wPihat h = 1 := by simp [wPihat, hh, hhPi]
    rw [this]; simp
  have := ngC_invariance I h23 Fm a b hab (nph2T g.1) h 1 hw (nph2T_contDiff g.2)
    (fun q => nph2_chartF_T I.P Fm g.2 h.1 rfl q)
    (fun q => nph2S_norm g.2.1 q.2)
    (fun q u v => by
      rw [nph2T_fderiv_apply g.2, nph2T_fderiv_apply g.2]
      unfold solidAngleT
      simp only [nph2T]
      rw [nph2S_dotcross g.2.1, nph2S_norm g.2.1]
      ring) p hp
  simpa using this

end GaugeExtX
end Approx
end EinsteinSmallDiameter
