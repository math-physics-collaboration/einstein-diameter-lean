import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5e
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAlg

/-!
# `arrN_theta`, part f: the curvature near the base plane in the frame-normalised chart

`n5_FF_psiHat`: on the punctured wide tube `0 < |X| < 3L_T/8` (and `rmin > R`),
`FF(Ψ̂ ξ) = Σ_{a<b} (frameCoef_{ab}(Ψ̂ ξ) − 2 g_s Ω(ξ.2)) e^{a+1,b+1}` with `Ω = n5Mono a b (ξ.2)` the solid-angle form
evaluated on the `X`-parts of the dual frame `vD` (`ngB_formula`, `coframe_dual`, `fderiv_psiHat`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Construction.PrequantumCert Existence Nil Curv RminLip BulkTorsion ChartNorm EndDefs GaugeExtX
open GaugeExtX.JFAux GaugeExtX.CoefAux2a

/-- The dual frame `vD` is mapped by `DΨ̂` to the frame of `H`. -/
theorem n5_dpsi_vD (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (b : Fin 6) :
    fderiv ℝ (psiHat P Fm n₀) ξ (DJet.vD P Fm ξ b) = frameVec P (toE6.symm (psiHat P Fm n₀ ξ)) b := by
  set y := toE6.symm (psiHat P Fm n₀ ξ)
  rw [abx_vec_frame P y (fderiv ℝ (psiHat P Fm n₀) ξ (DJet.vD P Fm ξ b))]
  have h : ∀ a, eLin P y a (fderiv ℝ (psiHat P Fm n₀) ξ (DJet.vD P Fm ξ b)) = if a = b then 1 else 0 := by
    intro a
    have := (DJet.coframe_dual P Fm n₀ ξ).1 a b
    unfold chartCoframe at this
    exact this
  simp only [h, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The solid-angle coefficient of the monopole in the frame `vD`, as a function of the transverse variable `X`. -/
noncomputable def n5Mono (P : Params) (Fm : Fam) (a b : Fin 6) (X : E3) : ℝ :=
  solidAngleT ((0 : E3), X) (DJet.vD P Fm ((0 : E3), X) a) (DJet.vD P Fm ((0 : E3), X) b)

theorem n5_vD_snd (P : Params) (Fm : Fam) (ξ : NX) (a : Fin 6) :
    (DJet.vD P Fm ξ a).2 = (DJet.vD P Fm ((0 : E3), ξ.2) a).2 := by
  unfold DJet.vD
  rw [Prod.smul_snd, Prod.smul_snd]
  congr 1
  generalize BulkTorsion.psiPerm Fm a = k
  fin_cases k <;> simp [DJet.v0]

theorem n5_mono_eq (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) (a b : Fin 6) :
    solidAngleT (nxPt P n₀ ξ) (nxFrameL P n₀ (DJet.vD P Fm ξ a)) (nxFrameL P n₀ (DJet.vD P Fm ξ b)) =
      n5Mono P Fm a b ξ.2 := by
  unfold n5Mono solidAngleT
  have ha : (nxFrameL P n₀ (DJet.vD P Fm ξ a)).2 = (DJet.vD P Fm ((0 : E3), ξ.2) a).2 := by
    rw [← n5_vD_snd]; simp [nxFrameL]
  have hb : (nxFrameL P n₀ (DJet.vD P Fm ξ b)).2 = (DJet.vD P Fm ((0 : E3), ξ.2) b).2 := by
    rw [← n5_vD_snd]; simp [nxFrameL]
  rw [ha, hb]
  rfl

/-- **The frame components of `F` near the base plane** in the frame-normalised chart. -/
theorem n5_FF_psiHat (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (α β : ℝ) (hab : CurvAB I α β) (Fm : Fam)
    (n₀ : E3) (ξ : NX) (h0 : 0 < ‖ξ.2‖) (h1 : ‖ξ.2‖ < 3 * I.P.LT / 8)
    (hR : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm (psiHat I.P Fm n₀ ξ))) :
    FF I (psiHat I.P Fm n₀ ξ) = ∑ a : Fin 6, ∑ b : Fin 6, if a < b then
      (frameCoef I.P Fm α β a b (psiHat I.P Fm n₀ ξ) - 2 * I.P.gs * n5Mono I.P Fm a b ξ.2) •
        e2s a.succ b.succ else 0 := by
  set y := toE6.symm (psiHat I.P Fm n₀ ξ) with hy
  have hz : psiHat I.P Fm n₀ ξ = toE6 y := by rw [hy, Equiv.apply_symm_apply]
  rw [hz, n5_FF_eq I y hR]
  unfold frameExp
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · congr 1
    set p := nxPt I.P n₀ ξ with hp
    have hp2 : p.2 = ξ.2 := rfl
    have hf := ngB_formula I h23 Fm α β hab p (by rw [hp2]; exact h0) (by rw [hp2]; exact h1)
      (nxFrameL I.P n₀ (DJet.vD I.P Fm ξ a)) (nxFrameL I.P n₀ (DJet.vD I.P Fm ξ b))
    have hd : ∀ c, fderiv ℝ (npd6C I.P Fm) p (nxFrameL I.P n₀ (DJet.vD I.P Fm ξ c)) = frameVec I.P y c := by
      intro c
      rw [← n5_dpsi_vD I.P Fm n₀ ξ c, fderiv_psiHat]
      rfl
    have hy' : chartF I.P Fm p.1 p.2 = y := by rw [hy, toE6_symm_psiHat]
    rw [hd a, hd b, hy', n5_formAt_Fval, n5_mono_eq] at hf
    have hG : gaugeG I.P Fm α β p ![nxFrameL I.P n₀ (DJet.vD I.P Fm ξ a), nxFrameL I.P n₀ (DJet.vD I.P Fm ξ b)] =
        frameCoef I.P Fm α β a b (toE6 y) := by
      unfold gaugeG frameCoef
      rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
      have hv : (⇑(fderiv ℝ (npd6C I.P Fm) p) ∘ ![nxFrameL I.P n₀ (DJet.vD I.P Fm ξ a),
          nxFrameL I.P n₀ (DJet.vD I.P Fm ξ b)]) = ![Xf I.P a (toE6 y), Xf I.P b (toE6 y)] := by
        funext i
        fin_cases i <;> simp [hd, Xf]
      rw [hv]
      have hnp : npd6C I.P Fm p = toE6 y := by rw [← hz]; rfl
      rw [hnp]
    rw [hG] at hf
    linarith
  · rfl

end ArrNearN5
end Approx
end EinsteinSmallDiameter
