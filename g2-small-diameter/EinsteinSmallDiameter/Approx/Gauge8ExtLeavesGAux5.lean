import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux3
import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux2
import EinsteinSmallDiameter.Approx.ExtGammaLeavesAux2

/-!
# `exists_gaugeExt`: helper file 5: `d θ_model = -2 endXmap^*Ω` and the curvature identity (lemma NG6)
-/

open scoped ContDiff Manifold ComplexConjugate

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

theorem ngE_thetaCLM_diff (z : C2) (hz : 0 < sqNorm z) : DifferentiableAt ℝ thetaCLM z := by
  have hc1 : Differentiable ℝ (fun z : C2 => conj z.1) := Complex.conjCLE.differentiable.comp differentiable_fst
  have hc2 : Differentiable ℝ (fun z : C2 => conj z.2) := Complex.conjCLE.differentiable.comp differentiable_snd
  have hm1 : Differentiable ℝ (fun z : C2 => ContinuousLinearMap.mul ℝ ℂ (conj z.1)) :=
    (ContinuousLinearMap.mul ℝ ℂ).differentiable.comp hc1
  have hm2 : Differentiable ℝ (fun z : C2 => ContinuousLinearMap.mul ℝ ℂ (conj z.2)) :=
    (ContinuousLinearMap.mul ℝ ℂ).differentiable.comp hc2
  have hs : Differentiable ℝ (fun z : C2 => sqNorm z) := by
    unfold sqNorm; simp only [Complex.normSq_apply]; fun_prop
  have hi : DifferentiableAt ℝ (fun z : C2 => 4 / sqNorm z) z := by
    simp only [div_eq_mul_inv]
    have h := (differentiableAt_const (4 : ℝ)).mul ((hs z).inv hz.ne')
    exact h
  have hB : Differentiable ℝ (fun z : C2 => Complex.imCLM.comp
      (((ContinuousLinearMap.mul ℝ ℂ (conj z.1)).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
        ((ContinuousLinearMap.mul ℝ ℂ (conj z.2)).comp (ContinuousLinearMap.snd ℝ ℂ ℂ)))) := by
    refine (differentiable_const _).clm_comp ?_
    exact (hm1.clm_comp (differentiable_const _)).add (hm2.clm_comp (differentiable_const _))
  exact hi.smul (hB z)

/-- `endTheta w'.2` as the image of `thetaCLM w'.2` under a fixed continuous linear map. -/
noncomputable def ngE_Phi : (C2 →L[ℝ] ℝ) →L[ℝ] (W [⋀^Fin 1]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ W C2 ℝ).flip (ContinuousLinearMap.snd ℝ E3 C2))

theorem ngE_Phi_apply (α : C2 →L[ℝ] ℝ) : ngE_Phi α = sndForm α := rfl

theorem ngE_extDeriv_theta (w x ξ : W) (hz : 0 < sqNorm w.2) :
    extDeriv (fun w' : W => endTheta w'.2) w ![x, ξ] =
      fderiv ℝ (fun z' : C2 => theta z' ξ.2) w.2 x.2 - fderiv ℝ (fun z' : C2 => theta z' x.2) w.2 ξ.2 := by
  have hd : DifferentiableAt ℝ (fun w' : W => endTheta w'.2) w := by
    have h1 : DifferentiableAt ℝ (fun w' : W => thetaCLM w'.2) w :=
      (ngE_thetaCLM_diff w.2 hz).comp w differentiableAt_snd
    exact ngE_Phi.differentiableAt.comp w h1
  rw [abt_extDeriv_one hd]
  have key : ∀ y ξ : W, fderiv ℝ (fun w' : W => endTheta w'.2) w y ![ξ] =
      fderiv ℝ (fun z' : C2 => theta z' ξ.2) w.2 y.2 := by
    intro y ξ
    set e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := W) (F := ℝ) (0 : Fin 1) with he
    have hes : ∀ (a : W [⋀^Fin 1]→L[ℝ] ℝ) (z : W), e.symm a z = a ![z] := fun a z => by
      have h := e.apply_symm_apply a
      conv_rhs => rw [← h]
      rfl
    set ev : (W [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.apply ℝ ℝ ξ).comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap with hev
    have hevA : ∀ a, ev a = a ![ξ] := fun a => hes a ξ
    have h1 : HasFDerivAt (fun w' : W => ev (endTheta w'.2)) (ev.comp (fderiv ℝ (fun w' : W => endTheta w'.2) w)) w :=
      ev.hasFDerivAt.comp w hd.hasFDerivAt
    have ee : (fun w' : W => ev (endTheta w'.2)) = fun w' : W => theta w'.2 ξ.2 := by
      funext w'
      rw [hevA]
      show (ContinuousAlternatingMap.ofSubsingleton ℝ W ℝ (0 : Fin 1)
        ((thetaCLM w'.2).comp (ContinuousLinearMap.snd ℝ E3 C2))) ![ξ] = _
      simp [thetaCLM_apply]
    rw [ee] at h1
    have h2 : HasFDerivAt (fun w' : W => theta w'.2 ξ.2)
        ((fderiv ℝ (fun z' : C2 => theta z' ξ.2) w.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) w :=
      (nph_theta_diff ξ.2 w.2 hz).hasFDerivAt.comp w (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt
    have h3 := h1.unique h2
    have := congrArg (fun L => L y) h3
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← hevA]
    exact this
  rw [key x ξ, key ξ x]

theorem ngE_hasFDerivAt_endX (P : Params) (w : W) :
    HasFDerivAt (endXmap P) ((ContinuousLinearMap.fst ℝ E3 C2).prod
      (P.gs • (fderiv ℝ Xt w.2).comp (ContinuousLinearMap.snd ℝ E3 C2))) w := by
  have hX : DifferentiableAt ℝ Xt w.2 := (nph2_contDiff_Xt.differentiable (by simp)) _
  have h2 : HasFDerivAt (fun q : W => P.gs • Xt q.2)
      (P.gs • (fderiv ℝ Xt w.2).comp (ContinuousLinearMap.snd ℝ E3 C2)) w :=
    (hX.hasFDerivAt.comp w (ContinuousLinearMap.snd ℝ E3 C2).hasFDerivAt).const_smul P.gs
  exact (ContinuousLinearMap.fst ℝ E3 C2).hasFDerivAt.prodMk h2

theorem ngE_gCurvE_apply (I : ConstructionInput) (y : H) (hy : y ∈ Hcirc) (u v : E6) :
    gCurvE I y ![u, v] = formAt I.F y u v := by
  have h1 : gCurvE I y = (I.F.val ⟨y, hy⟩ : E6 [⋀^Fin 2]→L[ℝ] ℝ) := dif_pos (show y ∈ HcircOpens from hy)
  have h2 : formAt I.F y u v = I.F.val ⟨y, hy⟩ ![u, v] := dif_pos hy
  rw [h1, h2]
  rfl

theorem ngE_altW {a b : W [⋀^Fin 2]→L[ℝ] ℝ} (h : ∀ x ξ, a ![x, ξ] = b ![x, ξ]) : a = b := by
  ext v
  have : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [this]; exact h _ _

theorem ngE_curv (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (w : W) (h0 : 0 < sqNorm w.2) (h1 : I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8) :
    basicPull I.P (gaugeG I.P Fm a b) w =
      basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w := by
  have hg := I.P.gs_pos
  have hnorm : ‖(endXmap I.P w).2‖ = I.P.gs * sqNorm w.2 := by
    show ‖I.P.gs • Xt w.2‖ = _
    rw [norm_smul, npd_norm_Xt, Real.norm_of_nonneg hg.le]
  have h0' : 0 < ‖(endXmap I.P w).2‖ := by rw [hnorm]; exact mul_pos hg h0
  have h1' : ‖(endXmap I.P w).2‖ < 3 * I.P.LT / 8 := by rw [hnorm]; exact h1
  have hE := ngE_hasFDerivAt_endX I.P w
  have hdE : ∀ x : W, fderiv ℝ (endXmap I.P) w x = (x.1, I.P.gs • fderiv ℝ Xt w.2 x.2) := by
    intro x; rw [hE.fderiv]; rfl
  refine ngE_altW fun x ξ => ?_
  simp only [basicPull, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have e2 : (⇑(fderiv ℝ (endXmap I.P) w) ∘ ![x, ξ]) =
      ![fderiv ℝ (endXmap I.P) w x, fderiv ℝ (endXmap I.P) w ξ] := by
    funext i; fin_cases i <;> rfl
  rw [e2, ngE_extDeriv_theta w x ξ h0, nph_dtheta w.2 x.2 ξ.2 h0,
    ngB_formula I h23 Fm a b hab _ h0' h1']
  have hy := ngB_mem_Hcirc I.P Fm (endXmap I.P w).1 (endXmap I.P w).2 h0' h1'
  have hN : nxPullB I.P Fm (gCurvE I) (endXmap I.P w) ![fderiv ℝ (endXmap I.P) w x, fderiv ℝ (endXmap I.P) w ξ] =
      formAt I.F (chartF I.P Fm (endXmap I.P w).1 (endXmap I.P w).2)
        (fderiv ℝ (npd6C I.P Fm) (endXmap I.P w) (fderiv ℝ (endXmap I.P) w x))
        (fderiv ℝ (npd6C I.P Fm) (endXmap I.P w) (fderiv ℝ (endXmap I.P) w ξ)) := by
    unfold nxPullB
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have e3 : (⇑(fderiv ℝ (chartFE I.P Fm) (endXmap I.P w)) ∘ ![fderiv ℝ (endXmap I.P) w x, fderiv ℝ (endXmap I.P) w ξ]) =
        ![fderiv ℝ (npd6C I.P Fm) (endXmap I.P w) (fderiv ℝ (endXmap I.P) w x),
          fderiv ℝ (npd6C I.P Fm) (endXmap I.P w) (fderiv ℝ (endXmap I.P) w ξ)] := by
      funext i; fin_cases i <;> rfl
    rw [e3]
    exact ngE_gCurvE_apply I _ hy _ _
  rw [hN]
  have hΩ : solidAngleT (endXmap I.P w) (fderiv ℝ (endXmap I.P) w x) (fderiv ℝ (endXmap I.P) w ξ) =
      dotProduct (fun i => Xt w.2 i) (crossProduct (fun i => fderiv ℝ Xt w.2 x.2 i)
        (fun i => fderiv ℝ Xt w.2 ξ.2 i)) / sqNorm w.2 ^ 3 := by
    unfold solidAngleT
    rw [hdE x, hdE ξ]
    show dotProduct (fun i => (I.P.gs • Xt w.2) i) (crossProduct (fun i => (I.P.gs • fderiv ℝ Xt w.2 x.2) i)
      (fun i => (I.P.gs • fderiv ℝ Xt w.2 ξ.2) i)) / ‖(endXmap I.P w).2‖ ^ 3 = _
    rw [nph2_dotcross_smul, hnorm]
    have : I.P.gs * sqNorm w.2 ≠ 0 := (mul_pos hg h0).ne'
    have : sqNorm w.2 ≠ 0 := h0.ne'
    field_simp
  rw [hΩ]
  ring

end GaugeExtX
end Approx
end EinsteinSmallDiameter
