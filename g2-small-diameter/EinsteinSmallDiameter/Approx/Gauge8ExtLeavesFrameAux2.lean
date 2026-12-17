import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.ExtGammaExtAux1

/-!
# Helper 2: chain rule for the frame-normalised chart, JF1 and JF2
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace JFAux

open Construction Construction.PrequantumCert Nil EndDefs

theorem hasFDerivAt_nxPt (P : Params) (n₀ : E3) (ξ : NX) : HasFDerivAt (nxPt P n₀) (nxFrameL P n₀) ξ := by
  have h1 : HasFDerivAt (fun p : NX => n₀ + nMulL n₀ (lamScale P 1 p.1))
      (((nMulL n₀).comp (lamScale P 1)).comp (ContinuousLinearMap.fst ℝ E3 E3)) ξ := by
    have := (((nMulL n₀).comp (lamScale P 1)).comp (ContinuousLinearMap.fst ℝ E3 E3)).hasFDerivAt (x := ξ)
    exact (hasFDerivAt_const n₀ ξ).add this |>.congr_fderiv (by simp)
  have h2 := (ContinuousLinearMap.snd ℝ E3 E3).hasFDerivAt (x := ξ)
  have h3 := h1.prodMk h2
  have : nxFrameL P n₀ = (((nMulL n₀).comp (lamScale P 1)).comp (ContinuousLinearMap.fst ℝ E3 E3)).prod
      (ContinuousLinearMap.snd ℝ E3 E3) := by
    ext v <;> simp [nxFrameL]
  rw [this]
  exact h3

theorem fderiv_nxPt (P : Params) (n₀ : E3) (ξ : NX) : fderiv ℝ (nxPt P n₀) ξ = nxFrameL P n₀ :=
  (hasFDerivAt_nxPt P n₀ ξ).fderiv

theorem psiHat_eq (P : Params) (Fm : Fam) (n₀ : E3) : psiHat P Fm n₀ = npd6C P Fm ∘ nxPt P n₀ := rfl

theorem fderiv_psiHat (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    fderiv ℝ (psiHat P Fm n₀) ξ = (fderiv ℝ (npd6C P Fm) (nxPt P n₀ ξ)).comp (nxFrameL P n₀) := by
  have hd : DifferentiableAt ℝ (npd6C P Fm) (nxPt P n₀ ξ) :=
    ((ExtX4.contDiff_chartFE P Fm).differentiable (by simp)) _
  rw [psiHat_eq, fderiv_comp ξ hd (hasFDerivAt_nxPt P n₀ ξ).differentiableAt, fderiv_nxPt]

theorem toE6_symm_psiHat (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    toE6.symm (psiHat P Fm n₀ ξ) = chartF P Fm (nxPt P n₀ ξ).1 (nxPt P n₀ ξ).2 := by
  simp [psiHat, npd6C]


theorem wedgeNX_apply (a b : NX →L[ℝ] ℝ) (v : Fin 2 → NX) :
    wedgeNX a b v = a (v 0) * b (v 1) - a (v 1) * b (v 0) := by
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv]; simp [wedgeNX]

theorem two_form_expand {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T : V [⋀^Fin 2]→L[ℝ] ℝ) (X : Fin 6 → V) (a b : V) (ca cb : Fin 6 → ℝ)
    (ha : a = ∑ i, ca i • X i) (hb : b = ∑ j, cb j • X j) :
    T ![a, b] = ∑ i, ∑ j, ca i * cb j * T ![X i, X j] := by
  classical
  let M := T.toContinuousMultilinearMap.toMultilinearMap
  have hM : ∀ m, T m = M m := fun m => rfl
  have e1 : ∀ y : V, (![a, y] : Fin 2 → V) = Function.update ![a, y] 0 a := by
    intro y; ext k; fin_cases k <;> simp
  have e2 : ∀ x y : V, (![x, y] : Fin 2 → V) = Function.update ![x, b] 1 y := by
    intro x y; ext k; fin_cases k <;> simp
  have e3 : ∀ x y : V, (![x, y] : Fin 2 → V) = Function.update ![b, y] 0 x := by
    intro x y; ext k; fin_cases k <;> simp
  rw [hM]
  have step1 : M ![a, b] = ∑ i, ca i * M ![X i, b] := by
    rw [show (![a, b] : Fin 2 → V) = Function.update ![a, b] 0 (∑ i, ca i • X i) by
      rw [← ha]; ext k; fin_cases k <;> simp]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [M.map_update_smul]
    simp only [smul_eq_mul]
    congr 1
    congr 1
    ext k; fin_cases k <;> simp
  have step2 : ∀ x : V, M ![x, b] = ∑ j, cb j * M ![x, X j] := by
    intro x
    rw [show (![x, b] : Fin 2 → V) = Function.update ![x, b] 1 (∑ j, cb j • X j) by
      rw [← hb]; ext k; fin_cases k <;> simp]
    rw [MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [M.map_update_smul]
    simp only [smul_eq_mul]
    congr 1
    congr 1
    ext k; fin_cases k <;> simp
  rw [step1]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [step2, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [mul_assoc]
  rfl

/-- **JF2.** -/
theorem nxFramed_nxPullB_baseE_aux (P : Params) (Fm : Fam) (n₀ : E3) (i : Fin 6) (ξ : NX) :
    nxFramed P n₀ (nxPullB P Fm (baseE P i)) ξ =
      ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (chartCoframe P Fm n₀ i ξ) := by
  ext v
  simp only [nxFramed, nxPullB, baseE, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.ofSubsingleton_apply_apply, chartCoframe, ContinuousLinearMap.comp_apply]
  rw [toE6_symm_psiHat, fderiv_psiHat]
  rfl


/-- **JF1.** -/
theorem nxFramed_gaugeG_expand_aux (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) :
    nxFramed P n₀ (gaugeG P Fm a b) ξ =
      ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) •
        wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
  set z : E6 := psiHat P Fm n₀ ξ with hz
  set T : E6 [⋀^Fin 2]→L[ℝ] ℝ := Curv.CM.GlocP P (BulkTorsion.basePlane Fm) z - omegaAB P a b with hT
  set L : NX →L[ℝ] E6 := fderiv ℝ (psiHat P Fm n₀) ξ with hL
  have hLd : fderiv ℝ (npd6C P Fm) (nxPt P n₀ ξ) ∘L nxFrameL P n₀ = L := (fderiv_psiHat P Fm n₀ ξ).symm
  ext v
  have hlhs : nxFramed P n₀ (gaugeG P Fm a b) ξ v = T (fun k => L (v k)) := by
    simp only [nxFramed, gaugeG, ContinuousAlternatingMap.compContinuousLinearMap_apply, ]
    rw [← hLd]
    rfl
  rw [hlhs]
  have hexp : ∀ w : NX, L w = ∑ i : Fin 6, (chartCoframe P Fm n₀ i ξ w) • BulkTorsion.Xf P i z := by
    intro w
    have := BulkTorsion.bt_frame_expand P (toE6.symm z) (L w)
    exact this
  have hv : (fun k => L (v k)) = ![L (v 0), L (v 1)] := by funext i; fin_cases i <;> rfl
  rw [hv, two_form_expand T (fun i => BulkTorsion.Xf P i z) (L (v 0)) (L (v 1))
    (fun i => chartCoframe P Fm n₀ i ξ (v 0)) (fun i => chartCoframe P Fm n₀ i ξ (v 1)) (hexp _) (hexp _)]
  have hfc : ∀ i j, frameCoef P Fm a b i j z = T ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z] := fun i j => rfl
  have hanti : ∀ i j, frameCoef P Fm a b j i z = - frameCoef P Fm a b i j z := by
    intro i j
    rw [hfc, hfc]
    have := T.map_swap ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z] (show (0 : Fin 2) ≠ 1 by decide)
    have h2 : (![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) =
        ![BulkTorsion.Xf P j z, BulkTorsion.Xf P i z] := by
      funext k; fin_cases k <;> simp
    rw [h2] at this
    exact this
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, wedgeNX_apply, smul_eq_mul]
  simp only [← hfc]
  have hsw : ∑ i : Fin 6, ∑ j : Fin 6, frameCoef P Fm a b i j z * (chartCoframe P Fm n₀ i ξ (v 1) * chartCoframe P Fm n₀ j ξ (v 0)) =
      - ∑ i : Fin 6, ∑ j : Fin 6, frameCoef P Fm a b i j z * (chartCoframe P Fm n₀ i ξ (v 0) * chartCoframe P Fm n₀ j ξ (v 1)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hanti i j]; ring
  have e : ∀ i j : Fin 6, (1 / 2 * frameCoef P Fm a b i j z) *
      (chartCoframe P Fm n₀ i ξ (v 0) * chartCoframe P Fm n₀ j ξ (v 1) - chartCoframe P Fm n₀ i ξ (v 1) * chartCoframe P Fm n₀ j ξ (v 0)) =
      1 / 2 * (frameCoef P Fm a b i j z * (chartCoframe P Fm n₀ i ξ (v 0) * chartCoframe P Fm n₀ j ξ (v 1))) -
      1 / 2 * (frameCoef P Fm a b i j z * (chartCoframe P Fm n₀ i ξ (v 1) * chartCoframe P Fm n₀ j ξ (v 0))) := fun i j => by ring
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsw]
  have e2 : ∀ i j : Fin 6, chartCoframe P Fm n₀ i ξ (v 0) * chartCoframe P Fm n₀ j ξ (v 1) * frameCoef P Fm a b i j z =
      frameCoef P Fm a b i j z * (chartCoframe P Fm n₀ i ξ (v 0) * chartCoframe P Fm n₀ j ξ (v 1)) := fun i j => by ring
  simp only [e2]
  ring

end JFAux
end GaugeExtX
end Approx
end EinsteinSmallDiameter
