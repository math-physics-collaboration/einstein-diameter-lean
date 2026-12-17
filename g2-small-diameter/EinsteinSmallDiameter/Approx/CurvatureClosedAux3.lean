import EinsteinSmallDiameter.Approx.CurvatureSmoothF
import EinsteinSmallDiameter.Approx.CurvatureClosedAux4c

/-!
# Assembly of `curvF_closed`

Transport by `Φ_F⁻¹` of the closedness identity of `Gsigma`, the sub-lemma `extDeriv_F0`, chart closedness of
`curvAt` on `H°`, and the manifold-level statement `curvF_closed_of_chart`.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
namespace Curv
namespace CD
open Construction Nil Assembly.Potentials Curv.CS Filter
/-- Pull-back of the closedness identity of `Gsigma` by `Φ_F⁻¹`:
`d((Φ_F⁻¹)^* G_σ) = 10 m̃² (Φ_F⁻¹)^* e⁴⁵⁶` at `y ∈ H°`. -/
theorem extDeriv_pull2 (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (F : Fam) (y : H) (hy : y ∈ Hcirc) :
    extDeriv (fun w : E6 => pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w)) (toE6 y) =
      (10 * Scales.mt P ^ 2) • pull3 (⇑(Phi F)⁻¹) (e456' P) y := by
  have hfun : (fun w : E6 => pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w)) =
      fun w => ((fun v : E6 => Gsigma P (toE6.symm v)) (psiE F w)).compContinuousLinearMap
        (fderiv ℝ (psiE F) w) := by
    funext w
    simp only [pull2, psiE, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl
  rw [hfun]
  have hz := notMem_imp _ (phi_inv_notMem F y hy)
  have hpsi : psiE F (toE6 y) = toE6 ((Phi F)⁻¹ y) := by simp [psiE]
  have hz' : ∀ mn : ℤ × ℤ, ¬ ((toE6.symm (psiE F (toE6 y))).y4 = 2 * mn.1 ∧
      (toE6.symm (psiE F (toE6 y))).y5 = 2 * mn.2 ∧ ∃ j : ℤ, (toE6.symm (psiE F (toE6 y))).y6 = 2 * j) := by
    rw [hpsi, Equiv.symm_apply_apply]; exact hz
  have hd : DifferentiableAt ℝ (fun v : E6 => Gsigma P (toE6.symm v)) (psiE F (toE6 y)) :=
    (contDiffAt_Gsigma P h23 _ hz').differentiableAt (by simp)
  have hr : minSmoothness ℝ 2 ≤ ∞ := by simp [minSmoothness_of_isRCLikeNormedField]
  rw [extDeriv_pullback hd (contDiff_psiE F).contDiffAt hr]
  rw [gsigma_dform_aux P h23 hgs _ hz']
  ext v
  simp only [pull3, psiE, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  rfl


/-- **(S5, see `CurvatureClosedAux4b`)** `dF₀ = −10m̃² ReΩ₀` (`F₀ = m̃(5e¹⁶ − 3e²⁴ + 3e³⁵)`, structure equations of the coframe). -/
theorem extDeriv_F0 (P : Params) (y : H) :
    extDeriv (fun w : E6 => F0 P (toE6.symm w)) (toE6 y) = (-(10 * Scales.mt P ^ 2)) • reO0 P y :=
  Curv.D4.extDeriv_F0' P y

lemma differentiableAt_pull2 (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (y : H) (hy : y ∈ Hcirc) :
    DifferentiableAt ℝ (fun w : E6 => pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w)) (toE6 y) := by
  have hfun : (fun w : E6 => pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w)) =
      fun w => ((fun v : E6 => Gsigma P (toE6.symm v)) (psiE F w)).compContinuousLinearMap
        (fderiv ℝ (psiE F) w) := by
    funext w
    simp only [pull2, psiE, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
    rfl
  rw [hfun]
  have hz := notMem_imp _ (phi_inv_notMem F y hy)
  have hpsi : psiE F (toE6 y) = toE6 ((Phi F)⁻¹ y) := by simp [psiE]
  have hz' : ∀ mn : ℤ × ℤ, ¬ ((toE6.symm (psiE F (toE6 y))).y4 = 2 * mn.1 ∧
      (toE6.symm (psiE F (toE6 y))).y5 = 2 * mn.2 ∧ ∃ j : ℤ, (toE6.symm (psiE F (toE6 y))).y6 = 2 * j) := by
    rw [hpsi, Equiv.symm_apply_apply]; exact hz
  have hf : ContDiffAt ℝ ((∞ : WithTop ℕ∞) + 1) (psiE F) (toE6 y) :=
    ((contDiff_psiE F).of_le (by simp)).contDiffAt
  exact (hf.differentialForm_pullback (contDiffAt_Gsigma P h23 _ hz')).differentiableAt (by simp)

/-- **Closedness of the chart expression of `curvAt` on `H°`**, from the sub-lemmas
(`extDeriv_F0`, `extDeriv_pull2` = `gsigma_dform` transported, `sum_pull_e456`). -/
theorem extDeriv_curvAt (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (y : H) (hy : y ∈ Hcirc) :
    extDeriv (fun w : E6 => curvAt P (toE6.symm w)) (toE6 y) = 0 := by
  have hp : ∀ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam),
      DifferentiableAt ℝ (fun w : E6 => pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w)) (toE6 y) :=
    fun F _ => differentiableAt_pull2 P h23 F y hy
  show extDeriv (fun w : E6 => F0 P (toE6.symm w) +
    ∑ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam), pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w))
    (toE6 y) = 0
  rw [extDeriv_fun_add ((contDiffAt_F0 P _).differentiableAt (by simp)) (DifferentiableAt.fun_sum hp),
    extDeriv_sum_fin _ _ _ hp, extDeriv_F0, Finset.sum_congr rfl (fun F _ => extDeriv_pull2 P h23 hgs F y hy),
    ← Finset.smul_sum, sum_pull_e456, ← add_smul, neg_add_cancel, zero_smul]

/-- Closedness of `curvF` from the chart statement (manifold `H°` = `HcircOpens`, global chart `toE6`). -/
theorem curvF_closed_of_chart (P : Params) (h23 : P.L2 = P.L3)
    (h : ∀ y ∈ Hcirc, extDeriv (fun w : E6 => curvAt P (toE6.symm w)) (toE6 y) = 0) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 (curvF P) = 0 := by
  apply Subtype.ext
  show TauCeti.mextDeriv (curvF P).val = 0
  rw [curvF_val' P h23]
  funext x
  rw [TauCeti.mextDeriv_eq_extDeriv_inChartAt]
  have hyz : extChartAt 𝓘(ℝ, E6) x x = toE6 x.1 := by rw [extChartOpens]
  rw [hyz]
  have hev : (curvRough P).inChartAt x =ᶠ[𝓝 (toE6 x.1)] fun w => curvAt P (toE6.symm w) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E6)) x
    rw [hyz] at ht
    filter_upwards [ht] with w hw
    ext v
    rw [inChartAt_opens (curvRough P) x hw v]
    have hb := extChartOpens_symm x w hw
    have e : ((extChartAt 𝓘(ℝ, E6) x).symm w).1 = toE6.symm w := by
      apply toE6.injective; rw [hb]; simp
    show curvAt P (((extChartAt 𝓘(ℝ, E6) x).symm w).1) v = _
    rw [e]
  rw [hev.extDeriv_eq]
  exact h x.1 x.2

end CD
end Curv
end Approx
end EinsteinSmallDiameter
