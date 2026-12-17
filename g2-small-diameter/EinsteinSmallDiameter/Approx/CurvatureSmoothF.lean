import EinsteinSmallDiameter.Approx.CurvatureClosedAux3a

/-!
# `curvRough_smooth'`: smoothness of the rough curvature form on `H°`

Same statement as `curvRough_smooth` of `Curvature.lean` (which cannot import the smoothness files);
proved from `contDiffAt_Gsigma` and transport by `Φ_F⁻¹`.
-/

open scoped ContDiff Manifold Topology
namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil
namespace Curv
namespace CD
open Construction Nil Assembly.Potentials Curv.CS Filter

/-- `curvAt` in the global chart is smooth at every point of `H°`. -/
lemma contDiffAt_curvAt (P : Params) (h23 : P.L2 = P.L3) (y : H) (hy : y ∈ Hcirc) :
    ContDiffAt ℝ ∞ (fun w : E6 => curvAt P (toE6.symm w)) (toE6 y) := by
  show ContDiffAt ℝ ∞ (fun w : E6 => F0 P (toE6.symm w) +
    ∑ F ∈ ({Fam.F0, Fam.F3, Fam.F1, Fam.F2} : Finset Fam), pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w))
    (toE6 y)
  refine (contDiffAt_F0 P _).add (ContDiffAt.sum fun F _ => ?_)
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
  exact hf.differentialForm_pullback (contDiffAt_Gsigma P h23 _ hz')

end CD
end Curv

/-- **`curvRough_smooth` (same statement).** -/
theorem curvRough_smooth' (P : Params) (h23 : P.L2 = P.L3) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E6) ∞ (curvRough P) := by
  apply TauCeti.IsSmoothForm.of_contDiffWithinAt_inChartAt_self
  intro x
  have hyz : extChartAt 𝓘(ℝ, E6) x x = toE6 x.1 := by rw [Construction.extChartOpens]
  rw [hyz]
  have hev : (curvRough P).inChartAt x =ᶠ[𝓝 (toE6 x.1)] fun w => Curv.curvAt P (toE6.symm w) := by
    have ht := extChartAt_target_mem_nhds (I := 𝓘(ℝ, E6)) x
    rw [hyz] at ht
    filter_upwards [ht] with w hw
    ext v
    rw [Construction.inChartAt_opens (curvRough P) x hw v]
    have hb := Construction.extChartOpens_symm x w hw
    have e : ((extChartAt 𝓘(ℝ, E6) x).symm w).1 = toE6.symm w := by
      apply toE6.injective; rw [hb]; simp
    show Curv.curvAt P (((extChartAt 𝓘(ℝ, E6) x).symm w).1) v = _
    rw [e]
  exact ((Curv.CD.contDiffAt_curvAt P h23 x.1 x.2).congr_of_eventuallyEq hev).contDiffWithinAt

/-- `curvF` is the rough form `curvRough` (as `curvF_val`, but from `curvRough_smooth'`). -/
theorem curvF_val' (P : Params) (h23 : P.L2 = P.L3) : (curvF P).val = curvRough P := by
  unfold curvF
  split_ifs with h
  · rfl
  · exact absurd (curvRough_smooth' P h23) h

end Approx
end EinsteinSmallDiameter
