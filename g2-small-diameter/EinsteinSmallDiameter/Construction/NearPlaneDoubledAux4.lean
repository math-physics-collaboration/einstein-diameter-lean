import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux3

/-!
# Helpers for the near-plane charts, part 4: the quaternionic structure `J` on `ℂ²`
(`xh ∘ J = −xh`, `θ_model(Jz)(Jw) = −θ_model(z)(w)`, `d Xt` is odd under `J`)
-/

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

namespace EinsteinSmallDiameter.Construction.PrequantumCert

/-- `J` as a continuous `ℝ`-linear map of `ℂ²`. -/
noncomputable def npdJl : C2 →L[ℝ] C2 :=
  LinearMap.toContinuousLinearMap
    { toFun := Jq
      map_add' := fun z w => by
        refine Prod.ext ?_ ?_ <;> simp [Jq, EndModel.J] <;> ring
      map_smul' := fun c z => by
        refine Prod.ext ?_ ?_ <;> simp [Jq, EndModel.J] }

theorem npdJl_apply (z : C2) : npdJl z = Jq z := rfl

theorem npd_sqNorm_Jq0 (z : C2) : sqNorm (Jq z) = sqNorm z := by
  simp [sqNorm, Jq, EndModel.J, add_comm]

theorem npd_xh_J (z : C2) : xh (Jq z) = -xh z := by
  ext i
  fin_cases i
  · simp [xh, Jq, EndModel.J, Complex.mul_re]; ring
  · simp [xh, Jq, EndModel.J, Complex.mul_im]; ring
  · simp [xh, Jq, EndModel.J]

theorem npd_Xt_J (z : C2) : Xt (Jq z) = -Xt z := by
  ext i
  fin_cases i <;> simp [Xt, npd_xh_J]

theorem npd_theta_J (z w : C2) : theta (Jq z) (Jq w) = - theta z w := by
  unfold theta
  rw [npd_sqNorm_Jq0]
  rw [← neg_div]
  congr 1
  simp [Jq, EndModel.J, Complex.mul_im, Complex.add_im]
  ring

theorem npd_xh_diff (i : Fin 3) : Differentiable ℝ (fun z : C2 => xh z i) := by
  have h1 : Differentiable ℝ (fun z : C2 => (z.1 * (starRingEnd ℂ) z.2)) := by fun_prop
  have h2 : Differentiable ℝ (fun z : C2 => Complex.normSq z.1) := by
    simp only [Complex.normSq_apply]; fun_prop
  have h3 : Differentiable ℝ (fun z : C2 => Complex.normSq z.2) := by
    simp only [Complex.normSq_apply]; fun_prop
  fin_cases i
  · exact (Complex.reCLM.differentiable.comp h1).const_mul 2
  · have e : (fun z : C2 => xh z 1) = fun z => -(2 * (z.1 * (starRingEnd ℂ) z.2).im) := by
      funext z; simp [xh]
    show Differentiable ℝ (fun z : C2 => xh z 1)
    rw [e]
    exact ((Complex.imCLM.differentiable.comp h1).const_mul 2).neg
  · exact h2.sub h3

theorem npd_Xt_diff : Differentiable ℝ Xt := by
  have : Xt = fun z => (WithLp.toLp 2 ![xh z 1, -xh z 2, xh z 0] : E3) := rfl
  rw [this]
  refine differentiable_euclidean.2 fun i => ?_
  fin_cases i
  · exact npd_xh_diff 1
  · exact (npd_xh_diff 2).neg
  · exact npd_xh_diff 0

theorem npd_fderiv_Xt_J (z w : C2) :
    fderiv ℝ Xt (Jq z) (Jq w) = - fderiv ℝ Xt z w := by
  have hcomp : (fun u => Xt (npdJl u)) = fun u => -Xt u := by
    funext u; simp [npdJl_apply, npd_Xt_J]
  have h1 : fderiv ℝ (fun u => Xt (npdJl u)) z = (fderiv ℝ Xt (npdJl z)).comp npdJl :=
    fderiv_comp z (npd_Xt_diff _) npdJl.differentiableAt |>.trans (by rw [npdJl.fderiv])
  rw [hcomp, fderiv_fun_neg] at h1
  have := congrArg (fun L => L w) h1
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, npdJl_apply] at this
  exact this.symm

end EinsteinSmallDiameter.Construction.PrequantumCert
