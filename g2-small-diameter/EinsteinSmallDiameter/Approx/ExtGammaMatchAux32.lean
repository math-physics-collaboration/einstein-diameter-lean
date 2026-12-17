import EinsteinSmallDiameter.Approx.ExtGammaMatchAux31

/-!
# `ExtGammaMatchAux32`: the chart reading of `dX^a` (`endDX`) and of `endE`, `θ_A`, `J₀`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem sndForm_read (f : C2 →L[ℝ] ℝ) (T : E7 →L[ℝ] E3) (G : E7 →L[ℝ] C2) :
    (sndForm f).compContinuousLinearMap (T.prod G) = al7 (f.comp G) := by
  rw [ExtGammaMatch.sndForm_eq, compCLM_comp_X1, ContinuousLinearMap.snd_comp_prod, al1C_comp]

theorem ghX0_ghF (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) : ghX0 (ghF P north x₀ ψ₀ s w) = xw P x₀ s w :=
  (ghZ_spec_U north _ (ψ₀ + ghκ P s * w.ofLp 0) (ghx_region_X1 P AH north x₀ s hi h w hw)).2

/-- the pattern of `dX^a(D ghF e_c)/(s/8)`. -/
def dxs : Fin 3 → Fin 4 → ℝ :=
  ![fun c ↦ if c = 2 then 1 else 0, fun c ↦ if c = 3 then -1 else 0, fun c ↦ if c = 1 then 1 else 0]

theorem endDX_coef (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (a : Fin 3) (c : Fin 4) :
    (P.gs • ((EuclideanSpace.proj a : E3 →L[ℝ] ℝ).comp (_root_.fderiv ℝ Xt (ghF P north x₀ ψ₀ s w))))
        (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w (e4 c)) = s * ((1 / 8) * dxs a c) := by
  have hF := (ghF_contDiffAt_X1 P AH north x₀ ψ₀ s hi h w hw).differentiableAt (by simp)
  have hXt : DifferentiableAt ℝ Xt (ghF P north x₀ ψ₀ s w) :=
    (Construction.PrequantumCert.nph2_contDiff_Xt.differentiable (by simp)) _
  have h1 := hXt.hasFDerivAt.comp w hF.hasFDerivAt
  have hG : HasFDerivAt (fun w' : E4 ↦ xtL_X1 (xw P x₀ s w')) (xtL_X1.comp (ghκ P s • ghX3)) w := by
    have : HasFDerivAt (fun w' : E4 ↦ xw P x₀ s w') (ghκ P s • ghX3) w :=
      ((ghκ P s • ghX3).hasFDerivAt).const_add x₀
    exact xtL_X1.hasFDerivAt.comp w this
  have hev : (fun w' : E4 ↦ xtL_X1 (xw P x₀ s w')) =ᶠ[nhds w] (Xt ∘ ghF P north x₀ ψ₀ s) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (show w ∈ ball (0 : E4) 1 by simpa using hw)] with w' hw'
    have : ‖w'‖ < 1 := by simpa using hw'
    show xtL_X1 (xw P x₀ s w') = Xt (ghF P north x₀ ψ₀ s w')
    rw [Xt_eq_xtL_X1, ghX0_ghF P AH north x₀ ψ₀ s hi h this]
  have hu := (h1.congr_of_eventuallyEq hev).unique hG
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  have hu' := congrArg (fun L : E4 →L[ℝ] E3 ↦ L (e4 c)) hu
  simp only [ContinuousLinearMap.comp_apply] at hu'
  rw [hu']
  have hs := P.gs_pos.ne'
  have hk : ghκ P s = s / (8 * P.gs) := rfl
  simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  fin_cases a <;> fin_cases c <;>
    simp [dxs, xtL_apply_X1, xtOf, ghX3_e4_apply, hk] <;> field_simp

end EGM9
end Approx
end EinsteinSmallDiameter
