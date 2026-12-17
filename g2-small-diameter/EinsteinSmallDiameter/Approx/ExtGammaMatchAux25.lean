import EinsteinSmallDiameter.Approx.ExtGammaMatchAux24

/-!
# `ExtGammaMatchAux25`: exterior derivatives on `W`: `d(λ^a∧λ^b) = 0` for the cyclic pairs,
`d W_j^TN = 0`, closedness of `Γ_i = λ^{i+1}∧λ^{i+2} + g_s² W_i`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

@[fun_prop] theorem hd_n1 : Differentiable ℝ (fun y : W ↦ y.1 1) :=
  ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E3 C2)).differentiable

theorem fd_n1 (w u : W) : fderiv ℝ (fun y : W ↦ y.1 1) w u = u.1 1 := by
  have := ((EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ E3 C2)).hasFDerivAt (x := w)
  exact congrArg (fun L ↦ L u) this.fderiv

theorem dform2_applyW (om : W → W [⋀^Fin 2]→L[ℝ] ℝ) (z : W) (hom : DifferentiableAt ℝ om z) (u v w : W) :
    extDeriv om z ![u, v, w] = fderiv ℝ (fun y ↦ om y ![v, w]) z u - fderiv ℝ (fun y ↦ om y ![u, w]) z v +
      fderiv ℝ (fun y ↦ om y ![u, v]) z w := by
  rw [TauCeti.extDeriv_apply_triple]
  rw [fderiv_continuousAlternatingMap_apply_const_apply hom, fderiv_continuousAlternatingMap_apply_const_apply hom,
    fderiv_continuousAlternatingMap_apply_const_apply hom]

theorem differentiable_lamEnd (P : Params) (j : Fin 3) : Differentiable ℝ (fun y : W ↦ lamEnd P j y.1) := by
  fin_cases j
  · show Differentiable ℝ (fun y : W ↦ P.LT • (dnW 0 - (y.1 1) • dnW 2))
    intro y
    exact (((differentiableAt_const _).sub ((hd_n1 y).smul (differentiableAt_const (dnW 2)))).const_smul P.LT :)
  · show Differentiable ℝ (fun y : W ↦ P.L2 • dnW 1)
    exact differentiable_const _
  · show Differentiable ℝ (fun y : W ↦ P.L3 • dnW 2)
    exact differentiable_const _

theorem differentiable_w2 {f g : W → EndForm 1} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    Differentiable ℝ (fun y ↦ w2 (f y) (g y)) := by
  intro y
  have := DifferentiableAt.pairedWedge (μ := fun _ : W ↦ ContinuousLinearMap.mul ℝ ℝ) (differentiableAt_const _)
    (hf y) (hg y)
  simpa only [w2, ContinuousAlternatingMap.wedge_def] using this

end EGM9
end Approx
end EinsteinSmallDiameter
