import Mathlib.Analysis.Normed.Module.Alternating.Curry
import EinsteinSmallDiameter.Existence.Pointwise
import EinsteinSmallDiameter.G2.E7Basic

/-!
# `ChartNormBil`: the continuous bilinear evaluation `Alt 2^7 → (ℝ⁷ → ℝ⁷ → ℝ⁷)`
-/

open scoped ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Existence

noncomputable def bil1 : Alt 2 →L[ℝ] (E7 →L[ℝ] E7 →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E7 (Alt 1) (E7 →L[ℝ] ℝ)
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (ι := Fin 1) 0).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
    (ContinuousAlternatingMap.curryLeftLI (n := 1) (𝕜 := ℝ) (E := E7) (F := ℝ)).toContinuousLinearMap

theorem bil1_apply (om : Alt 2) (x y : E7) : bil1 om x y = om ![x, y] := by
  have h1 := ContinuousAlternatingMap.curryLeft_apply_apply om x (fun _ : Fin 1 => y)
  have h2 : (Matrix.vecCons x (fun _ : Fin 1 => y) : Fin 2 → E7) = ![x, y] := by
    ext i; fin_cases i <;> rfl
  rw [h2] at h1
  rw [← h1]
  rfl

noncomputable def Bil : (Fin 7 → Alt 2) →L[ℝ] (E7 →L[ℝ] E7 →L[ℝ] E7) :=
  ∑ a : Fin 7, ((ContinuousLinearMap.compL ℝ E7 (E7 →L[ℝ] ℝ) (E7 →L[ℝ] E7)
    ((StrongDual.smulRightL ℝ E7 E7).flip (E7.e a))).comp (bil1.comp (ContinuousLinearMap.proj a)))

theorem Bil_apply (om : Fin 7 → Alt 2) (x y : E7) : Bil om x y = E7.ofFun (fun a => om a ![x, y]) := by
  refine E7.ext fun b => ?_
  simp [Bil, bil1_apply, ContinuousLinearMap.sum_apply]

end ChartNorm
end Approx
end EinsteinSmallDiameter
