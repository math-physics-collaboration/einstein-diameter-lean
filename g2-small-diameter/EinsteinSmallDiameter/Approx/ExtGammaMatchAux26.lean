import EinsteinSmallDiameter.Approx.ExtGammaMatchAux25

/-!
# `ExtGammaMatchAux26`: `d Γ_i = 0` and `d γ_A = m̃ Σ_i dζ_i ∧ Γ_i`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem dwedge_lam (P : Params) (a b : Fin 3) (hab : (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) (w : W) :
    extDeriv (fun y : W ↦ w2 (lamEnd P a y.1) (lamEnd P b y.1)) w = 0 := by
  have hd : DifferentiableAt ℝ (fun y : W ↦ w2 (lamEnd P a y.1) (lamEnd P b y.1)) w :=
    differentiable_w2 (differentiable_lamEnd P a) (differentiable_lamEnd P b) w
  ext m
  have hm : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
  rw [hm, dform2_applyW _ w hd]
  simp only [ExtGammaMatch.w2_apply]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [lamEnd_apply1, lamEnd_apply2]
  · simp (disch := fun_prop) [lamEnd_apply2, lamEnd_apply0, fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_add, fd_n1]
    ring
  · simp (disch := fun_prop) [lamEnd_apply1, lamEnd_apply0, fderiv_fun_mul, fderiv_fun_sub, fderiv_fun_add, fd_n1]
    ring

theorem extDeriv_W2 (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) : extDeriv (fun y => ExtGammaMatch.W2 j y) z = 0 := by
  have h0 : sqNorm z ≠ 0 := by linarith
  exact ExtGammaMatch.alt3_eq_zero _ (fun p ↦ ExtGammaMatch.Fv p z) (ExtGammaMatch.frame_indep z h0)
    (ExtGammaMatch.dW2_012 j z hz) (ExtGammaMatch.dW2_013 j z hz) (ExtGammaMatch.dW2_023 j z hz)
    (ExtGammaMatch.dW2_123 j z hz)

theorem differentiableAt_snd_pull {k : ℕ} (η : C2 → C2 [⋀^Fin k]→L[ℝ] ℝ) (w : W) (hη : DifferentiableAt ℝ η w.2) :
    DifferentiableAt ℝ (fun q : W ↦ (η q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2)) w := by
  have h1 : DifferentiableAt ℝ (fun q : W ↦ η q.2) w := DifferentiableAt.comp w hη differentiable_snd.differentiableAt
  exact (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ E3 C2)).differentiableAt.comp w h1

theorem endWTN_closed (j : Fin 3) (n : E3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun q : W ↦ endWTN j q.2) (n, z) = 0 := by
  have e : (fun q : W ↦ endWTN j q.2) =
      fun q : W ↦ (ExtGammaMatch.W2 j q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) :=
    funext fun q ↦ ExtGammaMatch.endWTN_eq j q.2
  rw [e]
  have hdiff : DifferentiableAt ℝ (fun y => ExtGammaMatch.W2 j y) ((ContinuousLinearMap.snd ℝ E3 C2) (n, z)) :=
    ExtGammaMatch.differentiableAt_W2 j z hz
  have this : extDeriv (fun q : W ↦ (ExtGammaMatch.W2 j q.2).compContinuousLinearMap
      (ContinuousLinearMap.snd ℝ E3 C2)) (n, z) =
      (extDeriv (fun y ↦ ExtGammaMatch.W2 j y) z).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) :=
    (ContinuousLinearMap.snd ℝ E3 C2).extDeriv_pullback hdiff
  rw [this, extDeriv_W2 j z hz]
  ext m; simp

end EGM9
end Approx
end EinsteinSmallDiameter
