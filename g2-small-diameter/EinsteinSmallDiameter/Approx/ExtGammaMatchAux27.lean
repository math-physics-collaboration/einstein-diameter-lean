import EinsteinSmallDiameter.Approx.ExtGammaMatchAux26

/-!
# `ExtGammaMatchAux27`: `d Γ_i = 0` and `d γ_A = m̃ Σ_i alt(dζ_i ⊗ Γ_i)`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem differentiable_zeta (P : Params) (i : Fin 3) : Differentiable ℝ (fun y : W ↦ zeta P y.2 i) := by
  have hx : ∀ m : Fin 3, Differentiable ℝ (fun y : W ↦ xh y.2 m) := fun m ↦
    (ExtGammaMatch.hd_xh m).comp differentiable_snd
  have hX : ∀ a : Fin 3, Differentiable ℝ (fun y : W ↦ endX P y.2 a) := fun a ↦ by
    unfold endX Xt
    fin_cases a <;> simp <;> exact (hx _).const_mul _
  fin_cases i <;> simp only [zeta] <;> simp <;> fun_prop

theorem dGamF_zero (P : Params) (i : Fin 3) (w : W) (hz : 2 < sqNorm w.2) :
    extDeriv (fun y : W ↦ GamF P y.1 y.2 i) w = 0 := by
  have hd1 : DifferentiableAt ℝ (fun y : W ↦ w2 (lamEnd P (i + 1) y.1) (lamEnd P (i + 2) y.1)) w :=
    differentiable_w2 (differentiable_lamEnd P _) (differentiable_lamEnd P _) w
  have hd2 : DifferentiableAt ℝ (fun y : W ↦ endWTN i y.2) w := by
    have e : (fun y : W ↦ endWTN i y.2) = fun q : W ↦
        (ExtGammaMatch.W2 i q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) :=
      funext fun q ↦ ExtGammaMatch.endWTN_eq i q.2
    rw [e]
    exact differentiableAt_snd_pull _ w (ExtGammaMatch.differentiableAt_W2 i w.2 hz)
  have e : (fun y : W ↦ GamF P y.1 y.2 i) =
      (fun y : W ↦ w2 (lamEnd P (i + 1) y.1) (lamEnd P (i + 2) y.1)) + (P.gs ^ 2) • (fun y : W ↦ endWTN i y.2) := rfl
  have hd3 : DifferentiableAt ℝ ((P.gs ^ 2) • (fun y : W ↦ endWTN i y.2)) w := hd2.const_smul (P.gs ^ 2)
  rw [e, extDeriv_add hd1 hd3, extDeriv_smul]
  have h1 : extDeriv (fun y : W ↦ w2 (lamEnd P (i + 1) y.1) (lamEnd P (i + 2) y.1)) w = 0 := by
    fin_cases i
    · exact dwedge_lam P _ _ (Or.inl ⟨rfl, rfl⟩) w
    · exact dwedge_lam P _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)) w
    · exact dwedge_lam P _ _ (Or.inr (Or.inr ⟨rfl, rfl⟩)) w
  have h2 : extDeriv (fun y : W ↦ endWTN i y.2) w = 0 := by
    have := endWTN_closed i w.1 w.2 hz
    simpa using this
  rw [h1, h2]; simp

theorem dGammaA_eq (P : Params) (w : W) (hz : 2 < sqNorm w.2) :
    extDeriv (fun y : W ↦ endGammaA P y.1 y.2) w =
      Scales.mt P • ∑ i : Fin 3, ContinuousAlternatingMap.alternatizeUncurryFin
        ((fderiv ℝ (fun y : W ↦ zeta P y.2 i) w).smulRight (GamF P w.1 w.2 i)) := by
  have hG : ∀ i : Fin 3, DifferentiableAt ℝ (fun y : W ↦ GamF P y.1 y.2 i) w := fun i ↦ by
    have hd1 : DifferentiableAt ℝ (fun y : W ↦ w2 (lamEnd P (i + 1) y.1) (lamEnd P (i + 2) y.1)) w :=
      differentiable_w2 (differentiable_lamEnd P _) (differentiable_lamEnd P _) w
    have hd2 : DifferentiableAt ℝ (fun y : W ↦ endWTN i y.2) w := by
      have e : (fun y : W ↦ endWTN i y.2) = fun q : W ↦
          (ExtGammaMatch.W2 i q.2).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) :=
        funext fun q ↦ ExtGammaMatch.endWTN_eq i q.2
      rw [e]
      exact differentiableAt_snd_pull _ w (ExtGammaMatch.differentiableAt_W2 i w.2 hz)
    exact hd1.add (hd2.const_smul (P.gs ^ 2) : DifferentiableAt ℝ ((P.gs ^ 2) • (fun y : W ↦ endWTN i y.2)) w)
  have e : (fun y : W ↦ endGammaA P y.1 y.2) = Scales.mt P •
      (((fun y : W ↦ zeta P y.2 0) • (fun y : W ↦ GamF P y.1 y.2 0) +
        (fun y : W ↦ zeta P y.2 1) • (fun y : W ↦ GamF P y.1 y.2 1)) +
        (fun y : W ↦ zeta P y.2 2) • (fun y : W ↦ GamF P y.1 y.2 2)) := by
    funext y; exact endGammaA_eq P y.1 y.2
  have hs : ∀ i : Fin 3, DifferentiableAt ℝ ((fun y : W ↦ zeta P y.2 i) • (fun y : W ↦ GamF P y.1 y.2 i)) w :=
    fun i ↦ (differentiable_zeta P i w).smul (hG i)
  rw [e, extDeriv_smul, extDeriv_add ((hs 0).add (hs 1)) (hs 2), extDeriv_add (hs 0) (hs 1),
    TauCeti.extDeriv_function_smul (differentiable_zeta P 0 w) (hG 0),
    TauCeti.extDeriv_function_smul (differentiable_zeta P 1 w) (hG 1),
    TauCeti.extDeriv_function_smul (differentiable_zeta P 2 w) (hG 2),
    dGamF_zero P 0 w hz, dGamF_zero P 1 w hz, dGamF_zero P 2 w hz]
  simp [Fin.sum_univ_three, add_assoc]

end EGM9
end Approx
end EinsteinSmallDiameter
