import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Approx.AtlasPartsAux4

/-!
# `ChartNormJets`: jets of a composition `Θ ∘ a` through a compact set (single function)
-/

open Metric Set
open scoped NNReal ENNReal ContDiff

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Existence AtlasPartsAux4

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem cn_nrm_apply2 {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] (T : A →L[ℝ] B →L[ℝ] C) (x : A) (y : B) :
    ‖T x y‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  calc ‖T x y‖ ≤ ‖T x‖ * ‖y‖ := (T x).le_opNorm y
    _ ≤ (‖T‖ * ‖x‖) * ‖y‖ := by gcongr; exact T.le_opNorm x

set_option maxSynthPendingDepth 3 in
theorem cn_comp_jets {Θ : V → W} {P K : Set V} (hP : IsOpen P) (hΘ : ContDiffOn ℝ 3 Θ P)
    (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧ ∀ {s : Set E}, IsOpen s → ∀ {a : E → V},
      ContDiffOn ℝ 2 a s → (∀ y ∈ s, a y ∈ K) → ∀ x ∈ s,
      ‖Θ (a x)‖ ≤ M0 ∧ ‖fderiv ℝ (fun z => Θ (a z)) x‖ ≤ M1 * ‖fderiv ℝ a x‖ ∧
      ∀ e e', ‖fderiv ℝ (fderiv ℝ (fun z => Θ (a z))) x e e'‖ ≤
        M1 * ‖fderiv ℝ (fderiv ℝ a) x e e'‖ + M2 * (‖fderiv ℝ a x e‖ * ‖fderiv ℝ a x e'‖) := by
  have hT1 : ContDiffOn ℝ 2 (fderiv ℝ Θ) P := hΘ.fderiv_of_isOpen hP (by norm_num)
  have hT2 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ Θ)) P := hT1.fderiv_of_isOpen hP (by norm_num)
  obtain ⟨M0, hM0, hm0⟩ := apa4_bdd ((hΘ.continuousOn).mono hKP) hK
  obtain ⟨M1, hM1, hm1⟩ := apa4_bdd ((hT1.continuousOn).mono hKP) hK
  obtain ⟨M2, hM2, hm2⟩ := apa4_bdd ((hT2.continuousOn).mono hKP) hK
  refine ⟨M0, M1, M2, hM0, hM1, hM2, ?_⟩
  intro s hs a ha haK x hx
  obtain ⟨hfa, hXa⟩ := apa4_jets hP hΘ hs ha (fun y hy => hKP (haK y hy)) hx
  refine ⟨hm0 _ (haK x hx), ?_, ?_⟩
  · rw [(hfa x hx).fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    exact hm1 _ (haK x hx)
  · intro e e'
    have hga : fderiv ℝ (fderiv ℝ (fun z => Θ (a z))) x = _ := hXa.fderiv
    rw [hga]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine ((fderiv ℝ Θ (a x)).le_opNorm _).trans ?_
      gcongr
      exact hm1 _ (haK x hx)
    · refine (cn_nrm_apply2 _ _ _).trans ?_
      have := hm2 _ (haK x hx)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right this (by positivity)

end ChartNorm
end Approx
end EinsteinSmallDiameter
