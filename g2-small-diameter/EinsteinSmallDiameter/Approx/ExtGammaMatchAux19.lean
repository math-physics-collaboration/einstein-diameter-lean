import EinsteinSmallDiameter.Approx.ExtGammaMatchAux18

/-!
# `ExtGammaMatchAux19`: `dEndBetaPsi_readU`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem psiDiff_eq (z : C2) :
    ExtGammaMatch.psiP2 z - ExtGammaMatch.psiL2 z =
      (-8 : ℝ) • ExtGammaMatch.aC 0 z + (4 : ℝ) • ExtGammaMatch.aC 1 z + (4 : ℝ) • ExtGammaMatch.aC 2 z := by
  unfold ExtGammaMatch.psiP2 ExtGammaMatch.psiL2
  ext v
  simp
  ring

theorem read_dbetaPsi (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s
      (fun w : W ↦ extDeriv (fun w' : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w) v =
      (Scales.mt P * P.gs / 512) •
        ((-8 : ℝ) • aHat P north x₀ s 0 v + (4 : ℝ) • aHat P north x₀ s 1 v + (4 : ℝ) • aHat P north x₀ s 2 v) := by
  have hz := sq_gt_two P AH north x₀ ψ₀ s hi h hv
  have hfo : ∀ w : W, 2 < sqNorm w.2 → extDeriv (fun w' : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w =
      ((Scales.mt P * P.gs ^ 4) • (ExtGammaMatch.psiP2 w.2 - ExtGammaMatch.psiL2 w.2)).compContinuousLinearMap
        (ContinuousLinearMap.snd ℝ E3 C2) := by
    intro w hw
    have e : (fun w' : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) =
        (Scales.mt P * P.gs ^ 4) • (fun w' : W ↦ endBetaPsi w'.2) := rfl
    rw [e, TauCeti.extDeriv_smul_field (Scales.mt P * P.gs ^ 4) (fun w' : W ↦ endBetaPsi w'.2)]
    have := ExtGammaMatch.endPsiDiff_exact_X2 w.1 w.2 hw
    simp only [Prod.mk.eta] at this
    rw [this, ccl_smul_snd, ExtGammaMatch.endPsiP_eq _ hw, ExtGammaMatch.endPsiL_eq _ hw]
    ext m
    simp
  rw [read_snd' P AH n₀ north x₀ ψ₀ s hi h _
    (fun z ↦ (Scales.mt P * P.gs ^ 4) • (ExtGammaMatch.psiP2 z - ExtGammaMatch.psiL2 z)) hv (hfo _ hz), ccl_smul,
    psiDiff_eq, ccl_add, ccl_add, ccl_smul, ccl_smul, ccl_smul, aC_comp P AH north x₀ ψ₀ s hi h hv,
    aC_comp P AH north x₀ ψ₀ s hi h hv, aC_comp P AH north x₀ ψ₀ s hi h hv]
  have hs := h.1
  have hg := P.gs_pos
  have h3 := kappa_scale P hs 3
  have e : s⁻¹ ^ 3 * (Scales.mt P * P.gs ^ 4 * ghκ P s ^ 3) = Scales.mt P * P.gs / 512 := by
    have : s⁻¹ ^ 3 * (Scales.mt P * P.gs ^ 4 * ghκ P s ^ 3) = Scales.mt P * P.gs ^ 4 * (s⁻¹ ^ 3 * ghκ P s ^ 3) := by ring
    rw [this, h3]; field_simp; ring
  simp only [smul_add, smul_smul]
  rw [← e]
  module

theorem dEndBetaPsi_readU_X2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
    EndReadU P n₀ north x₀ ψ₀ s (k := 3)
      (fun w ↦ extDeriv (fun w' : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w'.2) w) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖)) := by
  obtain ⟨C, hC0, hC⟩ := jb_aHat
  refine ⟨6 * (16 * C) / 512, by positivity, fun P AH n₀ north x₀ ψ₀ s hi h ↦ ?_⟩
  have hm := mt_nonneg' P
  have hg := P.gs_pos
  have hx1 := one_le_norm_x0 P AH north x₀ s hi h
  have t := (((((hC P AH north x₀ ψ₀ s hi h 0).smul_const isOpen_ball (-8 : ℝ)).add isOpen_ball
    ((hC P AH north x₀ ψ₀ s hi h 1).smul_const isOpen_ball (4 : ℝ))).add isOpen_ball
    ((hC P AH north x₀ ψ₀ s hi h 2).smul_const isOpen_ball (4 : ℝ)))).smul_const isOpen_ball
      (Scales.mt P * P.gs / 512)
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) ?_
    (fun v hv ↦ read_dbetaPsi P AH n₀ north x₀ ψ₀ s hi h hv) t
  rw [abs_of_nonneg (by positivity)]
  have e1 : |(-8 : ℝ)| = 8 := by norm_num
  rw [e1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact le_of_eq (by ring)

end EGM9
end Approx
end EinsteinSmallDiameter
