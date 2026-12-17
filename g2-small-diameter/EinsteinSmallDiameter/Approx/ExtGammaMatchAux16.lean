import EinsteinSmallDiameter.Approx.ExtGammaMatchAux15

/-!
# `ExtGammaMatchAux16`: `endBetaPsi_readU`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem ccl_smul_snd {k : ℕ} (c : ℝ) (a : C2 [⋀^Fin k]→L[ℝ] ℝ) :
    (c • a).compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) =
      c • a.compContinuousLinearMap (ContinuousLinearMap.snd ℝ E3 C2) := by
  ext v; simp

theorem sq_gt_two (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    2 < sqNorm (ghF P north x₀ ψ₀ s (wProj v)) := by
  have hw : ‖wProj v‖ < 1 := (prc_wProj_norm_le v).trans_lt (by simpa using hv)
  rw [sqNorm_ghF' P AH north x₀ ψ₀ s hi h hw]
  have := norm_xw_gt P AH north x₀ ψ₀ s hi h hw
  linarith

theorem kappa_scale (P : Params) {s : ℝ} (hs : 0 < s) (k : ℕ) :
    s⁻¹ ^ k * ghκ P s ^ k = (1 / (8 * P.gs)) ^ k := by
  have := P.gs_pos
  unfold ghκ
  rw [← mul_pow]; congr 1; field_simp

theorem read_betaPsi (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {v : E7} (hv : v ∈ ball (0 : E7) 1) :
    ghReadW P n₀ north x₀ ψ₀ s (fun w : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w.2) v =
      (Scales.mt P * P.gs ^ 2 / 64) • BHat P north x₀ s v := by
  have hz := sq_gt_two P AH north x₀ ψ₀ s hi h hv
  rw [read_snd' P AH n₀ north x₀ ψ₀ s hi h (fun w : W ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w.2)
    (fun z ↦ (Scales.mt P * P.gs ^ 4) • ExtGammaMatch.bt z) hv (by
      show (Scales.mt P * P.gs ^ 4) • endBetaPsi (ghF P north x₀ ψ₀ s (wProj v)) = _
      rw [ExtGammaMatch.endBetaPsi_eq _ hz, ccl_smul_snd]), ccl_smul,
    bt_comp P AH north x₀ ψ₀ s hi h hv, smul_smul, smul_smul]
  congr 1
  have hs := h.1
  have hg := P.gs_pos
  have h2 := kappa_scale P hs 2
  have : s⁻¹ ^ 2 * (Scales.mt P * P.gs ^ 4) * ghκ P s ^ 2 = Scales.mt P * P.gs ^ 4 * (s⁻¹ ^ 2 * ghκ P s ^ 2) := by ring
  rw [this, h2]
  field_simp
  ring

/-- **`endBetaPsi_readU` (X2).** `|m̃g_s⁴β_Ψ|` reads `≲ m̃ r²`, `r = g_s|x₀|`, with three derivatives. -/
theorem endBetaPsi_readU_X2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi →
    EndReadU P n₀ north x₀ ψ₀ s (k := 2) (fun w ↦ (Scales.mt P * P.gs ^ 4) • endBetaPsi w.2) 3
      (C * Scales.mt P * (P.gs * ‖x₀‖) ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := jb_BHat
  refine ⟨6 * C / 64, by positivity, fun P AH n₀ north x₀ ψ₀ s hi h ↦ ?_⟩
  have hm := mt_nonneg' P
  have hg := P.gs_pos
  have hB := (hC P AH north x₀ ψ₀ s hi h).smul_const isOpen_ball (Scales.mt P * P.gs ^ 2 / 64)
  refine endReadU_of_JB P n₀ north x₀ ψ₀ s _ _ _ _ (by positivity) ?_
    (fun v hv ↦ read_betaPsi P AH n₀ north x₀ ψ₀ s hi h hv) hB
  rw [abs_of_nonneg (by positivity)]
  exact le_of_eq (by ring)

end EGM9
end Approx
end EinsteinSmallDiameter
