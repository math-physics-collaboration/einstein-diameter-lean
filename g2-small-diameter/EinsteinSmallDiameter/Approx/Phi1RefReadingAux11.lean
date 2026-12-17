import EinsteinSmallDiameter.Approx.Phi1RefReadingAux10

/-!
# Phi1RefReadingAux11: explicit scaled reading of `m̃ φ₁` in a compact-part chart
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem reading_phi1X_cpt (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ ball (atlasC AH i) (atlasρ AH i)) {κ s ρ' : ℝ} (hκ : 0 < κ) (hκl : κ ≤ atlasρ AH i / 2)
    (hs : 0 < s) (hρ : P.gs * κ = ρ' * s) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (cptChart P AH n₀ i a κ s) (Scales.mt P • phi1X P AH) p =
      (Scales.mt P * P.gs) • QS (s * P.LT / (P.L2 * P.L3)) ρ'
        (fun q ↦ Ycf AH i (CoreCorrectionAux.muForm AH 1).val a κ q)
        (fun q ↦ Ycf AH i (CoreCorrectionAux.muForm AH 2).val a κ q)
        (fun q ↦ Ycf AH i (psiY AH) a κ q) p := by
  have hL := fun j ↦ reading_lam_chart P AH n₀ i ha hκ hκl hp (s := s) j
  have hgs := P.gs_pos.ne'
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set M1 := Ycf AH i (CoreCorrectionAux.muForm AH 1).val a κ p with hM1
  set M2 := Ycf AH i (CoreCorrectionAux.muForm AH 2).val a κ p with hM2
  set Ps := Ycf AH i (psiY AH) a κ p with hPs
  have hsum : chartReading (cptChart P AH n₀ i a κ s) (Scales.mt P • phi1X P AH) p =
      (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) •
          ContinuousAlternatingMap.wedge M1 (ContinuousAlternatingMap.wedge (lamS c 2 p) (lamS c 0 p)) +
        (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) •
          ContinuousAlternatingMap.wedge M2 (ContinuousAlternatingMap.wedge (lamS c 0 p) (lamS c 1 p)) +
        (Scales.mt P * (P.gs ^ 4 * κ ^ 3)) • Ps := by
    unfold phi1X
    simp only [chartReading_smul, chartReading_add, chartReading_wedge, hL,
      reading_YFX_cpt P AH n₀ i ha hκ hκl _ hp]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, hM1, hM2, hPs,
      Ycf, pow_one]
    module
  have e1 : s⁻¹ ^ 3 * (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) = (Scales.mt P * P.gs) * (-2 * ρ') := by
    have : κ = ρ' * s / P.gs := by field_simp; linarith
    rw [this]; field_simp
  have e2 : s⁻¹ ^ 3 * (Scales.mt P * (P.gs ^ 4 * κ ^ 3)) = (Scales.mt P * P.gs) * ρ' ^ 3 := by
    have : κ = ρ' * s / P.gs := by field_simp; linarith
    rw [this]; field_simp
  rw [hsum, smul_add, smul_add, smul_smul, smul_smul, smul_smul, e1, e2]
  simp only [QS, lamS, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
    ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left, hM1, hM2, hPs]
  module

end Phi1RR2
end Approx
end EinsteinSmallDiameter
