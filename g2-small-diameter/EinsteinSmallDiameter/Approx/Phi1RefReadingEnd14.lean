import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd1

/-!
# Phi1RefReadingEnd14: the explicit scaled reading of `m̃ φ₁` in the unwrapped end chart
`s⁻³ chartReading (m̃ φ₁) = (m̃ g_s) • QS c (1/8) (Yend μ₁) (Yend μ₂) (Yend Ψ)` (the compact formula, with the readings
`Yend` of `μ_i` and `Ψ` divided by `κ`, `κ³`).
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem reading_phi1X_end (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ) (h : GHPt P AH north x₀ s hi) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (Scales.mt P • phi1X P AH) p =
      (Scales.mt P * P.gs) • QS (s * P.LT / (P.L2 * P.L3)) (1 / 8)
        (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 1).val q)
        (fun q ↦ Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 2).val q)
        (fun q ↦ Yend P AH north x₀ ψ₀ s (psiY AH) q) p := by
  have hL := fun j ↦ reading_lam_end P AH n₀ north x₀ ψ₀ s hi h hp j
  have hgs := P.gs_pos.ne'
  have hκ := (ghκ_pos P h.1).ne'
  have hs := h.1
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set κ := ghκ P s with hκdef
  set M1 := Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 1).val p with hM1
  set M2 := Yend P AH north x₀ ψ₀ s (CoreCorrectionAux.muForm AH 2).val p with hM2
  set Ps := Yend P AH north x₀ ψ₀ s (psiY AH) p with hPs
  have hsum : chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (Scales.mt P • phi1X P AH) p =
      (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) •
          ContinuousAlternatingMap.wedge M1 (ContinuousAlternatingMap.wedge (lamS c 2 p) (lamS c 0 p)) +
        (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) •
          ContinuousAlternatingMap.wedge M2 (ContinuousAlternatingMap.wedge (lamS c 0 p) (lamS c 1 p)) +
        (Scales.mt P * (P.gs ^ 4 * κ ^ 3)) • Ps := by
    unfold phi1X
    simp only [chartReading_smul, chartReading_add, chartReading_wedge, hL,
      reading_YFX_end P AH n₀ north x₀ ψ₀ s hi h _ hp]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, hM1, hM2, hPs,
      pow_one]
    module
  have hκρ : κ = (1 / 8) * s / P.gs := by
    have := ghκ_rho P s
    field_simp; linarith
  have e1 : s⁻¹ ^ 3 * (Scales.mt P * (-2 * P.gs ^ 2 * κ * s * s)) = (Scales.mt P * P.gs) * (-2 * (1 / 8)) := by
    rw [hκρ]; field_simp
  have e2 : s⁻¹ ^ 3 * (Scales.mt P * (P.gs ^ 4 * κ ^ 3)) = (Scales.mt P * P.gs) * (1 / 8) ^ 3 := by
    rw [hκρ]; field_simp
  rw [hsum, smul_add, smul_add, smul_smul, smul_smul, smul_smul, e1, e2]
  simp only [QS, lamS, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right,
    ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left, hM1, hM2, hPs]
  module

end Phi1RR2
end Approx
end EinsteinSmallDiameter
