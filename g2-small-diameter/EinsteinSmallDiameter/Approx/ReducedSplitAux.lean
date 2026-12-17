import EinsteinSmallDiameter.Approx.ReducedPartsAux

/-!
# Helpers for `ReducedSplit.lean`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ReducedSplitAux

/-- Abstract integral of the extra term of `rb''`: with the volume bound `μ{ρ ≤ sL} ≤ C₁s²`,
`∫ τ·1_{ρ ≤ θ}·(ρ/L)^{-1/3} dμ ≤ τ (θ/L)^{2/3} (1 + C₁)`. (On `{ρ ≤ θ}`,
`(ρ/L)^{-1/3} ≤ (θ/L)^{2/3}(ρ/L)^{-1}`, and the layer cake for `δ = -1`.) -/
theorem red_early_abs {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ρ : X → ℝ} (hρ : Measurable ρ) {L C₁ τ θ : ℝ} (hL : 0 < L) (hθ : 0 < θ) (hτ : 0 ≤ τ)
    (hpos : ∀ x, 0 < ρ x) (hle : ∀ x, ρ x ≤ L)
    (hmeas : ∀ s ∈ Ioc (0 : ℝ) 1, μ {x | ρ x ≤ s * L} ≤ ENNReal.ofReal (C₁ * s ^ 2)) :
    ∫⁻ x, ENNReal.ofReal (τ * (if ρ x ≤ θ then 1 else 0) * (ρ x / L) ^ (-1 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (τ * (θ / L) ^ (2 / 3 : ℝ) * (1 + C₁ * |(-1 : ℝ)| / (2 + (-1 : ℝ)))) := by
  have hρL : ∀ x, 0 < ρ x / L := fun x => div_pos (hpos x) hL
  have hw := Existence.lintegral_rpow_le_of_meas_le μ hρ hL hpos hle (δ := -1) (C₁ := C₁)
    (by norm_num) (by norm_num) hmeas
  have hC : 0 ≤ C₁ := by
    have h := hmeas 1 ⟨one_pos, le_rfl⟩
    have h1 : μ {x | ρ x ≤ 1 * L} = 1 := by
      have : {x | ρ x ≤ 1 * L} = univ := by ext x; simp [hle x]
      rw [this]; simp
    rw [h1] at h
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)] at h
    simp at h
  have hθL : 0 < θ / L := div_pos hθ hL
  have hpt : ∀ x, ENNReal.ofReal (τ * (if ρ x ≤ θ then 1 else 0) * (ρ x / L) ^ (-1 / 3 : ℝ)) ≤
      ENNReal.ofReal (τ * (θ / L) ^ (2 / 3 : ℝ)) * ENNReal.ofReal ((ρ x / L) ^ (-1 : ℝ)) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · have h1 : (ρ x / L) ^ (-1 / 3 : ℝ) = (ρ x / L) ^ (2 / 3 : ℝ) * (ρ x / L) ^ (-1 : ℝ) := by
        rw [← Real.rpow_add (hρL x)]; norm_num
      have h2 : (ρ x / L) ^ (2 / 3 : ℝ) ≤ (θ / L) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow (hρL x).le (div_le_div_of_nonneg_right h hL.le) (by norm_num)
      have h3 : 0 ≤ (ρ x / L) ^ (-1 : ℝ) := Real.rpow_nonneg (hρL x).le _
      rw [h1, mul_one]
      calc τ * ((ρ x / L) ^ (2 / 3 : ℝ) * (ρ x / L) ^ (-1 : ℝ))
          = τ * (ρ x / L) ^ (2 / 3 : ℝ) * (ρ x / L) ^ (-1 : ℝ) := by ring
        _ ≤ τ * (θ / L) ^ (2 / 3 : ℝ) * (ρ x / L) ^ (-1 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hτ) h3
    · simp only [mul_zero, zero_mul]
      have := Real.rpow_nonneg hθL.le (2 / 3 : ℝ)
      have h3 : 0 ≤ (ρ x / L) ^ (-1 : ℝ) := Real.rpow_nonneg (hρL x).le _
      positivity
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (τ * (θ / L) ^ (2 / 3 : ℝ)) * ENNReal.ofReal ((ρ x / L) ^ (-1 : ℝ)) ∂μ :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (τ * (θ / L) ^ (2 / 3 : ℝ)) * ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ (-1 : ℝ)) ∂μ :=
        lintegral_const_mul _ (((hρ.div_const L).pow_const _).ennreal_ofReal)
    _ ≤ ENNReal.ofReal (τ * (θ / L) ^ (2 / 3 : ℝ)) *
          ENNReal.ofReal (1 + C₁ * |(-1 : ℝ)| / (2 + (-1 : ℝ))) := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by have := Real.rpow_nonneg hθL.le (2 / 3 : ℝ); positivity)]

end ReducedSplitAux
end Approx
end EinsteinSmallDiameter
