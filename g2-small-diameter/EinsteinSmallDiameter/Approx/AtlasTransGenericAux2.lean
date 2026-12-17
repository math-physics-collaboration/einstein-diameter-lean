import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.ShellReduce

/-!
# Transitions between raw charts: unit-scale rescaling (R2; for `raw_lift_jets`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Rescaling of a reading on `B(0, 2c₀)` to the unit ball: `ω p = u³ f(2c₀ p)`, `c₀ ≤ u ≤ 4 max(1, c₀)`. -/
theorem atg_scale {c₀ A u : ℝ} (hc : 0 < c₀) (hA : 0 < A) (hu0 : c₀ ≤ u) (hu1 : u ≤ 4 * max 1 c₀)
    {f : E7 → Alt 3} (hcd : ContDiffOn ℝ 3 f (ball (0 : E7) (2 * c₀)))
    (hb : holderENormOn 3 0 (ball (0 : E7) (2 * c₀)) f ≤ ENNReal.ofReal A)
    (hp : ∀ p ∈ ball (0 : E7) (2 * c₀), IsPositive (f p) ∧ ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (f p) v‖ ^ 2) :
    ContDiffOn ℝ 3 (fun p => u ^ 3 • f ((2 * c₀) • p)) (ball (0 : E7) 1) ∧
    holderENormOn 3 0 (ball (0 : E7) 1) (fun p => u ^ 3 • f ((2 * c₀) • p)) ≤
      ENNReal.ofReal (512 * max 1 c₀ ^ 6 * A * (1 + c₀⁻¹ ^ 2)) ∧
    ∀ p ∈ ball (0 : E7) 1, IsPositive (u ^ 3 • f ((2 * c₀) • p)) ∧ ∀ v : E7,
      (512 * max 1 c₀ ^ 6 * A * (1 + c₀⁻¹ ^ 2))⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (u ^ 3 • f ((2 * c₀) • p)) v‖ ^ 2 := by
  have hl : 0 < 2 * c₀ := by positivity
  have hu : 0 < u := lt_of_lt_of_le hc hu0
  have hm : ∀ p ∈ ball (0 : E7) 1, (2 * c₀) • p ∈ ball (0 : E7) (2 * c₀) := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hl.le]
    nlinarith
  set M : ℝ := max 1 c₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hcM : c₀ ≤ M := le_max_right _ _
  have hApos : 0 < 512 * M ^ 6 * A * (1 + c₀⁻¹ ^ 2) := by positivity
  try simp only [← hM]
  refine ⟨?_, ?_, fun p hp1 => ?_⟩
  · exact (hcd.comp (contDiff_const_smul (2 * c₀)).contDiffOn hm).const_smul (u ^ 3)
  · have e : (fun p => u ^ 3 • f ((2 * c₀) • p)) = u ^ 3 • (fun p => f ((2 * c₀) • p)) := rfl
    rw [e]
    have h1 := holderENormOn_comp_smul 3 0 (lam := 2 * c₀) (c := 1) hl f
    rw [mul_one] at h1
    have hmax : max 1 ((2 * c₀) ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ))) ≤ 8 * M ^ 3 := by
      have h8 : 1 ≤ 8 * M ^ 3 := by nlinarith [pow_le_pow_left₀ zero_le_one hM1 3, one_le_pow₀ hM1 (n := 3)]
      refine max_le h8 ?_
      simp only [Nat.cast_ofNat, NNReal.coe_zero, add_zero]
      rw [show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have := pow_le_pow_left₀ hl.le (show 2 * c₀ ≤ 2 * M by linarith) 3
      nlinarith
    calc _ ≤ ENNReal.ofReal (u ^ 3) * holderENormOn 3 0 (ball (0 : E7) 1) (fun p => f ((2 * c₀) • p)) :=
          apa_holder_smul 3 0 _ _ (by positivity)
      _ ≤ ENNReal.ofReal (u ^ 3) * (ENNReal.ofReal (8 * M ^ 3) * ENNReal.ofReal A) := by
          gcongr
          refine h1.trans ?_
          gcongr
      _ = ENNReal.ofReal (u ^ 3 * ((8 * M ^ 3) * A)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h64 : u ^ 3 ≤ 64 * M ^ 3 := by
            have := pow_le_pow_left₀ hu.le hu1 3
            nlinarith
          have hq : 0 ≤ c₀⁻¹ ^ 2 := by positivity
          have hMM : 1 ≤ M ^ 3 := one_le_pow₀ hM1
          have hMM6 : M ^ 6 = M ^ 3 * M ^ 3 := by ring
          calc u ^ 3 * (8 * M ^ 3 * A) ≤ 64 * M ^ 3 * (8 * M ^ 3 * A) := by gcongr
            _ = 512 * M ^ 6 * A := by rw [hMM6]; ring
            _ ≤ _ := by nlinarith [mul_pos (pow_pos (by linarith : (0:ℝ) < M) 6) hA]
  · obtain ⟨hpos, hlow⟩ := hp _ (hm p hp1)
    refine ⟨csAux_isPositive_smul hpos hu.ne', fun v => ?_⟩
    rw [apa_frame_smul hpos hu, mul_pow]
    have h1 := hlow v
    have hinv : (512 * M ^ 6 * A * (1 + c₀⁻¹ ^ 2))⁻¹ ≤ u ^ 2 * A⁻¹ := by
      rw [inv_le_comm₀ hApos (by positivity), mul_inv, inv_inv]
      have : c₀ ^ 2 ≤ u ^ 2 := by gcongr
      have hM6 : 1 ≤ M ^ 6 := one_le_pow₀ hM1
      have hq : 0 ≤ c₀⁻¹ ^ 2 := by positivity
      have h2 : A * c₀⁻¹ ^ 2 * 1 ≤ 512 * M ^ 6 * A * (1 + c₀⁻¹ ^ 2) := by
        nlinarith [mul_nonneg hA.le hq, mul_pos (pow_pos (by linarith : (0:ℝ) < M) 6) hA,
          mul_nonneg (mul_pos (pow_pos (by linarith : (0:ℝ) < M) 6) hA).le hq]
      have h3 : A * (u ^ 2)⁻¹ ≤ A * c₀⁻¹ ^ 2 := by
        gcongr
        rw [inv_pow]
        exact inv_anti₀ (by positivity) this
      linarith
    calc (512 * M ^ 6 * A * (1 + c₀⁻¹ ^ 2))⁻¹ * ‖v‖ ^ 2 ≤ u ^ 2 * A⁻¹ * ‖v‖ ^ 2 := by gcongr
      _ = u ^ 2 * (A⁻¹ * ‖v‖ ^ 2) := by ring
      _ ≤ _ := by gcongr

end Approx
end EinsteinSmallDiameter
