import EinsteinSmallDiameter.Approx.Inputs
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Helpers for the scale limits of `Approx/Verify.lean` (`fam_gs_lt`, `fam_LT_lt`, `fam_scales`)

All scales of the family are functions of `t = L_T/L₂` with `t² = 3/(5(N+N₁))`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter
namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

/-- Scale relations of the family in terms of `t = L_T/L₂`. -/
theorem famV_rel (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ N : ℕ, 0 < N + N₁ ∧ 0 < (Is N).P.LT / (Is N).P.L2 ∧
      ((Is N).P.LT / (Is N).P.L2) ^ 2 = 3 / (5 * ((N + N₁ : ℕ) : ℝ)) ∧
      (Is N).P.gs / (Is N).P.LT = 5 / (2 * Real.pi) * ((Is N).P.LT / (Is N).P.L2) ^ 2 ∧
      (Is N).P.LT / Scales.Lb (Is N).P = (Is N).P.LT / (Is N).P.L2 ∧
      |Scales.τ₀ (Is N).P| * Scales.Lb (Is N).P = (Is N).P.LT / (Is N).P.L2 := by
  obtain ⟨N₁, hN₁⟩ := hI.L2_sq
  refine ⟨N₁, fun N => ?_⟩
  have h2 := (Is N).P.L2_pos
  have hT := (Is N).P.LT_pos
  have heq := hI.L2_eq_L3 N
  have hsq := hN₁ N
  have hK : 0 < ((N + N₁ : ℕ) : ℝ) := by
    by_contra h
    have : ((N + N₁ : ℕ) : ℝ) ≤ 0 := not_lt.mp h
    nlinarith [sq_pos_of_pos h2, sq_pos_of_pos hT, mul_pos hT hT]
  have hKn : 0 < N + N₁ := by exact_mod_cast hK
  have hpi := Real.pi_pos
  have hLb : Scales.Lb (Is N).P = (Is N).P.L2 := by
    unfold Scales.Lb
    rw [← heq, Real.sqrt_mul_self h2.le]
  have hmt : Scales.mt (Is N).P = (Is N).P.LT / (2 * (Is N).P.L2 ^ 2) := by
    unfold Scales.mt; rw [← heq]; ring
  refine ⟨hKn, by positivity, ?_, ?_, ?_, ?_⟩
  · rw [div_pow, hsq]; field_simp
  · rw [hI.gs_eq N, hmt]; field_simp
  · rw [hLb]
  · rw [hLb]
    unfold Scales.τ₀
    have hpos : 0 < Scales.mt (Is N).P := by rw [hmt]; positivity
    rw [show -2 * Scales.mt (Is N).P = -(2 * Scales.mt (Is N).P) by ring, abs_neg,
      abs_of_pos (by positivity), hmt]
    field_simp

/-- `g_s < L_T` in the family. -/
theorem famV_gs_lt (hI : FamilyScales Is) (N : ℕ) : (Is N).P.gs < (Is N).P.LT := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  obtain ⟨hK, ht, hsq, hg, -, -⟩ := h N
  have hT := (Is N).P.LT_pos
  have hpi := Real.pi_gt_three
  have hKr : (1:ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast hK
  have : (Is N).P.gs / (Is N).P.LT < 1 := by
    rw [hg, hsq]
    rw [show 5 / (2 * Real.pi) * (3 / (5 * ((N + N₁ : ℕ) : ℝ))) = 3 / (2 * Real.pi * ((N + N₁ : ℕ) : ℝ)) by
      field_simp]
    rw [div_lt_one (by positivity)]
    nlinarith
  rwa [div_lt_one hT] at this

/-- `L_T < L_b` in the family. -/
theorem famV_LT_lt (hI : FamilyScales Is) (N : ℕ) : (Is N).P.LT < Scales.Lb (Is N).P := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  have hT := (Is N).P.LT_pos
  have h2 := (Is N).P.L2_ge
  have heq := hI.L2_eq_L3 N
  have hLb : Scales.Lb (Is N).P = (Is N).P.L2 := by
    unfold Scales.Lb
    rw [← heq, Real.sqrt_mul_self (by linarith)]
  rw [hLb]; linarith

/-- `L_T/L₂ → 0` along `k ↦ N = k + N₀`. -/
theorem famV_tendsto (hI : FamilyScales Is) (N₀ : ℕ) :
    Tendsto (fun k : ℕ => (Is (k + N₀)).P.LT / (Is (k + N₀)).P.L2) atTop (nhds 0) := by
  obtain ⟨N₁, h⟩ := famV_rel hI
  have hlim : Tendsto (fun k : ℕ => 3 / (5 * (((k + N₀) + N₁ : ℕ) : ℝ))) atTop (nhds 0) := by
    refine Tendsto.div_atTop tendsto_const_nhds ?_
    refine Tendsto.const_mul_atTop (by norm_num) ?_
    exact tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (fun k : ℕ => (by omega : k ≤ k + N₀ + N₁)) tendsto_id)
  have hs := (Real.continuous_sqrt.tendsto 0).comp hlim
  rw [Real.sqrt_zero] at hs
  refine hs.congr (fun k => ?_)
  obtain ⟨-, ht, hsq, -⟩ := h (k + N₀)
  simp only [Function.comp]
  rw [← hsq, Real.sqrt_sq ht.le]

end Approx
end EinsteinSmallDiameter
