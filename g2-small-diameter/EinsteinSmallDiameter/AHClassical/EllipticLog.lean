import EinsteinSmallDiameter.AHClassical.EllipticDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace EinsteinSmallDiameter.AHClassical

open Real

private lemma ellLog_pos {k : ℝ} (h1 : k < 1) (h0 : 0 < k) (θ : ℝ) :
    0 < 1 - k ^ 2 * sin θ ^ 2 := by
  have := sin_sq_le_one θ
  nlinarith [sq_nonneg k, mul_nonneg (sq_nonneg k) (sub_nonneg.2 this)]

private lemma ellLog_cont_inv {k : ℝ} (h1 : k < 1) (h0 : 0 < k) (f : ℝ → ℝ) (hf : Continuous f) :
    Continuous fun θ => f θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) := by
  refine hf.div (by fun_prop) fun θ => ?_
  exact (Real.sqrt_pos.2 (ellLog_pos h1 h0 θ)).ne'

theorem ellLog_integral_sin {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ∫ θ in (0 : ℝ)..(π / 2), sin θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)
      = Real.log ((1 + k) / Real.sqrt (1 - k ^ 2)) / k := by
  set s := Real.sqrt (1 - k ^ 2) with hs
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have spos : 0 < s := Real.sqrt_pos.2 hq
  have s2 : s ^ 2 = 1 - k ^ 2 := Real.sq_sqrt hq.le
  have hD : ∀ θ, Real.sqrt (1 - k ^ 2 * sin θ ^ 2)
      = s * Real.sqrt (1 + (k * cos θ / s) ^ 2) := by
    intro θ
    rw [← Real.sqrt_sq spos.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq spos.le]
    congr 1
    field_simp
    have := sin_sq_add_cos_sq θ
    rw [s2]; nlinarith
  have hF : ∀ θ ∈ Set.uIcc (0 : ℝ) (π / 2),
      HasDerivAt (fun θ => -(Real.arsinh (k * cos θ / s)) / k)
        (sin θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) θ := by
    intro θ _
    have h1' : HasDerivAt (fun θ => k * cos θ / s) (k * (-sin θ) / s) θ :=
      ((Real.hasDerivAt_cos θ).const_mul k).div_const s
    have h2 := (Real.hasDerivAt_arsinh (k * cos θ / s)).comp θ h1'
    have h3 : HasDerivAt (fun θ => -(Real.arsinh (k * cos θ / s)) / k)
        (-((√(1 + (k * cos θ / s) ^ 2))⁻¹ * (k * -sin θ / s)) / k) θ := h2.neg.div_const k
    convert h3 using 1
    rw [hD θ]
    have : 0 < Real.sqrt (1 + (k * cos θ / s) ^ 2) := Real.sqrt_pos.2 (by positivity)
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((ellLog_cont_inv h1 h0 _ continuous_sin).intervalIntegrable _ _)]
  simp only [cos_pi_div_two, cos_zero, mul_zero, zero_div, Real.arsinh_zero, neg_zero, mul_one]
  have : Real.arsinh (k / s) = Real.log ((1 + k) / s) := by
    unfold Real.arsinh
    congr 1
    have : Real.sqrt (1 + (k / s) ^ 2) = 1 / s := by
      have : 1 + (k / s) ^ 2 = (1 / s) ^ 2 := by
        field_simp; rw [s2]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [this]; field_simp; ring
  rw [this]; ring

private lemma ellLog_int_ge {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    Real.log ((1 + k) / Real.sqrt (1 - k ^ 2)) / k ≤ ellipticK k := by
  rw [← ellLog_integral_sin h0 h1]
  unfold ellipticK
  apply intervalIntegral.integral_mono_on (by positivity)
  · exact (ellLog_cont_inv h1 h0 _ continuous_sin).intervalIntegrable _ _
  · exact (ellLog_cont_inv h1 h0 _ continuous_const).intervalIntegrable _ _
  · intro θ hθ
    have hD := Real.sqrt_pos.2 (ellLog_pos h1 h0 θ)
    rw [div_le_div_iff_of_pos_right hD]
    exact sin_le_one θ

private lemma ellLog_key {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    -Real.log (Real.sqrt (1 - k ^ 2)) ≤ Real.log ((1 + k) / Real.sqrt (1 - k ^ 2)) / k ∧
    Real.log ((1 + k) / Real.sqrt (1 - k ^ 2)) / k ≤ -Real.log (Real.sqrt (1 - k ^ 2)) + 3 / 2 := by
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have spos : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 hq
  have hl : Real.log (Real.sqrt (1 - k ^ 2)) = (Real.log (1 - k) + Real.log (1 + k)) / 2 := by
    rw [Real.log_sqrt hq.le, show 1 - k ^ 2 = (1 - k) * (1 + k) by ring,
      Real.log_mul (by linarith) (by linarith)]
  have hdiv : Real.log ((1 + k) / Real.sqrt (1 - k ^ 2))
      = Real.log (1 + k) - Real.log (Real.sqrt (1 - k ^ 2)) := by
    rw [Real.log_div (by linarith) spos.ne']
  have a1 : Real.log (1 + k) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + k by linarith); linarith
  have a2 : 0 ≤ Real.log (1 + k) := Real.log_nonneg (by linarith)
  have a3 : -Real.log (1 - k) ≤ k / (1 - k) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 - k)⁻¹ by
      have : 0 < 1 - k := by linarith
      positivity)
    rw [Real.log_inv] at this
    have h : (1 - k)⁻¹ - 1 = k / (1 - k) := by field_simp; ring
    linarith
  have a4 : (1 - k) * (-Real.log (1 - k)) ≤ k := by
    have h1k : 0 < 1 - k := by linarith
    calc (1 - k) * (-Real.log (1 - k)) ≤ (1 - k) * (k / (1 - k)) :=
          mul_le_mul_of_nonneg_left a3 h1k.le
      _ = k := by field_simp
  rw [hdiv, hl]
  constructor
  · rw [le_div_iff₀ h0]
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) (neg_nonneg.2 (show Real.log (1 - k) ≤ 0 from
      Real.log_nonpos (by linarith) (by linarith))), mul_nonneg (sub_nonneg.2 h1.le) a2]
  · rw [div_le_iff₀ h0]
    nlinarith [mul_nonneg (sub_nonneg.2 h1.le) a2]

theorem ellLog_ge {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    Real.log (1 / (1 - k ^ 2)) / 2 ≤ ellipticK k := by
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have h := (ellLog_key h0 h1).1
  have h2 := ellLog_int_ge h0 h1
  have : Real.log (1 / (1 - k ^ 2)) / 2 = -Real.log (Real.sqrt (1 - k ^ 2)) := by
    rw [Real.log_sqrt hq.le, one_div, Real.log_inv]; ring
  linarith

theorem ellLog_le {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ellipticK k ≤ Real.log (1 / (1 - k ^ 2)) / 2 + 4 := by
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have h := (ellLog_key h0 h1).2
  have e : Real.log (1 / (1 - k ^ 2)) / 2 = -Real.log (Real.sqrt (1 - k ^ 2)) := by
    rw [Real.log_sqrt hq.le, one_div, Real.log_inv]; ring
  have hsplit : ellipticK k ≤
      (∫ θ in (0 : ℝ)..(π / 2), sin θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) + π / 2 := by
    have hi1 : IntervalIntegrable (fun θ => sin θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))
        MeasureTheory.volume (0 : ℝ) (π / 2) :=
      (ellLog_cont_inv h1 h0 sin continuous_sin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ => (1 - sin θ) / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))
        MeasureTheory.volume (0 : ℝ) (π / 2) :=
      (ellLog_cont_inv h1 h0 (fun θ => 1 - sin θ) (continuous_const.sub continuous_sin)).intervalIntegrable _ _
    have : ellipticK k = (∫ θ in (0 : ℝ)..(π / 2), sin θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) +
        ∫ θ in (0 : ℝ)..(π / 2), (1 - sin θ) / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) := by
      rw [← intervalIntegral.integral_add hi1 hi2]
      unfold ellipticK
      refine intervalIntegral.integral_congr fun θ _ => ?_
      ring
    rw [this]
    have h3 : (∫ θ in (0 : ℝ)..(π / 2), (1 - sin θ) / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))
        ≤ ∫ θ in (0 : ℝ)..(π / 2), (1 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by positivity) hi2 (by simp)
      intro θ hθ
      have hD := Real.sqrt_pos.2 (ellLog_pos h1 h0 θ)
      rw [div_le_one hD]
      have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
      have hs0 : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
      have hcD : cos θ ≤ Real.sqrt (1 - k ^ 2 * sin θ ^ 2) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [sin_sq_add_cos_sq θ, sq_nonneg k, sq_nonneg (sin θ),
          mul_nonneg (sq_nonneg (sin θ)) (sub_nonneg.2 (show k ^ 2 ≤ 1 by nlinarith))]
      have : 1 - sin θ ≤ cos θ := by
        nlinarith [sin_sq_add_cos_sq θ, mul_nonneg hs0 hc]
      linarith
    simp at h3
    linarith
  rw [ellLog_integral_sin h0 h1] at hsplit
  have := pi_lt_d2
  linarith

end EinsteinSmallDiameter.AHClassical
