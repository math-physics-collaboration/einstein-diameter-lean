import EinsteinSmallDiameter.AHClassical.EllipticDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Proofs of the lemmas L3a-L3e of block B (see `EllipticLeaves3.lean`). -/

namespace EinsteinSmallDiameter.AHClassical

open Real

/-- `Δ(k,θ) = √(1 − k² sin²θ)`. -/
noncomputable def ellIneq_D (k θ : ℝ) : ℝ := Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

lemma ellIneq_inner_nonneg {k : ℝ} (hk : k ^ 2 ≤ 1) (θ : ℝ) : 0 ≤ 1 - k ^ 2 * Real.sin θ ^ 2 := by
  have := Real.sin_sq_le_one θ
  nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ), mul_le_mul hk this (sq_nonneg _) zero_le_one]

lemma ellIneq_inner_pos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) : 0 < 1 - k ^ 2 * Real.sin θ ^ 2 := by
  have := Real.sin_sq_le_one θ
  nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ), mul_le_mul hk.le this (sq_nonneg _) zero_le_one]

lemma ellIneq_D_sq {k : ℝ} (hk : k ^ 2 ≤ 1) (θ : ℝ) :
    ellIneq_D k θ ^ 2 = 1 - k ^ 2 * Real.sin θ ^ 2 :=
  Real.sq_sqrt (ellIneq_inner_nonneg hk θ)

lemma ellIneq_D_pos {k : ℝ} (hk : k ^ 2 < 1) (θ : ℝ) : 0 < ellIneq_D k θ :=
  Real.sqrt_pos.2 (ellIneq_inner_pos hk θ)

lemma ellIneq_D_nonneg (k θ : ℝ) : 0 ≤ ellIneq_D k θ := Real.sqrt_nonneg _

lemma ellIneq_D_le_one {k : ℝ} (θ : ℝ) : ellIneq_D k θ ≤ 1 := by
  unfold ellIneq_D
  rw [Real.sqrt_le_one]
  nlinarith [sq_nonneg k, sq_nonneg (Real.sin θ), mul_nonneg (sq_nonneg k) (sq_nonneg (Real.sin θ))]

lemma ellIneq_D_cont (k : ℝ) : Continuous (ellIneq_D k) := by
  unfold ellIneq_D; fun_prop

lemma ellIneq_cos_le_D {k : ℝ} (hk : k ^ 2 ≤ 1) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (π / 2)) :
    Real.cos θ ≤ ellIneq_D k θ := by
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  apply le_of_sq_le_sq _ (ellIneq_D_nonneg k θ)
  rw [ellIneq_D_sq hk]
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ), sq_nonneg k]

lemma ellIneq_K_eq (k : ℝ) :
    ellipticK k = ∫ θ in (0 : ℝ)..(π / 2), 1 / ellIneq_D k θ := rfl

lemma ellIneq_E_eq (k : ℝ) :
    ellipticE k = ∫ θ in (0 : ℝ)..(π / 2), ellIneq_D k θ := rfl

lemma ellIneq_inv_cont {k : ℝ} (hk : k ^ 2 < 1) : Continuous (fun θ => 1 / ellIneq_D k θ) :=
  (continuous_const).div (ellIneq_D_cont k) (fun θ => (ellIneq_D_pos hk θ).ne')

lemma ellIneq_int_D {k : ℝ} : IntervalIntegrable (ellIneq_D k) MeasureTheory.volume 0 (π / 2) :=
  (ellIneq_D_cont k).intervalIntegrable _ _

lemma ellIneq_int_inv {k : ℝ} (hk : k ^ 2 < 1) :
    IntervalIntegrable (fun θ => 1 / ellIneq_D k θ) MeasureTheory.volume 0 (π / 2) :=
  (ellIneq_inv_cont hk).intervalIntegrable _ _

lemma ellIneq_pi_half : (0 : ℝ) ≤ π / 2 := by positivity

theorem ellIneq_E_lt_K {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : ellipticE k < ellipticK k := by
  have hk : k ^ 2 < 1 := by nlinarith
  rw [ellIneq_K_eq, ellIneq_E_eq]
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by linarith [Real.pi_pos]) (ellIneq_D_cont k).continuousOn (ellIneq_inv_cont hk).continuousOn
  · intro θ _
    have hp := ellIneq_D_pos hk θ
    rw [le_div_iff₀ hp]
    nlinarith [ellIneq_D_le_one (k := k) θ]
  · refine ⟨π / 2, ⟨by linarith [Real.pi_pos], le_refl _⟩, ?_⟩
    have hp := ellIneq_D_pos hk (π / 2)
    rw [lt_div_iff₀ hp]
    have h2 := ellIneq_D_sq hk.le (π / 2)
    rw [Real.sin_pi_div_two] at h2
    nlinarith [ellIneq_D_le_one (k := k) (π / 2)]

theorem ellIneq_E_sub_ge {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    k ^ 2 * π / 4 ≤ ellipticE k - (1 - k ^ 2) * ellipticK k := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hq : ellipticE k - (1 - k ^ 2) * ellipticK k =
      ∫ θ in (0 : ℝ)..(π / 2), (ellIneq_D k θ - (1 - k ^ 2) * (1 / ellIneq_D k θ)) := by
    rw [intervalIntegral.integral_sub ellIneq_int_D ((ellIneq_int_inv hk).const_mul _),
      intervalIntegral.integral_const_mul]
    rfl
  have hc : ∫ θ in (0 : ℝ)..(π / 2), k ^ 2 * Real.cos θ ^ 2 = k ^ 2 * π / 4 := by
    rw [intervalIntegral.integral_const_mul, integral_cos_sq]
    simp; ring
  rw [hq, ← hc]
  apply intervalIntegral.integral_mono_on ellIneq_pi_half
  · exact (by fun_prop : Continuous fun θ => k ^ 2 * Real.cos θ ^ 2).intervalIntegrable _ _
  · exact ellIneq_int_D.sub ((ellIneq_int_inv hk).const_mul _)
  · intro θ hθ
    have hp := ellIneq_D_pos hk θ
    have h2 := ellIneq_D_sq hk.le θ
    have h1' := ellIneq_D_le_one (k := k) θ
    have key : ellIneq_D k θ - (1 - k ^ 2) * (1 / ellIneq_D k θ)
        = k ^ 2 * Real.cos θ ^ 2 / ellIneq_D k θ := by
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [key, le_div_iff₀ hp]
    have : 0 ≤ k ^ 2 * Real.cos θ ^ 2 := by positivity
    nlinarith

theorem ellIneq_one_le_E {k : ℝ} (hk : k ^ 2 ≤ 1) : 1 ≤ ellipticE k := by
  have h : ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ = 1 := by simp
  rw [ellIneq_E_eq, ← h]
  exact intervalIntegral.integral_mono_on ellIneq_pi_half
    (Real.continuous_cos.intervalIntegrable _ _) ((ellIneq_D_cont k).intervalIntegrable _ _)
    (fun θ hθ => ellIneq_cos_le_D hk hθ)

theorem ellIneq_E_sub_one_le {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    ellipticE k - 1 ≤ (1 - k ^ 2) * ellipticK k := by
  have hk : k ^ 2 < 1 := by nlinarith
  have h : ∫ θ in (0 : ℝ)..(π / 2), Real.cos θ = 1 := by simp
  have hq : (1 - k ^ 2) * ellipticK k = ∫ θ in (0 : ℝ)..(π / 2), (1 - k ^ 2) * (1 / ellIneq_D k θ) := by
    rw [intervalIntegral.integral_const_mul]; rfl
  have hE : ellipticE k - 1 = ∫ θ in (0 : ℝ)..(π / 2), (ellIneq_D k θ - Real.cos θ) := by
    rw [intervalIntegral.integral_sub ellIneq_int_D (Real.continuous_cos.intervalIntegrable _ _), h]
    rfl
  rw [hq, hE]
  apply intervalIntegral.integral_mono_on ellIneq_pi_half
  · exact ellIneq_int_D.sub (Real.continuous_cos.intervalIntegrable _ _)
  · exact (ellIneq_int_inv hk).const_mul _
  · intro θ hθ
    have hp := ellIneq_D_pos hk θ
    have h2 := ellIneq_D_sq hk.le θ
    have hcD := ellIneq_cos_le_D hk.le hθ
    have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have hs : Real.sin θ ^ 2 ≤ 1 := Real.sin_sq_le_one θ
    have hq0 : 0 ≤ 1 - k ^ 2 := by linarith
    have e : (1 - k ^ 2) * (1 / ellIneq_D k θ) = (1 - k ^ 2) / ellIneq_D k θ := by ring
    rw [e, le_div_iff₀ hp]
    have hDc : Real.cos θ * Real.cos θ ≤ ellIneq_D k θ * Real.cos θ :=
      mul_le_mul_of_nonneg_right hcD hc
    have hqs : (1 - k ^ 2) * Real.sin θ ^ 2 ≤ 1 - k ^ 2 := by nlinarith
    nlinarith [Real.sin_sq_add_cos_sq θ]

theorem ellIneq_K_le {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    ellipticK k ≤ π / (2 * Real.sqrt (1 - k ^ 2)) := by
  have hk : k ^ 2 < 1 := by nlinarith
  have hsq : 0 < Real.sqrt (1 - k ^ 2) := Real.sqrt_pos.2 (by linarith)
  have h : ∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - k ^ 2) = π / (2 * Real.sqrt (1 - k ^ 2)) := by
    simp
    field_simp
  rw [ellIneq_K_eq, ← h]
  apply intervalIntegral.integral_mono_on ellIneq_pi_half (ellIneq_int_inv hk)
    (continuous_const.intervalIntegrable _ _)
  intro θ _
  apply one_div_le_one_div_of_le hsq
  unfold ellIneq_D
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sin_sq_le_one θ, sq_nonneg k]

end EinsteinSmallDiameter.AHClassical
