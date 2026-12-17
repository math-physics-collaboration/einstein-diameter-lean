import EinsteinSmallDiameter.AHBuild.Defs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Helpers for `MuSmooth.lean`, file 2: the complete integrals `Kmu, Emu, Dmu, Bmu` in the parameter `μ < 1`

Smoothness on `(−∞, 1)` (parametric interval integral), the identities `K − E = μD`, `E − (1−μ)K = μB`,
`K = D + B`, and positivity. Helpers in the namespace `MuSmoothAux2`.
-/

open scoped ContDiff
open Real

namespace EinsteinSmallDiameter.AHBuild.MuSmoothAux2

/-- `1 − μ sin²θ > 0` for `μ < 1`. -/
theorem s_pos {μ : ℝ} (hμ : μ < 1) (θ : ℝ) : 0 < 1 - μ * Real.sin θ ^ 2 := by
  have h1 := Real.sin_sq_le_one θ
  have h0 := sq_nonneg (Real.sin θ)
  rcases le_or_gt μ 0 with h | h
  · nlinarith
  · nlinarith

theorem sqrt_s_pos {μ : ℝ} (hμ : μ < 1) (θ : ℝ) : 0 < Real.sqrt (1 - μ * Real.sin θ ^ 2) :=
  Real.sqrt_pos.2 (s_pos hμ θ)

theorem contDiff_s : ContDiff ℝ ∞ (fun p : ℝ × ℝ => 1 - p.1 * Real.sin p.2 ^ 2) := by
  fun_prop

theorem contDiffAt_sqrt_s {p : ℝ × ℝ} (hp : p.1 < 1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => Real.sqrt (1 - p.1 * Real.sin p.2 ^ 2)) p :=
  contDiff_s.contDiffAt.sqrt (s_pos hp p.2).ne'

theorem contDiff_sin_sq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.sin p.2 ^ 2) := by
  fun_prop

theorem contDiff_cos_sq : ContDiff ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2 ^ 2) := by
  fun_prop

/-- Parametric integral over `[0, π/2]` of a function `C^∞` on `{μ < 1} × ℝ`. -/
theorem param_contDiffOn {f : ℝ → ℝ → ℝ}
    (hf : ∀ p : ℝ × ℝ, p.1 < 1 → ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) p) :
    ContDiffOn ℝ ∞ (fun μ => ∫ θ in (0 : ℝ)..(Real.pi / 2), f μ θ) (Set.Iio 1) := by
  have h : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry f)
      (Set.Iio 1 ×ˢ Set.uIcc 0 (Real.pi / 2)) := by
    intro p hp
    exact (hf p hp.1).contDiffWithinAt
  exact h.parametric_intervalIntegral (μ := MeasureTheory.volume) isOpen_Iio

theorem Kmu_contDiffOn : ContDiffOn ℝ ∞ Kmu (Set.Iio 1) := by
  unfold Kmu
  exact param_contDiffOn fun p hp =>
    contDiffAt_const.div (contDiffAt_sqrt_s hp) (sqrt_s_pos hp p.2).ne'

theorem Emu_contDiffOn : ContDiffOn ℝ ∞ Emu (Set.Iio 1) := by
  unfold Emu
  exact param_contDiffOn fun p hp => contDiffAt_sqrt_s hp

theorem Dmu_contDiffOn : ContDiffOn ℝ ∞ Dmu (Set.Iio 1) := by
  unfold Dmu
  exact param_contDiffOn fun p hp =>
    contDiff_sin_sq.contDiffAt.div (contDiffAt_sqrt_s hp) (sqrt_s_pos hp p.2).ne'

theorem Bmu_contDiffOn : ContDiffOn ℝ ∞ Bmu (Set.Iio 1) := by
  unfold Bmu
  exact param_contDiffOn fun p hp =>
    contDiff_cos_sq.contDiffAt.div (contDiffAt_sqrt_s hp) (sqrt_s_pos hp p.2).ne'

/-! ### Integrability -/

theorem cont_sqrt {μ : ℝ} : Continuous (fun θ : ℝ => Real.sqrt (1 - μ * Real.sin θ ^ 2)) := by
  fun_prop

theorem ii_K {μ : ℝ} (hμ : μ < 1) :
    IntervalIntegrable (fun θ => 1 / Real.sqrt (1 - μ * Real.sin θ ^ 2)) MeasureTheory.volume 0
      (Real.pi / 2) :=
  (continuous_const.div cont_sqrt fun θ => (sqrt_s_pos hμ θ).ne').intervalIntegrable _ _

theorem ii_E {μ : ℝ} :
    IntervalIntegrable (fun θ => Real.sqrt (1 - μ * Real.sin θ ^ 2)) MeasureTheory.volume 0
      (Real.pi / 2) :=
  cont_sqrt.intervalIntegrable _ _

theorem ii_D {μ : ℝ} (hμ : μ < 1) :
    IntervalIntegrable (fun θ => Real.sin θ ^ 2 / Real.sqrt (1 - μ * Real.sin θ ^ 2))
      MeasureTheory.volume 0 (Real.pi / 2) :=
  ((by fun_prop : Continuous fun θ : ℝ => Real.sin θ ^ 2).div cont_sqrt
    fun θ => (sqrt_s_pos hμ θ).ne').intervalIntegrable _ _

theorem ii_B {μ : ℝ} (hμ : μ < 1) :
    IntervalIntegrable (fun θ => Real.cos θ ^ 2 / Real.sqrt (1 - μ * Real.sin θ ^ 2))
      MeasureTheory.volume 0 (Real.pi / 2) :=
  ((by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 2).div cont_sqrt
    fun θ => (sqrt_s_pos hμ θ).ne').intervalIntegrable _ _

/-! ### Identities -/

theorem Kmu_sub_Emu {μ : ℝ} (hμ : μ < 1) : Kmu μ - Emu μ = μ * Dmu μ := by
  unfold Kmu Emu Dmu
  rw [← intervalIntegral.integral_sub (ii_K hμ) ii_E, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hs := s_pos hμ θ
  have hq : Real.sqrt (1 - μ * Real.sin θ ^ 2) ^ 2 = 1 - μ * Real.sin θ ^ 2 := Real.sq_sqrt hs.le
  have hr := (sqrt_s_pos hμ θ).ne'
  field_simp
  linear_combination (-1 : ℝ) * hq

theorem Emu_sub_mul_Kmu {μ : ℝ} (hμ : μ < 1) : Emu μ - (1 - μ) * Kmu μ = μ * Bmu μ := by
  unfold Kmu Emu Bmu
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub ii_E
    ((ii_K hμ).const_mul _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hs := s_pos hμ θ
  have hq : Real.sqrt (1 - μ * Real.sin θ ^ 2) ^ 2 = 1 - μ * Real.sin θ ^ 2 := Real.sq_sqrt hs.le
  have hr := (sqrt_s_pos hμ θ).ne'
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination hq - μ * hsc

theorem Kmu_eq_Dmu_add_Bmu {μ : ℝ} (hμ : μ < 1) : Kmu μ = Dmu μ + Bmu μ := by
  unfold Kmu Dmu Bmu
  rw [← intervalIntegral.integral_add (ii_D hμ) (ii_B hμ)]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hr := (sqrt_s_pos hμ θ).ne'
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp
  linear_combination -hsc

/-! ### Positivity -/

theorem Kmu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Kmu μ := by
  unfold Kmu
  exact intervalIntegral.intervalIntegral_pos_of_pos_on (ii_K hμ)
    (fun θ _ => one_div_pos.2 (sqrt_s_pos hμ θ)) (by positivity)

theorem Emu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Emu μ := by
  unfold Emu
  exact intervalIntegral.intervalIntegral_pos_of_pos_on ii_E
    (fun θ _ => sqrt_s_pos hμ θ) (by positivity)

theorem Dmu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Dmu μ := by
  unfold Dmu
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (ii_D hμ) (fun θ hθ => ?_) (by positivity)
  have : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
  exact div_pos (by positivity) (sqrt_s_pos hμ θ)

theorem Bmu_pos {μ : ℝ} (hμ : μ < 1) : 0 < Bmu μ := by
  unfold Bmu
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (ii_B hμ) (fun θ hθ => ?_) (by positivity)
  have : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  exact div_pos (by positivity) (sqrt_s_pos hμ θ)

end EinsteinSmallDiameter.AHBuild.MuSmoothAux2
