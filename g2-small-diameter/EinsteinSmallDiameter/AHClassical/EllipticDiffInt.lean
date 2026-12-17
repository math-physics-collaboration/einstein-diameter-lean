import EinsteinSmallDiameter.AHClassical.EllipticDefs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proofs of lemmas L1a, L1b, L1c (differentiation of `K`, `E` under the integral sign)

See `EllipticLeaves1.lean` for the statements. Helper names are prefixed `ellDI_`.
-/

namespace EinsteinSmallDiameter.AHClassical

open Real MeasureTheory

/-- `1 − r² ≤ 1 − x² sin²θ` when `|x| ≤ r`. -/
theorem ellDI_lower {x θ r : ℝ} (hx : |x| ≤ r) : 1 - r ^ 2 ≤ 1 - x ^ 2 * sin θ ^ 2 := by
  have h1 : x ^ 2 ≤ r ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg x) hx 2
    rwa [sq_abs] at this
  have h2 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  nlinarith [sq_nonneg x, sq_nonneg (sin θ)]

/-- `0 < 1 − x² sin²θ` when `|x| < 1`. -/
theorem ellDI_pos {x θ : ℝ} (hx : |x| < 1) : 0 < 1 - x ^ 2 * sin θ ^ 2 := by
  have h := ellDI_lower (θ := θ) (le_refl |x|)
  have : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  rw [sq_abs] at this h
  linarith

/-- Pointwise `x`-derivative of the integrand of `K`. -/
theorem ellDI_hasDerivAt_K {x θ : ℝ} (hx : 0 < 1 - x ^ 2 * sin θ ^ 2) :
    HasDerivAt (fun y => 1 / Real.sqrt (1 - y ^ 2 * sin θ ^ 2))
      (x * sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2) ^ 3) x := by
  have hu : HasDerivAt (fun y => 1 - y ^ 2 * sin θ ^ 2) (-(2 * x * sin θ ^ 2)) x := by
    have := ((hasDerivAt_pow 2 x).mul_const (sin θ ^ 2)).const_sub 1
    convert this using 1
    push_cast
    ring
  have hs := hu.sqrt hx.ne'
  have hpos : 0 < Real.sqrt (1 - x ^ 2 * sin θ ^ 2) := Real.sqrt_pos.2 hx
  have hi := hs.inv hpos.ne'
  simp only [one_div]
  convert hi using 1
  have h2 : Real.sqrt (1 - x ^ 2 * sin θ ^ 2) ^ 2 = 1 - x ^ 2 * sin θ ^ 2 := Real.sq_sqrt hx.le
  field_simp

/-- Pointwise `x`-derivative of the integrand of `E`. -/
theorem ellDI_hasDerivAt_E {x θ : ℝ} (hx : 0 < 1 - x ^ 2 * sin θ ^ 2) :
    HasDerivAt (fun y => Real.sqrt (1 - y ^ 2 * sin θ ^ 2))
      (-(x * sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2))) x := by
  have hu : HasDerivAt (fun y => 1 - y ^ 2 * sin θ ^ 2) (-(2 * x * sin θ ^ 2)) x := by
    have := ((hasDerivAt_pow 2 x).mul_const (sin θ ^ 2)).const_sub 1
    convert this using 1
    push_cast
    ring
  have hs := hu.sqrt hx.ne'
  have hpos : 0 < Real.sqrt (1 - x ^ 2 * sin θ ^ 2) := Real.sqrt_pos.2 hx
  convert hs using 1
  field_simp

theorem ellDI_radius {k : ℝ} (_hk : |k| < 1) {x : ℝ} (hx : x ∈ Metric.ball k ((1 - |k|) / 2)) :
    |x| ≤ (1 + |k|) / 2 := by
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have := abs_sub_abs_le_abs_sub x k
  linarith

/-- **Lemma L1a**, proof. -/
theorem ellDI_K_hasDerivAt_integral {k : ℝ} (hk : |k| < 1) :
    HasDerivAt ellipticK
      (∫ θ in (0 : ℝ)..(π / 2), k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3) k := by
  have hr1 : (1 + |k|) / 2 < 1 := by linarith
  have hr0 : 0 ≤ (1 + |k|) / 2 := by positivity
  have hr2 : 0 < 1 - ((1 + |k|) / 2) ^ 2 := by nlinarith
  have hδ : 0 < (1 - |k|) / 2 := by linarith
  have hmem : Metric.ball k ((1 - |k|) / 2) ∈ nhds k := Metric.ball_mem_nhds k hδ
  have hpos : ∀ x ∈ Metric.ball k ((1 - |k|) / 2), ∀ θ, 0 < 1 - x ^ 2 * sin θ ^ 2 :=
    fun x hx θ => lt_of_lt_of_le hr2 (ellDI_lower (ellDI_radius hk hx))
  have hcont : ∀ x, |x| < 1 → Continuous (fun θ => 1 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2)) := by
    intro x hx
    exact continuous_const.div
      (by fun_prop : Continuous fun θ : ℝ => Real.sqrt (1 - x ^ 2 * sin θ ^ 2))
      (fun θ => (Real.sqrt_pos.2 (ellDI_pos hx)).ne')
  have hcont' : Continuous
      (fun θ => k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3) :=
    Continuous.div (by fun_prop : Continuous fun θ : ℝ => k * sin θ ^ 2)
      (by fun_prop : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3)
      (fun θ => pow_ne_zero 3 (Real.sqrt_pos.2 (ellDI_pos hk)).ne')
  show HasDerivAt (fun x => ∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2)) _ k
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π / 2)
    (F := fun x θ => 1 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2))
    (F' := fun x θ => x * sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2) ^ 3)
    (bound := fun _ => (1 + |k|) / 2 / Real.sqrt (1 - ((1 + |k|) / 2) ^ 2) ^ 3)
    hmem ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hmem] with x hx
    exact (hcont x (lt_of_le_of_lt (ellDI_radius hk hx) hr1)).aestronglyMeasurable
  · exact (hcont k hk).intervalIntegrable _ _
  · exact hcont'.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun θ _ x hx => ?_)
    have hu := hpos x hx θ
    have hsq : 0 < Real.sqrt (1 - ((1 + |k|) / 2) ^ 2) := Real.sqrt_pos.2 hr2
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (sin θ)),
      abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3)]
    apply div_le_div₀ hr0
    · calc |x| * sin θ ^ 2 ≤ (1 + |k|) / 2 * 1 :=
            mul_le_mul (ellDI_radius hk hx) (sin_sq_le_one θ) (sq_nonneg _) hr0
        _ = (1 + |k|) / 2 := mul_one _
    · positivity
    · exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (Real.sqrt_le_sqrt (ellDI_lower (ellDI_radius hk hx))) 3
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun θ _ x hx => ellDI_hasDerivAt_K (hpos x hx θ))

/-- **Lemma L1b**, proof. -/
theorem ellDI_E_hasDerivAt_integral {k : ℝ} (hk : |k| < 1) :
    HasDerivAt ellipticE
      (∫ θ in (0 : ℝ)..(π / 2), -(k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))) k := by
  have hr1 : (1 + |k|) / 2 < 1 := by linarith
  have hr0 : 0 ≤ (1 + |k|) / 2 := by positivity
  have hr2 : 0 < 1 - ((1 + |k|) / 2) ^ 2 := by nlinarith
  have hδ : 0 < (1 - |k|) / 2 := by linarith
  have hmem : Metric.ball k ((1 - |k|) / 2) ∈ nhds k := Metric.ball_mem_nhds k hδ
  have hpos : ∀ x ∈ Metric.ball k ((1 - |k|) / 2), ∀ θ, 0 < 1 - x ^ 2 * sin θ ^ 2 :=
    fun x hx θ => lt_of_lt_of_le hr2 (ellDI_lower (ellDI_radius hk hx))
  have hcont : ∀ x : ℝ, Continuous (fun θ => Real.sqrt (1 - x ^ 2 * sin θ ^ 2)) := by
    intro x
    fun_prop
  have hcont' : Continuous
      (fun θ => -(k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))) :=
    (Continuous.div (by fun_prop : Continuous fun θ : ℝ => k * sin θ ^ 2)
      (by fun_prop : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2))
      (fun θ => (Real.sqrt_pos.2 (ellDI_pos hk)).ne')).neg
  show HasDerivAt (fun x => ∫ θ in (0 : ℝ)..(π / 2), Real.sqrt (1 - x ^ 2 * sin θ ^ 2)) _ k
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := π / 2)
    (F := fun x θ => Real.sqrt (1 - x ^ 2 * sin θ ^ 2))
    (F' := fun x θ => -(x * sin θ ^ 2 / Real.sqrt (1 - x ^ 2 * sin θ ^ 2)))
    (bound := fun _ => (1 + |k|) / 2 / Real.sqrt (1 - ((1 + |k|) / 2) ^ 2))
    hmem ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall (fun x => (hcont x).aestronglyMeasurable)
  · exact (hcont k).intervalIntegrable _ _
  · exact hcont'.aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun θ _ x hx => ?_)
    have hsq : 0 < Real.sqrt (1 - ((1 + |k|) / 2) ^ 2) := Real.sqrt_pos.2 hr2
    rw [Real.norm_eq_abs, abs_neg, abs_div, abs_mul, abs_of_nonneg (sq_nonneg (sin θ)),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply div_le_div₀ hr0
    · calc |x| * sin θ ^ 2 ≤ (1 + |k|) / 2 * 1 :=
            mul_le_mul (ellDI_radius hk hx) (sin_sq_le_one θ) (sq_nonneg _) hr0
        _ = (1 + |k|) / 2 := mul_one _
    · exact hsq
    · exact Real.sqrt_le_sqrt (ellDI_lower (ellDI_radius hk hx))
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun θ _ x hx => ellDI_hasDerivAt_E (hpos x hx θ))

/-- Derivative of `θ ↦ sin θ cos θ / Δ(k,θ)`. -/
theorem ellDI_F_hasDerivAt {k θ : ℝ} (hk : |k| < 1) :
    HasDerivAt (fun φ => sin φ * cos φ / Real.sqrt (1 - k ^ 2 * sin φ ^ 2))
      (((cos θ ^ 2 - sin θ ^ 2) * (1 - k ^ 2 * sin θ ^ 2) + k ^ 2 * sin θ ^ 2 * cos θ ^ 2)
        / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3) θ := by
  have hx := ellDI_pos (θ := θ) hk
  have hu : HasDerivAt (fun φ => 1 - k ^ 2 * sin φ ^ 2) (-(k ^ 2 * (2 * sin θ * cos θ))) θ := by
    have := (((hasDerivAt_sin θ).pow 2).const_mul (k ^ 2)).const_sub 1
    convert this using 1
    push_cast
    ring
  have hs := hu.sqrt hx.ne'
  have hpos := Real.sqrt_pos.2 hx
  have h := ((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).div hs hpos.ne'
  convert h using 1
  have h2 := Real.sq_sqrt hx.le
  simp only [Pi.mul_apply]
  set D := Real.sqrt (1 - k ^ 2 * sin θ ^ 2) with hD
  have hD0 : D ≠ 0 := hpos.ne'
  field_simp
  linear_combination (sin θ ^ 2 - cos θ ^ 2) * h2

/-- The pointwise identity `(1 − k²)/Δ³ = Δ − k² F'(θ)`. -/
theorem ellDI_pointwise {k θ : ℝ} (hk : |k| < 1) :
    (1 - k ^ 2) * (1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3)
      = Real.sqrt (1 - k ^ 2 * sin θ ^ 2) - k ^ 2 *
        (((cos θ ^ 2 - sin θ ^ 2) * (1 - k ^ 2 * sin θ ^ 2) + k ^ 2 * sin θ ^ 2 * cos θ ^ 2)
          / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3) := by
  have hx := ellDI_pos (θ := θ) hk
  have hpos := Real.sqrt_pos.2 hx
  have h2 := Real.sq_sqrt hx.le
  have hc : cos θ ^ 2 = 1 - sin θ ^ 2 := by rw [← sin_sq_add_cos_sq θ]; ring
  set D := Real.sqrt (1 - k ^ 2 * sin θ ^ 2) with hD
  field_simp
  rw [hc]
  have h4 : D ^ 4 = (1 - k ^ 2 * sin θ ^ 2) ^ 2 := by rw [← h2]; ring
  linear_combination (-1 : ℝ) * h4

/-- **Lemma L1c**, proof. -/
theorem ellDI_integral_inv_cube {k : ℝ} (hk : |k| < 1) :
    ∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3
      = ellipticE k / (1 - k ^ 2) := by
  have hq : 0 < 1 - k ^ 2 := by
    have : |k| ^ 2 < 1 := by nlinarith [abs_nonneg k]
    rw [sq_abs] at this
    linarith
  set G : ℝ → ℝ := fun θ =>
    ((cos θ ^ 2 - sin θ ^ 2) * (1 - k ^ 2 * sin θ ^ 2) + k ^ 2 * sin θ ^ 2 * cos θ ^ 2)
      / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3 with hG
  have hGc : Continuous G :=
    Continuous.div (by fun_prop : Continuous fun θ : ℝ =>
        (cos θ ^ 2 - sin θ ^ 2) * (1 - k ^ 2 * sin θ ^ 2) + k ^ 2 * sin θ ^ 2 * cos θ ^ 2)
      (by fun_prop : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3)
      (fun θ => pow_ne_zero 3 (Real.sqrt_pos.2 (ellDI_pos hk)).ne')
  have hGint : ∫ θ in (0 : ℝ)..(π / 2), G θ = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => ellDI_F_hasDerivAt hk)
      (hGc.intervalIntegrable _ _)]
    simp
  have hDc : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2) := by fun_prop
  have hI3c : Continuous fun θ : ℝ => 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3 :=
    continuous_const.div (by fun_prop : Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3)
      (fun θ => pow_ne_zero 3 (Real.sqrt_pos.2 (ellDI_pos hk)).ne')
  have hmain : (1 - k ^ 2) * ∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3
      = ellipticE k := by
    rw [← intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_congr (g := fun θ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2) - k ^ 2 * G θ)
      (fun θ _ => ellDI_pointwise hk)]
    rw [intervalIntegral.integral_sub (hDc.intervalIntegrable _ _)
      ((hGc.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul, hGint]
    simp [ellipticE]
  rw [eq_div_iff hq.ne', mul_comm]
  exact hmain

end EinsteinSmallDiameter.AHClassical
