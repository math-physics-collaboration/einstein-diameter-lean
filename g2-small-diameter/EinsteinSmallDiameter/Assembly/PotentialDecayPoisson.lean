import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Bessel.PositiveAxisK

open MeasureTheory Real Set
open scoped FourierTransform

namespace EinsteinSmallDiameter.Assembly.PotentialDecay

/-- `H ρ t = ρ (ρ²+t²)^{-3/2}`, with the argument rescaled: `Fk ρ x = H ρ (2x)`. -/
noncomputable def Fk (ρ x : ℝ) : ℝ := ρ * (ρ ^ 2 + 4 * x ^ 2) ^ (-(3 / 2 : ℝ))

theorem gamma_three_halves : Real.Gamma (3 / 2) = √π / 2 := by
  have := Real.Gamma_add_one (s := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at this
  rw [this, Real.Gamma_one_half_eq]; ring

/-- Gaussian subordination of `Fk`. -/
theorem Fk_eq_integral (ρ x : ℝ) (hρ : 0 < ρ) :
    Fk ρ x = (2 * ρ / √π) * ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * (Real.exp (-(s * ρ ^ 2)) * Real.exp (-(4 * s * x ^ 2))) := by
  have hr : 0 < ρ ^ 2 + 4 * x ^ 2 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (r := ρ ^ 2 + 4 * x ^ 2) (by norm_num) hr
  rw [gamma_three_halves] at h
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * (Real.exp (-(s * ρ ^ 2)) * Real.exp (-(4 * s * x ^ 2))) =
      ∫ s in Ioi (0 : ℝ), s ^ ((3 / 2 : ℝ) - 1) * Real.exp (-((ρ ^ 2 + 4 * x ^ 2) * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [← Real.exp_add]; norm_num; left; congr 1; ring
  rw [h2, h, Fk, one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp



/-- the Gaussian-mixture integrand -/
noncomputable def gg (ρ : ℝ) (q : ℝ × ℝ) : ℝ :=
  q.1 ^ (1 / 2 : ℝ) * (Real.exp (-(q.1 * ρ ^ 2)) * Real.exp (-(4 * q.1 * q.2 ^ 2)))

theorem measurable_gg (ρ : ℝ) : Measurable (gg ρ) := by
  unfold gg; fun_prop

/-- inner integral over `x`. -/
theorem integral_gg_x (ρ s : ℝ) (hs : 0 < s) :
    ∫ x : ℝ, gg ρ (s, x) = (√π / 2) * Real.exp (-(s * ρ ^ 2)) := by
  have h := integral_gaussian (4 * s)
  have : ∀ x : ℝ, gg ρ (s, x) = s ^ (1 / 2 : ℝ) * Real.exp (-(s * ρ ^ 2)) * Real.exp (-(4 * s) * x ^ 2) := by
    intro x; simp only [gg]; ring_nf
  simp_rw [this, integral_const_mul, h]
  have h1 : √(π / (4 * s)) = √π / (2 * s ^ (1 / 2 : ℝ)) := by
    rw [Real.sqrt_div (Real.pi_pos.le), show (4 * s) = 2 ^ 2 * s by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num), ← Real.sqrt_eq_rpow s]
  rw [h1]
  have : 0 < s ^ (1 / 2 : ℝ) := by positivity
  field_simp

theorem integrable_gg {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (gg ρ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [integrable_prod_iff (measurable_gg ρ).aestronglyMeasurable]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have : ∀ x : ℝ, gg ρ (s, x) = s ^ (1 / 2 : ℝ) * Real.exp (-(s * ρ ^ 2)) * Real.exp (-(4 * s) * x ^ 2) := by
      intro x; simp only [gg]; ring_nf
    simp_rw [this]
    exact (integrable_exp_neg_mul_sq (by positivity)).const_mul _
  · have hn : ∀ s ∈ Ioi (0 : ℝ), ∫ x : ℝ, ‖gg ρ (s, x)‖ = (√π / 2) * Real.exp (-(s * ρ ^ 2)) := by
      intro s hs
      have hs' : 0 < s := hs
      rw [← integral_gg_x ρ s hs']
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [gg]
      rw [Real.norm_of_nonneg (by positivity)]
    have hi : IntegrableOn (fun s : ℝ => (√π / 2) * Real.exp (-(s * ρ ^ 2))) (Ioi 0) := by
      have : IntegrableOn (fun x : ℝ => √π / 2 * Real.exp (-ρ ^ 2 * x)) (Ioi 0) :=
        Integrable.const_mul (exp_neg_integrableOn_Ioi 0 (by positivity : 0 < ρ ^ 2)) _
      refine IntegrableOn.congr_fun this (fun s _ => ?_) measurableSet_Ioi
      show √π / 2 * Real.exp (-ρ ^ 2 * s) = √π / 2 * Real.exp (-(s * ρ ^ 2))
      congr 2; ring
    exact hi.congr_fun (fun s hs => (hn s hs).symm) measurableSet_Ioi



open Complex in
theorem inner_fourier_gg (ρ m s : ℝ) (hs : 0 < s) :
    ∫ x : ℝ, cexp (((-2 * π * x * m : ℝ) : ℂ) * I) * ((gg ρ (s, x) : ℝ) : ℂ) =
      (((√π / 2) * Real.exp (-(s * ρ ^ 2) - π ^ 2 * m ^ 2 / (4 * s)) : ℝ) : ℂ) := by
  set b : ℝ := 4 * s / π with hb
  have hbpos : 0 < b := by positivity
  have h1 : ∀ x : ℝ, cexp (((-2 * π * x * m : ℝ) : ℂ) * I) * ((gg ρ (s, x) : ℝ) : ℂ) =
      (((s ^ (1 / 2 : ℝ) * Real.exp (-(s * ρ ^ 2)) : ℝ)) : ℂ) *
        (cexp (((-2 * π * x * m : ℝ) : ℂ) * I) • cexp (-π * (b : ℂ) * (x : ℂ) ^ 2)) := by
    intro x
    simp only [gg, smul_eq_mul]
    have : (-(4 * s * x ^ 2) : ℝ) = -π * b * x ^ 2 := by rw [hb]; field_simp
    push_cast
    rw [show (Complex.exp (-(4 * (s : ℂ) * (x : ℂ) ^ 2))) = Complex.exp (-π * (b : ℂ) * (x : ℂ) ^ 2) by
      rw [hb]; push_cast; congr 1; field_simp]
    ring
  simp_rw [h1]
  rw [integral_const_mul, ← fourier_real_eq_integral_exp_smul, fourier_gaussian_pi (by simpa using hbpos)]
  have hc : (b : ℂ) ^ (1 / 2 : ℂ) = ((b ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hbpos.le]; push_cast; rfl
  rw [hc]
  have hb2 : b ^ (1 / 2 : ℝ) = 2 * s ^ (1 / 2 : ℝ) / √π := by
    rw [hb, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
      show (4 * s) = 2 ^ 2 * s by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have hs2 : 0 < s ^ (1 / 2 : ℝ) := by positivity
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have he : (-(π : ℂ) / (b : ℂ) * (m : ℂ) ^ 2) = ((-(π ^ 2 * m ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    rw [hb]; push_cast; field_simp
  beta_reduce
  rw [he, hb2]
  have : (((s ^ (1 / 2 : ℝ) * Real.exp (-(s * ρ ^ 2)) : ℝ)) : ℂ) *
      (1 / (((2 * s ^ (1 / 2 : ℝ) / √π : ℝ)) : ℂ) * cexp (((-(π ^ 2 * m ^ 2 / (4 * s)) : ℝ) : ℂ))) =
      (((s ^ (1 / 2 : ℝ) * Real.exp (-(s * ρ ^ 2)) * (1 / (2 * s ^ (1 / 2 : ℝ) / √π) *
        Real.exp (-(π ^ 2 * m ^ 2 / (4 * s)))) : ℝ)) : ℂ) := by
    push_cast; try rfl
  rw [this]
  congr 1
  rw [sub_eq_add_neg, Real.exp_add]
  field_simp



open Complex in
/-- Fourier transform of `x ↦ Fk ρ x`: `ρ ∫₀^∞ exp(−sρ² − π²m²/(4s)) ds`. -/
theorem fourier_Fk (ρ m : ℝ) (hρ : 0 < ρ) :
    𝓕 (fun x : ℝ => ((Fk ρ x : ℝ) : ℂ)) m =
      ((ρ * ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - π ^ 2 * m ^ 2 / (4 * s)) : ℝ) : ℂ) := by
  set Φ : ℝ → ℝ → ℂ := fun x s => cexp (((-2 * π * x * m : ℝ) : ℂ) * I) * ((gg ρ (s, x) : ℝ) : ℂ) with hΦdef
  have hΦ : Integrable (Function.uncurry Φ) ((volume : Measure ℝ).prod (volume.restrict (Ioi 0))) := by
    refine ((integrable_gg hρ).swap.ofReal (𝕜 := ℂ)).mono ?_
      (Filter.Eventually.of_forall fun q => ?_)
    · refine (Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.measurable_ofReal.comp ((measurable_gg ρ).comp measurable_swap)).aestronglyMeasurable
    · simp only [Φ, Function.uncurry, Prod.swap, norm_mul]
      have : ‖cexp (((-2 * π * q.1 * m : ℝ) : ℂ) * I)‖ = 1 := by
        rw [Complex.norm_exp_ofReal_mul_I]
      rw [this, one_mul]
      simp [Function.comp, Prod.swap]
  rw [fourier_real_eq_integral_exp_smul]
  have h1 : ∀ x : ℝ, cexp (((-2 * π * x * m : ℝ) : ℂ) * I) • ((Fk ρ x : ℝ) : ℂ) =
      (((2 * ρ / √π : ℝ)) : ℂ) * ∫ s in Ioi (0 : ℝ), Φ x s := by
    intro x
    rw [smul_eq_mul, Fk_eq_integral ρ x hρ]
    simp only [Φ]
    rw [integral_const_mul, integral_complex_ofReal]
    have : (∫ a in Ioi (0 : ℝ), gg ρ (a, x)) = ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * (Real.exp (-(s * ρ ^ 2)) * Real.exp (-(4 * s * x ^ 2))) := rfl
    rw [this]
    push_cast
    ring
  simp_rw [h1]
  rw [integral_const_mul, integral_integral_swap hΦ]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s (hs : 0 < s) => inner_fourier_gg ρ m s hs),
    integral_complex_ofReal, integral_const_mul]
  have hsp : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  rw [← Complex.ofReal_mul]
  congr 1
  rw [← mul_assoc]; congr 1; field_simp




open Complex in
/-- Macdonald integral bound. -/
theorem integral_bessel_le (ρ a : ℝ) (hρ : 0 < ρ) (ha : 0 < a) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s)) ≤
      (a / ρ) * (√(π / (2 * (a * ρ))) * Real.exp (1 / (2 * (a * ρ)) - a * ρ)) := by
  set κ : ℝ := 2 * ρ / a with hκ
  have hκpos : 0 < κ := by positivity
  set f : ℝ → ℂ := fun u => ((Real.exp (-((a * ρ) / 2 * (u + u⁻¹))) : ℝ) : ℂ) with hf
  have h1 : mellin (fun s : ℝ => f (κ * s)) 1 = (κ : ℂ) ^ (-(1 : ℂ)) • mellin f 1 :=
    mellin_comp_mul_left f 1 hκpos
  have h2 : (fun s : ℝ => f (κ * s)) = fun s : ℝ => ((Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    funext s
    simp only [hf]
    congr 2
    rw [hκ]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · field_simp
      ring
  rw [h2] at h1
  have h3 : mellin (fun s : ℝ => ((Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s)) : ℝ) : ℂ)) 1 =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    simp
  rw [h3] at h1
  have h4 : mellin f 1 = 2 * positiveAxisBesselK 1 (a * ρ) := by
    rw [positiveAxisBesselK_eq_mellin]; simp [hf]
  rw [h4] at h1
  have hK := norm_positiveAxisBesselK_le_sqrt_mul_exp 1 (a * ρ)
  have h5 := congrArg norm h1
  rw [Complex.cpow_neg_one, norm_smul, norm_mul, norm_inv] at h5
  simp only [Complex.norm_real, Real.norm_of_nonneg hκpos.le] at h5
  have hI : 0 ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s)) :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hI] at h5
  have h2n : ‖(2 : ℂ)‖ = 2 := by simp
  rw [h2n] at h5
  rw [h5, hκ]
  have : (2 * ρ / a)⁻¹ * (2 * ‖positiveAxisBesselK 1 (a * ρ)‖) = (a / ρ) * ‖positiveAxisBesselK 1 (a * ρ)‖ := by
    field_simp
  rw [this]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa using hK




/-- The Fourier coefficients `c_m(ρ) = ρ ∫₀^∞ exp(−sρ² − π²m²/(4s)) ds` of the periodised kernel. -/
noncomputable def cm (ρ : ℝ) (n : ℤ) : ℝ :=
  ρ * ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - π ^ 2 * (n : ℝ) ^ 2 / (4 * s))

theorem cm_nonneg (ρ : ℝ) (hρ : 0 < ρ) (n : ℤ) : 0 ≤ cm ρ n :=
  mul_nonneg hρ.le (setIntegral_nonneg measurableSet_Ioi fun _ _ => (Real.exp_pos _).le)

theorem cm_zero (ρ : ℝ) (hρ : 0 < ρ) : cm ρ 0 = 1 / ρ := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := ρ ^ 2) one_pos (by positivity)
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  unfold cm
  simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    zero_div, sub_zero]
  have : ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2)) = ∫ s in Ioi (0 : ℝ), Real.exp (-(ρ ^ 2 * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ => ?_
    rw [mul_comm]
  rw [this, h]; field_simp

/-- Bound of the nonzero coefficients, uniform for `ρ ≥ 1/4`. -/
theorem cm_le (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) (n : ℤ) (hn : n ≠ 0) :
    cm ρ n ≤ Real.exp (-(π * ρ)) *
      (6 * π * Real.exp (π / 4) * (|(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|))) := by
  have hρ0 : 0 < ρ := by linarith
  set a : ℝ := π * |(n : ℝ)| with ha
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    have : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
    have h2 : ((1 : ℤ) : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast this
    simpa using h2
  have hapos : 0 < a := by rw [ha]; positivity
  have hb := integral_bessel_le ρ a hρ0 hapos
  have hsq : a ^ 2 = π ^ 2 * (n : ℝ) ^ 2 := by rw [ha, mul_pow, sq_abs]
  have hcm : cm ρ n = ρ * ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s)) := by
    unfold cm; rw [hsq]
  have har : π / 4 ≤ a * ρ := by
    rw [ha]; nlinarith [Real.pi_pos, mul_le_mul hn1 hρ (by norm_num) (by linarith)]
  have h1 : √(π / (2 * (a * ρ))) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h2 : Real.exp (1 / (2 * (a * ρ)) - a * ρ) ≤ 3 * Real.exp (-(a * ρ)) := by
    rw [sub_eq_add_neg, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have : 1 / (2 * (a * ρ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    calc Real.exp (1 / (2 * (a * ρ))) ≤ Real.exp 1 := Real.exp_le_exp.2 this
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h3 : cm ρ n ≤ a * (2 * (3 * Real.exp (-(a * ρ)))) := by
    rw [hcm]
    calc ρ * ∫ s in Ioi (0 : ℝ), Real.exp (-(s * ρ ^ 2) - a ^ 2 / (4 * s))
        ≤ ρ * ((a / ρ) * (√(π / (2 * (a * ρ))) * Real.exp (1 / (2 * (a * ρ)) - a * ρ))) :=
          mul_le_mul_of_nonneg_left hb hρ0.le
      _ = a * (√(π / (2 * (a * ρ))) * Real.exp (1 / (2 * (a * ρ)) - a * ρ)) := by field_simp
      _ ≤ a * (2 * (3 * Real.exp (-(a * ρ)))) := by
          gcongr
  refine h3.trans ?_
  have h4 : Real.exp (-(a * ρ)) ≤ Real.exp (-(π * ρ)) * (Real.exp (π / 4) * Real.exp (-(π / 4) * |(n : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    rw [ha]
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn1), mul_nonneg Real.pi_pos.le (sub_nonneg.2 hρ),
      mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hn1)) (sub_nonneg.2 hρ)]
  calc a * (2 * (3 * Real.exp (-(a * ρ))))
      = 6 * a * Real.exp (-(a * ρ)) := by ring
    _ ≤ 6 * a * (Real.exp (-(π * ρ)) * (Real.exp (π / 4) * Real.exp (-(π / 4) * |(n : ℝ)|))) := by gcongr
    _ = _ := by rw [ha]; ring



theorem summable_Eb : Summable (fun n : ℤ => |(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|)) := by
  have hr : ‖Real.exp (-(π / 4))‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.2 (by have := Real.pi_pos; linarith)
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 hr
  have h' : Summable (fun n : ℕ => |((n : ℤ) : ℝ)| * Real.exp (-(π / 4) * |((n : ℤ) : ℝ)|)) := by
    refine h.congr fun n => ?_
    simp only [pow_one, Int.cast_natCast, Nat.abs_cast]
    rw [← Real.exp_natCast_mul]; congr 2; ring
  refine Summable.of_nat_of_neg h' ?_
  refine h'.congr fun n => ?_
  simp



theorem Fk_pos (ρ x : ℝ) (hρ : 0 < ρ) : 0 < Fk ρ x := by
  unfold Fk; positivity

theorem continuous_Fk (ρ : ℝ) (hρ : 0 < ρ) : Continuous (Fk ρ) := by
  unfold Fk
  refine continuous_const.mul (Continuous.rpow_const (by fun_prop) fun x => Or.inl (by positivity))

theorem Fk_le (ρ x : ℝ) (hρ : 0 < ρ) (hx : x ≠ 0) : Fk ρ x ≤ (ρ / 8) * |x| ^ (-(3 : ℝ)) := by
  unfold Fk
  have h4 : (4 * x ^ 2) = (2 * |x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have hx0 : 0 < |x| := abs_pos.2 hx
  have h1 : (ρ ^ 2 + 4 * x ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (4 * x ^ 2) ^ (-(3 / 2 : ℝ)) := by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ρ]) (by norm_num)
  have h2 : (4 * x ^ 2) ^ (-(3 / 2 : ℝ)) = (1 / 8) * |x| ^ (-(3 : ℝ)) := by
    rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [Real.mul_rpow (by norm_num) hx0.le]
    have e3 : (((2 : ℕ) : ℝ) * -(3 / 2 : ℝ)) = -(3 : ℝ) := by push_cast; ring
    rw [e3, Real.rpow_neg (by norm_num)]
    norm_num
  calc ρ * (ρ ^ 2 + 4 * x ^ 2) ^ (-(3 / 2 : ℝ)) ≤ ρ * ((4 * x ^ 2) ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left h1 hρ.le
    _ = _ := by rw [h2]; ring



theorem summable_cm (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) : Summable (cm ρ) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : Summable (fun n : ℤ => Real.exp (-(π * ρ)) *
      (6 * π * Real.exp (π / 4) * (|(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|))) +
      (if n = 0 then 1 / ρ else 0)) :=
    ((summable_Eb.mul_left (6 * π * Real.exp (π / 4))).mul_left _).add
      (hasSum_ite_eq (0 : ℤ) (1 / ρ)).summable
  refine Summable.of_nonneg_of_le (fun n => cm_nonneg ρ hρ0 n) (fun n => ?_) h1
  by_cases hn : n = 0
  · subst hn
    rw [cm_zero ρ hρ0]; simp only [if_true]
    have : 0 ≤ Real.exp (-(π * ρ)) * (6 * π * Real.exp (π / 4) * (|((0 : ℤ) : ℝ)| * Real.exp (-(π / 4) * |((0 : ℤ) : ℝ)|))) := by positivity
    linarith
  · rw [if_neg hn, add_zero]; exact cm_le ρ hρ n hn

theorem norm_fourier_coe (n : ℤ) (x : ℝ) : ‖fourier n (x : UnitAddCircle)‖ = 1 := by
  rw [fourier_coe_apply]
  have e : (2 * (π : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)) = ((2 * π * n * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.norm_exp_ofReal_mul_I]

/-- **Poisson summation for the kernel `Fk`**: `Σ_n Fk ρ (x+n) = Σ_n c_n(ρ) cos(2π n x)`. -/
theorem hasSum_cm_cos (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) (x : ℝ) :
    HasSum (fun n : ℤ => cm ρ n * Real.cos (2 * π * n * x)) (∑' n : ℤ, Fk ρ (x + n)) := by
  have hρ0 : 0 < ρ := by linarith
  set f : ℝ → ℂ := fun x => ((Fk ρ x : ℝ) : ℂ) with hf
  have hc : Continuous f := Complex.continuous_ofReal.comp (continuous_Fk ρ hρ0)
  have hdec : f =O[Filter.cocompact ℝ] (fun x : ℝ => |x| ^ (-(3 : ℝ))) := by
    refine Asymptotics.IsBigO.of_bound (ρ / 8) ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
    have hx' : x ≠ 0 := hx
    simp only [hf, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Fk_pos ρ x hρ0), abs_of_nonneg (by positivity : 0 ≤ |x| ^ (-(3 : ℝ)))]
    exact Fk_le ρ x hρ0 hx'
  have hF : ∀ n : ℤ, 𝓕 f (n : ℝ) = ((cm ρ n : ℝ) : ℂ) := by
    intro n
    rw [hf]
    rw [fourier_Fk ρ n hρ0]
    rfl
  have hsum : Summable fun n : ℤ => 𝓕 f (n : ℝ) := by
    simp_rw [hF]
    exact Complex.ofRealCLM.summable (summable_cm ρ hρ)
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc (b := 3) (by norm_num) hdec hsum x
  have hs2 : Summable fun n : ℤ => 𝓕 f n * fourier n (x : UnitAddCircle) := by
    refine Summable.of_norm ?_
    refine (summable_cm ρ hρ).congr fun n => ?_
    rw [norm_mul, hF n, norm_fourier_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (cm_nonneg ρ hρ0 n)]
  have hre := Complex.hasSum_re hs2.hasSum
  have e1 : (∑' n : ℤ, 𝓕 f n * fourier n (x : UnitAddCircle)) = ((∑' n : ℤ, Fk ρ (x + n) : ℝ) : ℂ) := by
    rw [← hP, Complex.ofReal_tsum]
  rw [e1, Complex.ofReal_re] at hre
  convert hre using 2 with n
  rw [hF n, fourier_coe_apply]
  have e : (2 * (π : ℂ) * Complex.I * (n : ℂ) * (x : ℂ) / ((1 : ℝ) : ℂ)) = ((2 * π * n * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]



/-- The absolute constant of the exponential decay. -/
noncomputable def Cpois : ℝ :=
  6 * π * Real.exp (π / 4) * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|)

/-- **Exponential decay of the periodised kernel**: for `ρ ≥ 1/4`,
`|Σ_n Fk ρ (x+n) − 1/ρ| ≤ Cpois · e^{−πρ}`. -/
theorem abs_tsum_Fk_sub_le (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) (x : ℝ) :
    |∑' n : ℤ, Fk ρ (x + n) - 1 / ρ| ≤ Cpois * Real.exp (-(π * ρ)) := by
  have hρ0 : 0 < ρ := by linarith
  have h := hasSum_cm_cos ρ hρ x
  have h0 := hasSum_ite_eq (0 : ℤ) (cm ρ 0 * Real.cos (2 * π * ((0 : ℤ) : ℝ) * x))
  have h2 := h.sub h0
  have hg : HasSum (fun n : ℤ => Real.exp (-(π * ρ)) *
      (6 * π * Real.exp (π / 4) * (|(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|))))
      (Real.exp (-(π * ρ)) * (6 * π * Real.exp (π / 4) * ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|))) :=
    ((summable_Eb.hasSum.mul_left (6 * π * Real.exp (π / 4))).mul_left _)
  have hb := tsum_of_norm_bounded hg (f := fun n : ℤ => cm ρ n * Real.cos (2 * π * n * x) -
      (if n = 0 then cm ρ 0 * Real.cos (2 * π * ((0 : ℤ) : ℝ) * x) else 0)) (fun n => ?_)
  · rw [h2.tsum_eq] at hb
    simp only [Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one, cm_zero ρ hρ0] at hb
    rw [Real.norm_eq_abs] at hb
    unfold Cpois
    linarith
  · by_cases hn : n = 0
    · subst hn; simp only [if_true, sub_self, norm_zero]; positivity
    · simp only [hn, if_false, sub_zero, norm_mul, Real.norm_eq_abs]
      rw [abs_of_nonneg (cm_nonneg ρ hρ0 n)]
      calc cm ρ n * |Real.cos (2 * π * n * x)| ≤ cm ρ n * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (cm_nonneg ρ hρ0 n)
        _ ≤ _ := by rw [mul_one]; exact cm_le ρ hρ n hn

end EinsteinSmallDiameter.Assembly.PotentialDecay
