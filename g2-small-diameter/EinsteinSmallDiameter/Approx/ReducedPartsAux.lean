import EinsteinSmallDiameter.Approx.Verify
import EinsteinSmallDiameter.Existence.BlowupKernelAsm

/-!
# Helpers for `reduced_integral'` (`Approx/ReducedParts.lean`)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ReducedPartsAux

/-- Abstract form of `reduced_integral`: a probability measure with the volume bound `μ{ρ ≤ sL} ≤ C₁ s²`;
the integral of `(τ (A + g/ρ) + 1_{ρ ≤ 4R} g⁻¹) (ρ/L)^{-1/3}` is at most an explicit constant. -/
theorem red_abs {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ρ : X → ℝ} (hρ : Measurable ρ) {L C₁ g R τ A : ℝ} (hL : 0 < L) (hg : 0 < g) (hR : 0 < R)
    (hτ : 0 ≤ τ) (hA : 0 ≤ A)
    (hpos : ∀ x, 0 < ρ x) (hle : ∀ x, ρ x ≤ L) (hgρ : ∀ x, g ≤ ρ x)
    (hmeas : ∀ s ∈ Ioc (0 : ℝ) 1, μ {x | ρ x ≤ s * L} ≤ ENNReal.ofReal (C₁ * s ^ 2)) :
    ∫⁻ x, ENNReal.ofReal ((τ * (A + g / ρ x) + (if ρ x ≤ 4 * R then g⁻¹ else 0)) *
        (ρ x / L) ^ (-1 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (τ * A * (1 + C₁ * |(-1 / 3 : ℝ)| / (2 + (-1 / 3 : ℝ))) +
        τ * (g / L) * (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ))) +
        g⁻¹ * (g / L) ^ (-1 / 3 : ℝ) * (C₁ * (4 * R / L) ^ 2)) := by
  have hC : 1 ≤ C₁ := by
    have h := hmeas 1 ⟨one_pos, le_rfl⟩
    have h1 : μ {x | ρ x ≤ 1 * L} = 1 := by
      have : {x | ρ x ≤ 1 * L} = univ := by ext x; simp [hle x]
      rw [this]; simp
    rw [h1] at h
    rw [ENNReal.one_le_ofReal] at h
    simpa using h
  have hρL : ∀ x, 0 < ρ x / L := fun x => div_pos (hpos x) hL
  have hw1 := Existence.lintegral_rpow_le_of_meas_le μ hρ hL hpos hle (δ := -1 / 3) (C₁ := C₁)
    (by norm_num) (by norm_num) hmeas
  have hw2 := Existence.lintegral_rpow_le_of_meas_le μ hρ hL hpos hle (δ := -4 / 3) (C₁ := C₁)
    (by norm_num) (by norm_num) hmeas
  set S : Set X := {x | ρ x ≤ 4 * R} with hS
  have hSm : MeasurableSet S := measurableSet_le hρ measurable_const
  set c3 : ℝ := g⁻¹ * (g / L) ^ (-1 / 3 : ℝ) with hc3
  have hc3pos : 0 ≤ c3 := by
    have : 0 ≤ (g / L) ^ (-1 / 3 : ℝ) := Real.rpow_nonneg (div_pos hg hL).le _
    positivity
  -- pointwise bound
  have hpt : ∀ x, ENNReal.ofReal ((τ * (A + g / ρ x) + (if ρ x ≤ 4 * R then g⁻¹ else 0)) *
        (ρ x / L) ^ (-1 / 3 : ℝ)) ≤
      (ENNReal.ofReal (τ * A) * ENNReal.ofReal ((ρ x / L) ^ (-1 / 3 : ℝ)) +
        ENNReal.ofReal (τ * (g / L)) * ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ))) +
        S.indicator (fun _ => ENNReal.ofReal c3) x := by
    intro x
    have hw0 : 0 ≤ (ρ x / L) ^ (-1 / 3 : ℝ) := Real.rpow_nonneg (hρL x).le _
    have hsplit : (ρ x / L) ^ (-4 / 3 : ℝ) = (ρ x / L)⁻¹ * (ρ x / L) ^ (-1 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (hρL x)]; norm_num
    have hI : (if ρ x ≤ 4 * R then g⁻¹ else 0) * (ρ x / L) ^ (-1 / 3 : ℝ) ≤
        (if ρ x ≤ 4 * R then c3 else 0) := by
      split_ifs with h
      · rw [hc3]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hg.le)
        exact Real.rpow_le_rpow_of_nonpos (div_pos hg hL)
          (div_le_div_of_nonneg_right (hgρ x) hL.le) (by norm_num)
      · simp
    have hreal : (τ * (A + g / ρ x) + (if ρ x ≤ 4 * R then g⁻¹ else 0)) *
        (ρ x / L) ^ (-1 / 3 : ℝ) ≤
        (τ * A * (ρ x / L) ^ (-1 / 3 : ℝ) + τ * (g / L) * (ρ x / L) ^ (-4 / 3 : ℝ)) +
          (if ρ x ≤ 4 * R then c3 else 0) := by
      have e : τ * (g / ρ x) * (ρ x / L) ^ (-1 / 3 : ℝ) =
          τ * (g / L) * (ρ x / L) ^ (-4 / 3 : ℝ) := by
        rw [hsplit]
        have := (hpos x).ne'
        field_simp
      nlinarith [hI, e]
    have hnn1 : 0 ≤ τ * A * (ρ x / L) ^ (-1 / 3 : ℝ) := by positivity
    have hnn2 : 0 ≤ τ * (g / L) * (ρ x / L) ^ (-4 / 3 : ℝ) :=
      mul_nonneg (by have := div_pos hg hL; positivity) (Real.rpow_nonneg (hρL x).le _)
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    have hind : ENNReal.ofReal (if ρ x ≤ 4 * R then c3 else 0) =
        S.indicator (fun _ => ENNReal.ofReal c3) x := by
      by_cases h : ρ x ≤ 4 * R
      · have : x ∈ S := h
        simp [h, Set.indicator_of_mem this]
      · have : x ∉ S := h
        simp [h, Set.indicator_of_notMem this]
    rw [← hind]
    refine (ENNReal.ofReal_add_le).trans ?_
    gcongr
    refine (ENNReal.ofReal_add_le).trans ?_
    gcongr
    · rw [ENNReal.ofReal_mul (by positivity)]
    · rw [ENNReal.ofReal_mul (by have := div_pos hg hL; positivity)]
  calc _ ≤ ∫⁻ x, ((ENNReal.ofReal (τ * A) * ENNReal.ofReal ((ρ x / L) ^ (-1 / 3 : ℝ)) +
        ENNReal.ofReal (τ * (g / L)) * ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ))) +
        S.indicator (fun _ => ENNReal.ofReal c3) x) ∂μ := lintegral_mono hpt
    _ = (ENNReal.ofReal (τ * A) * ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ (-1 / 3 : ℝ)) ∂μ +
        ENNReal.ofReal (τ * (g / L)) * ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ)) ∂μ) +
        ENNReal.ofReal c3 * μ S := by
      have m1 : Measurable fun x => ENNReal.ofReal ((ρ x / L) ^ (-1 / 3 : ℝ)) :=
        ((hρ.div_const L).pow_const _).ennreal_ofReal
      have m2 : Measurable fun x => ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ)) :=
        ((hρ.div_const L).pow_const _).ennreal_ofReal
      rw [lintegral_add_right _ (measurable_const.indicator hSm),
        lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2,
        lintegral_indicator_const hSm]
    _ ≤ _ := by
      have hμS : μ S ≤ ENNReal.ofReal (C₁ * (4 * R / L) ^ 2) := by
        by_cases h : 4 * R ≤ L
        · have hs : (4 * R / L) ∈ Ioc (0 : ℝ) 1 :=
            ⟨by positivity, (div_le_one hL).2 h⟩
          have := hmeas _ hs
          rwa [div_mul_cancel₀ _ hL.ne'] at this
        · have h1 : 1 ≤ 4 * R / L := by
            rw [le_div_iff₀ hL]; linarith [not_le.1 h]
          calc μ S ≤ 1 := prob_le_one
            _ ≤ ENNReal.ofReal (C₁ * (4 * R / L) ^ 2) := by
              rw [← ENNReal.ofReal_one]
              refine ENNReal.ofReal_le_ofReal ?_
              nlinarith
      have hτA : 0 ≤ τ * A := mul_nonneg hτ hA
      have hτg : 0 ≤ τ * (g / L) := mul_nonneg hτ (div_pos hg hL).le
      calc _ ≤ (ENNReal.ofReal (τ * A) * ENNReal.ofReal (1 + C₁ * |(-1 / 3 : ℝ)| / (2 + (-1 / 3 : ℝ))) +
            ENNReal.ofReal (τ * (g / L)) *
              ENNReal.ofReal (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ)))) +
            ENNReal.ofReal c3 * ENNReal.ofReal (C₁ * (4 * R / L) ^ 2) := by gcongr
        _ = _ := by
          have a1 : 0 ≤ 1 + C₁ * |(-1 / 3 : ℝ)| / (2 + (-1 / 3 : ℝ)) := by
            norm_num [abs_of_neg]; positivity
          have a2 : 0 ≤ 1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ)) := by
            norm_num [abs_of_neg]; positivity
          rw [← ENNReal.ofReal_mul hτA, ← ENNReal.ofReal_mul hτg, ← ENNReal.ofReal_mul hc3pos,
            ← ENNReal.ofReal_add (mul_nonneg hτA a1) (mul_nonneg hτg a2),
            ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hτA a1) (mul_nonneg hτg a2))
              (mul_nonneg hc3pos (by positivity))]

/-- Scalar bookkeeping of `reduced_integral'`: with `τ L = t`, `g / L = c t³`, the explicit bound
of `red_abs` is at most `(A κ₁ + c t³ κ₂ + K t) τ`. -/
theorem red_scalar {g L t c τ C₁ R₁ A : ℝ} (hg : 0 < g) (hL : 0 < L) (ht : 0 < t) (hc : 0 < c)
    (hτ : 0 < τ) (hτL : τ * L = t) (hgL : g / L = c * t ^ 3) :
    τ * A * (1 + C₁ * |(-1 / 3 : ℝ)| / (2 + (-1 / 3 : ℝ))) +
        τ * (g / L) * (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ))) +
        g⁻¹ * (g / L) ^ (-1 / 3 : ℝ) * (C₁ * (4 * (R₁ * g) / L) ^ 2) ≤
      (A * (1 + C₁ / 5) + c * t ^ 3 * (1 + 2 * C₁) + (16 * C₁ * R₁ ^ 2 * c ^ (2 / 3 : ℝ)) * t) * τ := by
  have e1 : (1 + C₁ * |(-1 / 3 : ℝ)| / (2 + (-1 / 3 : ℝ))) = 1 + C₁ / 5 := by
    norm_num [abs_of_neg]; ring
  have e2 : (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ))) = 1 + 2 * C₁ := by
    norm_num [abs_of_neg]; ring
  rw [e1, e2]
  set u := g / L with hu
  have hu0 : 0 < u := by rw [hu]; positivity
  have hgu : g = u * L := by rw [hu]; field_simp
  have hpow : u ^ (-1 / 3 : ℝ) * u ^ 2 = u * u ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hu0, ← Real.rpow_one_add' hu0.le (by norm_num)]
    norm_num
  have hu23 : u ^ (2 / 3 : ℝ) = c ^ (2 / 3 : ℝ) * t ^ 2 := by
    rw [hgL, Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast t 3,
      ← Real.rpow_mul ht.le]
    norm_num
  have hgi : g⁻¹ * u = 1 / L := by rw [hgu]; field_simp
  have hτ' : τ = t / L := by rw [← hτL]; field_simp
  have h3 : g⁻¹ * u ^ (-1 / 3 : ℝ) * (C₁ * (4 * (R₁ * g) / L) ^ 2) =
      (16 * C₁ * R₁ ^ 2 * c ^ (2 / 3 : ℝ)) * t * τ := by
    have h4 : (4 * (R₁ * g) / L) = 4 * R₁ * u := by rw [hu]; field_simp
    rw [h4]
    have : g⁻¹ * u ^ (-1 / 3 : ℝ) * (C₁ * (4 * R₁ * u) ^ 2) =
        g⁻¹ * (u ^ (-1 / 3 : ℝ) * u ^ 2) * (16 * C₁ * R₁ ^ 2) := by ring
    rw [this, hpow, hu23]
    have : g⁻¹ * (u * (c ^ (2 / 3 : ℝ) * t ^ 2)) * (16 * C₁ * R₁ ^ 2) =
        (g⁻¹ * u) * (c ^ (2 / 3 : ℝ) * t ^ 2) * (16 * C₁ * R₁ ^ 2) := by ring
    rw [this, hgi, hτ']
    field_simp
  rw [h3, hgL]
  apply le_of_eq
  ring

/-- The two extra terms `g/ρ² + e/ρ` of the pointwise bound, against `(ρ/L)^{-1/3}`. -/
theorem red_abs2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {ρ : X → ℝ} (hρ : Measurable ρ) {L C₁ g e : ℝ} (hL : 0 < L) (hg : 0 < g) (he : 0 ≤ e)
    (hpos : ∀ x, 0 < ρ x) (hle : ∀ x, ρ x ≤ L) (hgρ : ∀ x, g ≤ ρ x)
    (hmeas : ∀ s ∈ Ioc (0 : ℝ) 1, μ {x | ρ x ≤ s * L} ≤ ENNReal.ofReal (C₁ * s ^ 2)) :
    ∫⁻ x, ENNReal.ofReal ((g / ρ x ^ 2 + e / ρ x) * (ρ x / L) ^ (-1 / 3 : ℝ)) ∂μ ≤
      ENNReal.ofReal (g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) * (1 + C₁ * |(-11 / 6 : ℝ)| / (2 + (-11 / 6 : ℝ))) +
        e / L * (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ)))) := by
  have hρL : ∀ x, 0 < ρ x / L := fun x => div_pos (hpos x) hL
  have hu : 0 < g / L := div_pos hg hL
  have hw1 := Existence.lintegral_rpow_le_of_meas_le μ hρ hL hpos hle (δ := -11 / 6) (C₁ := C₁)
    (by norm_num) (by norm_num) hmeas
  have hw2 := Existence.lintegral_rpow_le_of_meas_le μ hρ hL hpos hle (δ := -4 / 3) (C₁ := C₁)
    (by norm_num) (by norm_num) hmeas
  have hC : 1 ≤ C₁ := by
    have h := hmeas 1 ⟨one_pos, le_rfl⟩
    have h1 : μ {x | ρ x ≤ 1 * L} = 1 := by
      have : {x | ρ x ≤ 1 * L} = univ := by ext x; simp [hle x]
      rw [this]; simp
    rw [h1] at h
    rw [ENNReal.one_le_ofReal] at h
    simpa using h
  have ca : 0 ≤ g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) := by positivity
  have cb : 0 ≤ e / L := by positivity
  have hpt : ∀ x, ENNReal.ofReal ((g / ρ x ^ 2 + e / ρ x) * (ρ x / L) ^ (-1 / 3 : ℝ)) ≤
      ENNReal.ofReal (g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ)) * ENNReal.ofReal ((ρ x / L) ^ (-11 / 6 : ℝ)) +
        ENNReal.ofReal (e / L) * ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ)) := by
    intro x
    have hx := hρL x
    have e1 : (ρ x / L) ^ (-7 / 3 : ℝ) = (ρ x / L) ^ (-1 / 2 : ℝ) * (ρ x / L) ^ (-11 / 6 : ℝ) := by
      rw [← Real.rpow_add hx]; norm_num
    have e2 : (ρ x / L) ^ (-4 / 3 : ℝ) = (ρ x / L)⁻¹ * (ρ x / L) ^ (-1 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hx]; norm_num
    have e3 : (ρ x / L) ^ (-7 / 3 : ℝ) = (ρ x / L)⁻¹ ^ 2 * (ρ x / L) ^ (-1 / 3 : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
        ← Real.rpow_add hx]; norm_num
    have hle1 : (ρ x / L) ^ (-1 / 2 : ℝ) ≤ (g / L) ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hu (div_le_div_of_nonneg_right (hgρ x) hL.le) (by norm_num)
    have hreal : (g / ρ x ^ 2 + e / ρ x) * (ρ x / L) ^ (-1 / 3 : ℝ) ≤
        g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) * (ρ x / L) ^ (-11 / 6 : ℝ) +
          e / L * (ρ x / L) ^ (-4 / 3 : ℝ) := by
      have hxx := (hpos x).ne'
      have t1 : g / ρ x ^ 2 * (ρ x / L) ^ (-1 / 3 : ℝ) =
          g / L ^ 2 * (ρ x / L) ^ (-7 / 3 : ℝ) := by
        rw [e3]; field_simp
      have t2 : e / ρ x * (ρ x / L) ^ (-1 / 3 : ℝ) = e / L * (ρ x / L) ^ (-4 / 3 : ℝ) := by
        rw [e2]; field_simp
      have t3 : g / L ^ 2 * (ρ x / L) ^ (-7 / 3 : ℝ) ≤
          g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) * (ρ x / L) ^ (-11 / 6 : ℝ) := by
        rw [e1, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx.le _)
        exact mul_le_mul_of_nonneg_left hle1 (by positivity)
      rw [add_mul, t1, t2]
      linarith
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    refine (ENNReal.ofReal_add_le).trans ?_
    rw [ENNReal.ofReal_mul ca, ENNReal.ofReal_mul cb]
  have m1 : Measurable fun x => ENNReal.ofReal ((ρ x / L) ^ (-11 / 6 : ℝ)) :=
    ((hρ.div_const L).pow_const _).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ)) :=
    ((hρ.div_const L).pow_const _).ennreal_ofReal
  calc _ ≤ ∫⁻ x, (ENNReal.ofReal (g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ)) *
        ENNReal.ofReal ((ρ x / L) ^ (-11 / 6 : ℝ)) +
        ENNReal.ofReal (e / L) * ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ))) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal (g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ)) *
          ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ (-11 / 6 : ℝ)) ∂μ +
        ENNReal.ofReal (e / L) * ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ (-4 / 3 : ℝ)) ∂μ := by
      rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2]
    _ ≤ ENNReal.ofReal (g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ)) *
          ENNReal.ofReal (1 + C₁ * |(-11 / 6 : ℝ)| / (2 + (-11 / 6 : ℝ))) +
        ENNReal.ofReal (e / L) *
          ENNReal.ofReal (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ))) := by gcongr
    _ = _ := by
      have a1 : 0 ≤ 1 + C₁ * |(-11 / 6 : ℝ)| / (2 + (-11 / 6 : ℝ)) := by
        norm_num [abs_of_neg]; positivity
      have a2 : 0 ≤ 1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ)) := by
        norm_num [abs_of_neg]; positivity
      rw [← ENNReal.ofReal_mul ca, ← ENNReal.ofReal_mul cb,
        ← ENNReal.ofReal_add (mul_nonneg ca a1) (mul_nonneg cb a2)]

/-- Scalar bookkeeping for `red_abs2`: with `τ L = t`, `g/L = c t³`, `e = c t²`. -/
theorem red_scalar2 {g L t c τ C₁ e : ℝ} (hg : 0 < g) (hL : 0 < L) (ht : 0 < t) (hc : 0 < c)
    (hτL : τ * L = t) (hgL : g / L = c * t ^ 3) (he : e = c * t ^ 2) :
    g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) * (1 + C₁ * |(-11 / 6 : ℝ)| / (2 + (-11 / 6 : ℝ))) +
        e / L * (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ))) ≤
      (c ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * (1 + 11 * C₁) + c * t * (1 + 2 * C₁)) * τ := by
  have e1 : (1 + C₁ * |(-11 / 6 : ℝ)| / (2 + (-11 / 6 : ℝ))) = 1 + 11 * C₁ := by
    norm_num [abs_of_neg]; ring
  have e2 : (1 + C₁ * |(-4 / 3 : ℝ)| / (2 + (-4 / 3 : ℝ))) = 1 + 2 * C₁ := by
    norm_num [abs_of_neg]; ring
  rw [e1, e2]
  have hτ' : τ = t / L := by rw [← hτL]; field_simp
  have hu0 : 0 < g / L := by positivity
  have h1 : (g / L) ^ (-1 / 2 : ℝ) * (g / L) = (g / L) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add_one hu0.ne']; norm_num
  have h2 : (g / L) ^ (1 / 2 : ℝ) = c ^ (1 / 2 : ℝ) * (t * t ^ (1 / 2 : ℝ)) := by
    rw [hgL, Real.mul_rpow hc.le (by positivity), ← Real.rpow_natCast t 3,
      ← Real.rpow_mul ht.le]
    congr 1
    have : t ^ ((3 : ℕ) * (1 / 2 : ℝ)) = t ^ (1 + 1 / 2 : ℝ) := by norm_num
    rw [this, Real.rpow_add ht, Real.rpow_one]
  have h3 : g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) =
      c ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) * τ := by
    have : g / L ^ 2 * (g / L) ^ (-1 / 2 : ℝ) = ((g / L) ^ (-1 / 2 : ℝ) * (g / L)) / L := by
      field_simp
    rw [this, h1, h2, hτ']
    field_simp
  have h4 : e / L = c * t * τ := by
    rw [he, hτ']; field_simp
  rw [h3, h4]
  apply le_of_eq
  ring


end ReducedPartsAux
end Approx
end EinsteinSmallDiameter
