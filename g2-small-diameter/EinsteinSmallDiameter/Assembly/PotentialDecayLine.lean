import EinsteinSmallDiameter.Assembly.Potentials
import EinsteinSmallDiameter.Assembly.PotentialDecayPoisson
import Mathlib.Analysis.Normed.Group.Tannery

open MeasureTheory Real Set Filter Topology
open EinsteinSmallDiameter.Assembly.Potentials

namespace EinsteinSmallDiameter.Assembly.PotentialDecay

/-- The array potential on the vertical line at horizontal distance `ρ`, as a function of `(ρ,z)`. -/
noncomputable def Phi (ρ z : ℝ) : ℝ :=
  -2 * (1 / √(ρ ^ 2 + (z + 0) ^ 2) + ∑' j : ℕ, gTerm ρ j z)

/-- `Hd ρ t = ρ / (ρ²+t²)^{3/2}`: minus the `ρ`-derivative of `1/√(ρ²+t²)`. -/
noncomputable def Hd (ρ t : ℝ) : ℝ := ρ / (√(ρ ^ 2 + t ^ 2)) ^ 3

theorem hasDerivAt_inv_sqrt (t ρ : ℝ) (h : ρ ^ 2 + t ^ 2 ≠ 0) :
    HasDerivAt (fun ρ : ℝ => 1 / √(ρ ^ 2 + t ^ 2)) (-Hd ρ t) ρ := by
  have hpos : 0 < ρ ^ 2 + t ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have h1 : HasDerivAt (fun ρ : ℝ => ρ ^ 2 + t ^ 2) (2 * ρ) ρ := by
    simpa using ((hasDerivAt_id ρ).pow 2).add_const (t ^ 2)
  have h2 := h1.sqrt h
  have hs : 0 < √(ρ ^ 2 + t ^ 2) := Real.sqrt_pos.2 hpos
  have h3 := h2.inv hs.ne'
  rw [Hd]
  convert h3 using 1
  · funext ρ; simp
  · have : (√(ρ ^ 2 + t ^ 2)) ^ 2 = ρ ^ 2 + t ^ 2 := Real.sq_sqrt hpos.le
    field_simp

theorem abs_Hd_le (ρ t : ℝ) (ht : t ≠ 0) : |Hd ρ t| ≤ 1 / t ^ 2 := by
  have hpos : 0 < ρ ^ 2 + t ^ 2 := by positivity
  have hs : 0 < √(ρ ^ 2 + t ^ 2) := Real.sqrt_pos.2 hpos
  have hsq : (√(ρ ^ 2 + t ^ 2)) ^ 2 = ρ ^ 2 + t ^ 2 := Real.sq_sqrt hpos.le
  have hρ : |ρ| ≤ √(ρ ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  unfold Hd
  rw [abs_div, abs_of_pos (pow_pos hs 3), div_le_div_iff₀ (pow_pos hs 3) (by positivity)]
  have : (√(ρ ^ 2 + t ^ 2)) ^ 3 = √(ρ ^ 2 + t ^ 2) * (√(ρ ^ 2 + t ^ 2)) ^ 2 := by ring
  rw [hsq] at this
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg t), sq_nonneg ρ, mul_nonneg hs.le (sq_nonneg ρ)]



theorem summable_gTerm (ρ : ℝ) (hρ : 0 < ρ) (z : ℝ) : Summable fun j : ℕ => gTerm ρ j z := by
  set X : E3 := EuclideanSpace.single (0 : Fin 3) ρ with hX
  have h := summable_arrTerm (X + (z - X 2) • ez)
  have hr : rhoAx X = ρ := by
    unfold rhoAx; simp [hX, Real.sqrt_sq hρ.le]
  refine h.congr fun j => ?_
  rw [arrTerm_line, hr]

/-- `|z + ∓2(n+1)| ≥ n+1` for `|z| ≤ 1`. -/
theorem abs_shift_ge (z : ℝ) (hz : |z| ≤ 1) (n : ℕ) :
    ((n : ℝ) + 1) ≤ |z + -(2 * ((n : ℝ) + 1))| ∧ ((n : ℝ) + 1) ≤ |z + 2 * ((n : ℝ) + 1)| := by
  have h := abs_le.1 hz
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith



theorem hasDerivAt_Phi (z : ℝ) (hz : |z| ≤ 1) (ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun ρ => Phi ρ z)
      (2 * (Hd ρ z + ∑' j : ℕ, (Hd ρ (z + -(2 * ((j : ℝ) + 1))) + Hd ρ (z + 2 * ((j : ℝ) + 1))))) ρ := by
  have hne : ∀ (t : ℝ), t ≠ 0 → ∀ y : ℝ, y ^ 2 + t ^ 2 ≠ 0 := fun t ht y => by positivity
  have hg : ∀ (n : ℕ) (y : ℝ), HasDerivAt (fun y => gTerm y n z)
      (-Hd y (z + -(2 * ((n : ℝ) + 1))) + -Hd y (z + 2 * ((n : ℝ) + 1))) y := by
    intro n y
    have h1 : z + -(2 * ((n : ℝ) + 1)) ≠ 0 := by
      have := (abs_shift_ge z hz n).1; intro h; rw [h] at this; simp at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h2 : z + 2 * ((n : ℝ) + 1) ≠ 0 := by
      have := (abs_shift_ge z hz n).2; intro h; rw [h] at this; simp at this; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have a := hasDerivAt_inv_sqrt (z + -(2 * ((n : ℝ) + 1))) y (hne _ h1 y)
    have b := hasDerivAt_inv_sqrt (z + 2 * ((n : ℝ) + 1)) y (hne _ h2 y)
    have := (a.add b).sub_const (1 / ((n : ℝ) + 1))
    exact this
  have hbd : ∀ (n : ℕ) (y : ℝ), ‖-Hd y (z + -(2 * ((n : ℝ) + 1))) + -Hd y (z + 2 * ((n : ℝ) + 1))‖ ≤
      2 / ((n : ℝ) + 1) ^ 2 := by
    intro n y
    have h1 := abs_shift_ge z hz n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have e1 := abs_Hd_le y (z + -(2 * ((n : ℝ) + 1))) (by intro h; have := h1.1; rw [h] at this; simp at this; linarith)
    have e2 := abs_Hd_le y (z + 2 * ((n : ℝ) + 1)) (by intro h; have := h1.2; rw [h] at this; simp at this; linarith)
    have c1 : 1 / (z + -(2 * ((n : ℝ) + 1))) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [← sq_abs]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le h1.1 2)
    have c2 : 1 / (z + 2 * ((n : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [← sq_abs]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le h1.2 2)
    rw [Real.norm_eq_abs]
    calc |-Hd y (z + -(2 * ((n : ℝ) + 1))) + -Hd y (z + 2 * ((n : ℝ) + 1))|
        ≤ |-Hd y (z + -(2 * ((n : ℝ) + 1)))| + |-Hd y (z + 2 * ((n : ℝ) + 1))| := abs_add_le _ _
      _ ≤ 1 / ((n : ℝ) + 1) ^ 2 + 1 / ((n : ℝ) + 1) ^ 2 := by
          rw [abs_neg, abs_neg]; linarith
      _ = 2 / ((n : ℝ) + 1) ^ 2 := by ring
  have hser := hasDerivAt_tsum (summable_inv_sq_succ 2) hg hbd (summable_gTerm ρ hρ z) ρ
  have h0 := hasDerivAt_inv_sqrt (z + 0) ρ (by positivity)
  have h3 := (h0.add hser).const_mul (-2)
  unfold Phi
  convert h3 using 1
  have e : ∀ n : ℕ, (-Hd ρ (z + -(2 * ((n : ℝ) + 1))) + -Hd ρ (z + 2 * ((n : ℝ) + 1))) =
      -(Hd ρ (z + -(2 * ((n : ℝ) + 1))) + Hd ρ (z + 2 * ((n : ℝ) + 1))) := fun n => by ring
  simp_rw [e, tsum_neg, add_zero]
  ring



theorem Fk_half (ρ t : ℝ) : Fk ρ (t / 2) = Hd ρ t := by
  unfold Fk Hd
  have h4 : ρ ^ 2 + 4 * (t / 2) ^ 2 = ρ ^ 2 + t ^ 2 := by ring
  rw [h4]
  have hpos : 0 ≤ ρ ^ 2 + t ^ 2 := by positivity
  generalize ρ ^ 2 + t ^ 2 = a at hpos ⊢
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (a ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul hpos, Real.rpow_neg hpos]
  norm_num [div_eq_mul_inv]

theorem Fk_shift (ρ z : ℝ) (n : ℤ) : Fk ρ (z / 2 + n) = Hd ρ (z + 2 * n) := by
  rw [← Fk_half]; congr 1; ring

theorem summable_Hd_shift (ρ z : ℝ) (hz : |z| ≤ 1) :
    Summable (fun n : ℤ => Hd ρ (z + 2 * (n : ℝ))) := by
  have hb : ∀ j : ℕ, |Hd ρ (z + 2 * (((j : ℤ) + 1 : ℤ) : ℝ))| ≤ 1 / ((j : ℝ) + 1) ^ 2 ∧
      |Hd ρ (z + 2 * ((-((j : ℤ) + 1) : ℤ) : ℝ))| ≤ 1 / ((j : ℝ) + 1) ^ 2 := by
    intro j
    have h1 := abs_shift_ge z hz j
    have hn : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    constructor
    · have e : z + 2 * (((j : ℤ) + 1 : ℤ) : ℝ) = z + 2 * ((j : ℝ) + 1) := by push_cast; ring
      rw [e]
      refine (abs_Hd_le ρ _ (by intro h; have := h1.2; rw [h] at this; simp at this; linarith)).trans ?_
      rw [← sq_abs]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le h1.2 2)
    · have e : z + 2 * ((-((j : ℤ) + 1) : ℤ) : ℝ) = z + -(2 * ((j : ℝ) + 1)) := by push_cast; ring
      rw [e]
      refine (abs_Hd_le ρ _ (by intro h; have := h1.1; rw [h] at this; simp at this; linarith)).trans ?_
      rw [← sq_abs]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hn.le h1.1 2)
  have hu : Summable fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 2 := by
    simpa using summable_inv_sq_succ 1
  have hs1 : Summable fun j : ℕ => Hd ρ (z + 2 * (((j : ℤ) + 1 : ℤ) : ℝ)) :=
    Summable.of_norm_bounded hu fun j => by rw [Real.norm_eq_abs]; exact (hb j).1
  have hs2 : Summable fun j : ℕ => Hd ρ (z + 2 * ((-((j : ℤ) + 1) : ℤ) : ℝ)) :=
    Summable.of_norm_bounded hu fun j => by rw [Real.norm_eq_abs]; exact (hb j).2
  refine Summable.of_nat_of_neg_add_one ?_ hs2
  rw [← summable_nat_add_iff 1]
  refine hs1.congr fun j => ?_
  push_cast; rfl



theorem tsum_Hd_split (ρ z : ℝ) (hz : |z| ≤ 1) :
    ∑' n : ℤ, Hd ρ (z + 2 * (n : ℝ)) =
      Hd ρ z + ∑' j : ℕ, (Hd ρ (z + -(2 * ((j : ℝ) + 1))) + Hd ρ (z + 2 * ((j : ℝ) + 1))) := by
  have hs := summable_Hd_shift ρ z hz
  have hN : Summable fun n : ℕ => Hd ρ (z + 2 * ((n : ℤ) : ℝ)) :=
    hs.comp_injective (i := fun n : ℕ => (n : ℤ)) Nat.cast_injective
  have hNeg : Summable fun n : ℕ => Hd ρ (z + 2 * ((-((n : ℤ) + 1) : ℤ) : ℝ)) :=
    hs.comp_injective (i := fun n : ℕ => (-((n : ℤ) + 1))) (by intro a b h; simp only at h; omega)
  have key := tsum_of_nat_of_neg_add_one (f := fun n : ℤ => Hd ρ (z + 2 * (n : ℝ))) hN hNeg
  rw [key, hN.tsum_eq_zero_add]
  have hN1 : Summable fun n : ℕ => Hd ρ (z + 2 * ((((n + 1 : ℕ) : ℤ)) : ℝ)) := (summable_nat_add_iff 1).2 hN
  have e1 : ∀ j : ℕ, Hd ρ (z + 2 * ((((j + 1 : ℕ) : ℤ)) : ℝ)) = Hd ρ (z + 2 * ((j : ℝ) + 1)) := by
    intro j; push_cast; rfl
  have e2 : ∀ j : ℕ, Hd ρ (z + 2 * ((-((j : ℤ) + 1) : ℤ) : ℝ)) = Hd ρ (z + -(2 * ((j : ℝ) + 1))) := by
    intro j; congr 1; push_cast; ring
  simp_rw [e1] at hN1 ⊢
  simp_rw [e2] at hNeg ⊢
  rw [hNeg.tsum_add hN1]
  simp only [Nat.cast_zero, Int.cast_zero, mul_zero, add_zero]
  ring



/-- The mean of `arrayPot` over a period at distance `ρ`. -/
noncomputable def Mean (ρ : ℝ) : ℝ := 2 * Real.log (ρ / 4) + 2 * Real.eulerMascheroniConstant

/-- The oscillating part. -/
noncomputable def uu (ρ z : ℝ) : ℝ := Phi ρ z - Mean ρ

theorem hasDerivAt_uu (z : ℝ) (hz : |z| ≤ 1) (ρ : ℝ) (hρ : 0 < ρ) :
    HasDerivAt (fun ρ => uu ρ z) (2 * ∑' n : ℤ, Fk ρ (z / 2 + n) - 2 / ρ) ρ := by
  have h1 := hasDerivAt_Phi z hz ρ hρ
  have h2 : HasDerivAt Mean (2 / ρ) ρ := by
    have := ((hasDerivAt_id ρ).div_const 4).log (by simp [hρ.ne'])
    have := (this.const_mul 2).add_const (2 * Real.eulerMascheroniConstant)
    convert this using 1
    · funext x
      simp only [Mean, id]
      first | done | ring
    · simp only [id]
      first | done | field_simp
  have h3 := h1.sub h2
  have e : ∑' n : ℤ, Fk ρ (z / 2 + n) = Hd ρ z + ∑' j : ℕ,
      (Hd ρ (z + -(2 * ((j : ℝ) + 1))) + Hd ρ (z + 2 * ((j : ℝ) + 1))) := by
    rw [← tsum_Hd_split ρ z hz]
    exact tsum_congr fun n => Fk_shift ρ z n
  rw [e]
  exact h3

theorem abs_deriv_uu_le (z : ℝ) (hz : |z| ≤ 1) (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) :
    |2 * ∑' n : ℤ, Fk ρ (z / 2 + n) - 2 / ρ| ≤ 2 * Cpois * Real.exp (-(π * ρ)) := by
  have h := abs_tsum_Fk_sub_le ρ hρ (z / 2)
  have : 2 * ∑' n : ℤ, Fk ρ (z / 2 + n) - 2 / ρ = 2 * (∑' n : ℤ, Fk ρ (z / 2 + n) - 1 / ρ) := by ring
  rw [this, abs_mul, abs_two]
  linarith

theorem abs_uu_le_of_tendsto (z : ℝ) (hz : |z| ≤ 1)
    (hlim : Tendsto (fun R => uu R z) atTop (𝓝 0)) (ρ₀ : ℝ) (hρ₀ : 1 / 4 ≤ ρ₀) :
    |uu ρ₀ z| ≤ (2 * Cpois / π) * Real.exp (-(π * ρ₀)) := by
  have hC : 0 ≤ Cpois := by
    unfold Cpois
    have : 0 ≤ ∑' n : ℤ, |(n : ℝ)| * Real.exp (-(π / 4) * |(n : ℝ)|) :=
      tsum_nonneg fun n => by positivity
    positivity
  have hπ := Real.pi_pos
  have hbound : ∀ R : ℝ, ρ₀ ≤ R → |uu R z - uu ρ₀ z| ≤ (2 * Cpois / π) * Real.exp (-(π * ρ₀)) := by
    intro R hR
    have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary'
      (f := fun x => uu x z - uu ρ₀ z) (a := ρ₀) (b := R)
      (f' := fun x => 2 * ∑' n : ℤ, Fk x (z / 2 + n) - 2 / x)
      (B := fun x => (2 * Cpois / π) * (Real.exp (-(π * ρ₀)) - Real.exp (-(π * x))))
      (B' := fun x => 2 * Cpois * Real.exp (-(π * x)))
      ?_ ?_ ?_ ?_ ?_ ?_ (show R ∈ Icc ρ₀ R from ⟨hR, le_rfl⟩)
    · rw [Real.norm_eq_abs] at hmain
      refine hmain.trans ?_
      have : 0 ≤ (2 * Cpois / π) * Real.exp (-(π * R)) := by positivity
      linarith
    · intro x hx
      exact ((hasDerivAt_uu z hz x (by linarith [hx.1])).continuousAt.sub continuousAt_const).continuousWithinAt
    · intro x hx
      exact ((hasDerivAt_uu z hz x (by linarith [hx.1])).sub_const _).hasDerivWithinAt
    · simp
    · exact (Continuous.continuousOn (by fun_prop))
    · intro x hx
      have : HasDerivAt (fun x : ℝ => (2 * Cpois / π) * (Real.exp (-(π * ρ₀)) - Real.exp (-(π * x))))
          (2 * Cpois * Real.exp (-(π * x))) x := by
        have h := ((hasDerivAt_id x).const_mul (-π)).exp
        have h2 := (h.const_sub (Real.exp (-(π * ρ₀)))).const_mul (2 * Cpois / π)
        convert h2 using 1
        · simp
        · simp; field_simp
      exact this.hasDerivWithinAt
    · intro x hx
      exact abs_deriv_uu_le z hz x (by linarith [hx.1])
  have hlim2 : Tendsto (fun R => |uu R z - uu ρ₀ z|) atTop (𝓝 |0 - uu ρ₀ z|) :=
    (hlim.sub tendsto_const_nhds).abs
  have := le_of_tendsto hlim2 (eventually_atTop.2 ⟨ρ₀, fun R hR => hbound R hR⟩)
  simpa using this



theorem abs_Hd_le' (ρ t : ℝ) (h : 0 < ρ ^ 2 + t ^ 2) : |Hd ρ t| ≤ 1 / (ρ ^ 2 + t ^ 2) := by
  have hs : 0 < √(ρ ^ 2 + t ^ 2) := Real.sqrt_pos.2 h
  have hsq : (√(ρ ^ 2 + t ^ 2)) ^ 2 = ρ ^ 2 + t ^ 2 := Real.sq_sqrt h.le
  have hρ : |ρ| ≤ √(ρ ^ 2 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
  unfold Hd
  rw [abs_div, abs_of_pos (pow_pos hs 3), div_le_div_iff₀ (pow_pos hs 3) h]
  have : (√(ρ ^ 2 + t ^ 2)) ^ 3 = √(ρ ^ 2 + t ^ 2) * (√(ρ ^ 2 + t ^ 2)) ^ 2 := by ring
  rw [hsq] at this
  rw [this]
  nlinarith [mul_le_mul_of_nonneg_right hρ h.le]

/-- Lipschitz estimate for `t ↦ 1/√(R²+t²)` away from the origin. -/
theorem lip_inv_sqrt (R a b c : ℝ) (hR : 0 < R) (hc : 0 ≤ c) (h : ∀ t ∈ Set.uIcc a b, c ≤ |t|) :
    |1 / √(R ^ 2 + a ^ 2) - 1 / √(R ^ 2 + b ^ 2)| ≤ |a - b| / (R ^ 2 + c ^ 2) := by
  have hf : ∀ t ∈ Set.uIcc a b, HasDerivWithinAt (fun t : ℝ => 1 / √(R ^ 2 + t ^ 2)) (-Hd t R) (Set.uIcc a b) t := by
    intro t _
    have := hasDerivAt_inv_sqrt R t (by positivity)
    refine this.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · exact Filter.Eventually.of_forall fun x => by simp only [add_comm]
    · simp only [add_comm]
  have hb : ∀ t ∈ Set.uIcc a b, ‖-Hd t R‖ ≤ 1 / (R ^ 2 + c ^ 2) := by
    intro t ht
    rw [norm_neg, Real.norm_eq_abs]
    refine (abs_Hd_le' t R (by positivity)).trans ?_
    have h1 : c ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ hc (h t ht) 2
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hf hb
    (Set.right_mem_uIcc) (Set.left_mem_uIcc)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
  refine this.trans (le_of_eq ?_)
  ring



/-- Tail sum controlling the `z`-oscillation. -/
noncomputable def sumB (R : ℝ) : ℝ := ∑' j : ℕ, 1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2)

theorem summable_B (R : ℝ) : Summable fun j : ℕ => 1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (summable_inv_sq_succ 1)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [sq_nonneg R]

theorem abs_gTerm_sub_le (R : ℝ) (hR : 0 < R) (z z' : ℝ) (hz : |z| ≤ 1) (hz' : |z'| ≤ 1) (j : ℕ) :
    |gTerm R j z - gTerm R j z'| ≤ 2 * |z - z'| * (1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hz1 := abs_le.1 hz
  have hz1' := abs_le.1 hz'
  have hzz : |z - z'| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz1.1, hz1.2, hz1'.1, hz1'.2]
  have hc : (0 : ℝ) ≤ 2 * j + 1 := by positivity
  have e1 := lip_inv_sqrt R (z + -(2 * ((j : ℝ) + 1))) (z' + -(2 * ((j : ℝ) + 1))) (2 * j + 1) hR hc (by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rw [abs_of_nonpos (by rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hz1.1, hz1.2, hz1'.1, hz1'.2])]
    rcases ht with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hz1.1, hz1.2, hz1'.1, hz1'.2])
  have e2 := lip_inv_sqrt R (z + 2 * ((j : ℝ) + 1)) (z' + 2 * ((j : ℝ) + 1)) (2 * j + 1) hR hc (by
    intro t ht
    rw [Set.mem_uIcc] at ht
    rw [abs_of_nonneg (by rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hz1.1, hz1.2, hz1'.1, hz1'.2])]
    rcases ht with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hz1.1, hz1.2, hz1'.1, hz1'.2])
  have d1 : |(z + -(2 * ((j : ℝ) + 1))) - (z' + -(2 * ((j : ℝ) + 1)))| = |z - z'| := by congr 1; ring
  have d2 : |(z + 2 * ((j : ℝ) + 1)) - (z' + 2 * ((j : ℝ) + 1))| = |z - z'| := by congr 1; ring
  rw [d1] at e1; rw [d2] at e2
  have hp : 0 < R ^ 2 + (2 * (j : ℝ) + 1) ^ 2 := by positivity
  have f1 : |z - z'| / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2) = |z - z'| * (1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) := by
    rw [mul_one_div]
  have : gTerm R j z - gTerm R j z' =
      (1 / √(R ^ 2 + (z + -(2 * ((j : ℝ) + 1))) ^ 2) - 1 / √(R ^ 2 + (z' + -(2 * ((j : ℝ) + 1))) ^ 2)) +
      (1 / √(R ^ 2 + (z + 2 * ((j : ℝ) + 1)) ^ 2) - 1 / √(R ^ 2 + (z' + 2 * ((j : ℝ) + 1)) ^ 2)) := by
    unfold gTerm; ring
  rw [this]
  calc _ ≤ |1 / √(R ^ 2 + (z + -(2 * ((j : ℝ) + 1))) ^ 2) - 1 / √(R ^ 2 + (z' + -(2 * ((j : ℝ) + 1))) ^ 2)| +
      |1 / √(R ^ 2 + (z + 2 * ((j : ℝ) + 1)) ^ 2) - 1 / √(R ^ 2 + (z' + 2 * ((j : ℝ) + 1)) ^ 2)| := abs_add_le _ _
    _ ≤ _ := by linarith



theorem abs_Phi_sub_le (R : ℝ) (hR : 0 < R) (z z' : ℝ) (hz : |z| ≤ 1) (hz' : |z'| ≤ 1) :
    |Phi R z - Phi R z'| ≤ (2 / R ^ 2 + 4 * sumB R) * |z - z'| := by
  have h0 := lip_inv_sqrt R (z + 0) (z' + 0) 0 hR le_rfl (by intro t _; simp)
  have h0' : |1 / √(R ^ 2 + (z + 0) ^ 2) - 1 / √(R ^ 2 + (z' + 0) ^ 2)| ≤ |z - z'| / R ^ 2 := by
    simpa using h0
  have hsub : ∑' j : ℕ, gTerm R j z - ∑' j : ℕ, gTerm R j z' = ∑' j : ℕ, (gTerm R j z - gTerm R j z') :=
    ((summable_gTerm R hR z).tsum_sub (summable_gTerm R hR z')).symm
  have hB : HasSum (fun j : ℕ => 2 * |z - z'| * (1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2))) (2 * |z - z'| * sumB R) :=
    (summable_B R).hasSum.mul_left _
  have hts := tsum_of_norm_bounded hB (f := fun j : ℕ => gTerm R j z - gTerm R j z')
    (fun j => by rw [Real.norm_eq_abs]; exact abs_gTerm_sub_le R hR z z' hz hz' j)
  rw [Real.norm_eq_abs, ← hsub] at hts
  have : Phi R z - Phi R z' = -2 * ((1 / √(R ^ 2 + (z + 0) ^ 2) - 1 / √(R ^ 2 + (z' + 0) ^ 2)) +
      (∑' j : ℕ, gTerm R j z - ∑' j : ℕ, gTerm R j z')) := by unfold Phi; ring
  rw [this, abs_mul, abs_neg, abs_two]
  have := abs_add_le (1 / √(R ^ 2 + (z + 0) ^ 2) - 1 / √(R ^ 2 + (z' + 0) ^ 2))
    (∑' j : ℕ, gTerm R j z - ∑' j : ℕ, gTerm R j z')
  have e : |z - z'| / R ^ 2 = |z - z'| * (1 / R ^ 2) := by rw [mul_one_div]
  have e2 : (2 / R ^ 2 + 4 * sumB R) * |z - z'| = 2 * (|z - z'| * (1 / R ^ 2) + 2 * |z - z'| * sumB R) := by
    field_simp
    ring
  rw [e2]
  nlinarith

theorem continuousOn_Phi (R : ℝ) (hR : 0 < R) : ContinuousOn (Phi R) (Set.uIcc (-1) 1) := by
  have hI : Set.uIcc (-1 : ℝ) 1 = Set.Icc (-1) 1 := Set.uIcc_of_le (by norm_num)
  rw [hI]
  have hL : 0 ≤ 2 / R ^ 2 + 4 * sumB R := by
    have : 0 ≤ sumB R := tsum_nonneg fun j => by positivity
    positivity
  have := LipschitzOnWith.of_dist_le_mul (K := ⟨2 / R ^ 2 + 4 * sumB R, hL⟩) (f := Phi R) (s := Set.Icc (-1) 1)
    (fun z hz z' hz' => by
      rw [Real.dist_eq, Real.dist_eq]
      have hz1 : |z| ≤ 1 := abs_le.2 ⟨hz.1, hz.2⟩
      have hz2 : |z'| ≤ 1 := abs_le.2 ⟨hz'.1, hz'.2⟩
      exact abs_Phi_sub_le R hR z z' hz1 hz2)
  exact this.continuousOn

theorem tendsto_sumB : Tendsto sumB atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := (atTop : Filter ℝ))
    (f := fun (R : ℝ) (j : ℕ) => 1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) (g := fun _ => (0 : ℝ))
    (bound := fun j : ℕ => 1 / (2 * (j : ℝ) + 1) ^ 2)
    (by
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) (summable_inv_sq_succ 1)
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith)
    (fun j => by
      have hc : (0 : ℝ) < (2 * (j : ℝ) + 1) ^ 2 := by positivity
      have : Tendsto (fun R : ℝ => R ^ 2 + (2 * (j : ℝ) + 1) ^ 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop (by norm_num))
      simpa using this.inv_tendsto_atTop.const_mul 1 |>.congr (fun R => by simp))
    (Filter.Eventually.of_forall fun R j => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg R]))
  show Tendsto (fun R : ℝ => ∑' j : ℕ, 1 / (R ^ 2 + (2 * (j : ℝ) + 1) ^ 2)) atTop (𝓝 0)
  simpa using h



/-- Zero mean over a period: `(1/2) ∫_{-1}^{1} Phi R z dz = Mean R` (from `arrayPot_mean`). -/
theorem mean_Phi (R : ℝ) (hR : 0 < R) : (1 / 2) * ∫ z in (-1 : ℝ)..1, Phi R z = Mean R := by
  set X : E3 := EuclideanSpace.single (0 : Fin 3) R with hX
  have hr : rhoAx X = R := by
    unfold rhoAx; simp [hX, Real.sqrt_sq hR.le]
  have h := arrayPot_mean_aux X (by rw [hr]; exact hR)
  rw [hr] at h
  have e : ∀ z : ℝ, arrayPot (X + (z - X 2) • ez) = Phi R z := by
    intro z
    rw [arrayPot_line, hr]; rfl
  simp_rw [e] at h
  exact h

theorem abs_uu_le (R : ℝ) (hR : 0 < R) (z : ℝ) (hz : |z| ≤ 1) :
    |uu R z| ≤ 2 * (2 / R ^ 2 + 4 * sumB R) := by
  have hint : IntervalIntegrable (Phi R) volume (-1) 1 := (continuousOn_Phi R hR).intervalIntegrable
  have h1 : uu R z = (1 / 2) * ∫ z' in (-1 : ℝ)..1, (Phi R z - Phi R z') := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    unfold uu
    rw [← mean_Phi R hR]
    ring
  have hL : 0 ≤ 2 / R ^ 2 + 4 * sumB R := by
    have : 0 ≤ sumB R := tsum_nonneg fun j => by positivity
    positivity
  have hb : ‖∫ z' in (-1 : ℝ)..1, (Phi R z - Phi R z')‖ ≤ (2 * (2 / R ^ 2 + 4 * sumB R)) * |1 - (-1)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun z' hz' => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hz'
    rw [Real.norm_eq_abs]
    have hz2 : |z'| ≤ 1 := abs_le.2 ⟨hz'.1.le, hz'.2⟩
    refine (abs_Phi_sub_le R hR z z' hz hz2).trans ?_
    have : |z - z'| ≤ 2 := by
      rw [abs_le]; have := abs_le.1 hz; have := abs_le.1 hz2; constructor <;> linarith
    exact mul_le_mul_of_nonneg_left this hL |>.trans (le_of_eq (by ring))
  rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs] at hb
  norm_num at hb
  linarith

theorem tendsto_uu (z : ℝ) (hz : |z| ≤ 1) : Tendsto (fun R => uu R z) atTop (𝓝 0) := by
  have h4 : Tendsto (fun R : ℝ => 2 * (2 / R ^ 2 + 4 * sumB R)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun R : ℝ => 2 / R ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
    have := (h2.add (tendsto_sumB.const_mul 4)).const_mul 2
    simpa using this
  refine squeeze_zero_norm' ?_ h4
  filter_upwards [eventually_gt_atTop 0] with R hR
  rw [Real.norm_eq_abs]
  exact abs_uu_le R hR z hz

theorem abs_uu_le_exp (z : ℝ) (hz : |z| ≤ 1) (ρ : ℝ) (hρ : 1 / 4 ≤ ρ) :
    |Phi ρ z - Mean ρ| ≤ (2 * Cpois / π) * Real.exp (-(π * ρ)) :=
  abs_uu_le_of_tendsto z hz (tendsto_uu z hz) ρ hρ

end EinsteinSmallDiameter.Assembly.PotentialDecay
