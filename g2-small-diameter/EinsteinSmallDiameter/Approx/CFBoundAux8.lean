import EinsteinSmallDiameter.Approx.CFBoundAux7
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux2

/-!
# Sharp gradient of the array term (helper of `CFBound.lean`, lemma `hF_grad_sharp`)

`Aarr_near_grad`: `|DA(X)| ≤ C ε/L_T + 2g_s/|X|²` for `0 < |X| < L_T` (`fderiv_hArr`, `arrayPot_regular`).
`Aarr_deriv_bound`: `|D^kA| ≤ C ε σ^{-k}`, `σ = L_T + ρ_X`, away from the charges (no logarithm).
`Aarr_grad_sharp`: `|DA(X)| ≤ C ε/ρ + 2g_s/ρ²` when `ρ ≤` distance of `X` to every charge (periodicity `Aarr_shift`).
-/

open scoped ContDiff RealInnerProductSpace
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section Sharp

theorem Aarr_eq_hArr (P : Params) : Aarr P = fun X => Curv.hArr P X - 2 * Scales.ε P * Real.eulerMascheroniConstant := by
  funext X; rfl

/-- Gradient of the array term near a charge: `|DA(X)| ≤ C ε/L_T + 2g_s/|X|²` for `0 < |X| < L_T`. -/
theorem Aarr_near_grad : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3), X ≠ 0 → ‖X‖ < P.LT →
    ‖fderiv ℝ (Aarr P) X‖ ≤ C * Scales.ε P / P.LT + 2 * P.gs * (‖X‖ ^ 2)⁻¹ := by
  obtain ⟨CR, hCR, hCRb⟩ := arrayPot_regular
  refine ⟨|CR|, abs_nonneg _, fun P X hX0 hX => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hnX : 0 < ‖X‖ := norm_pos_iff.2 hX0
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  -- derivative of the regular part
  let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMX : M X ∈ Metric.ball (0 : Assembly.Potentials.E3) 1 := by
    rw [mem_ball_zero_iff]
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hκ0]
    rw [hκ, one_div, inv_mul_lt_iff₀ hLT]; linarith
  have hRd : ContDiffOn ℝ ∞ (fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) (Metric.ball 0 1) :=
    hCR.of_le (by exact_mod_cast le_top)
  have h1 := cfb_iter_comp_right _ _ Metric.isOpen_ball hRd M X hMX 1
  have h2 := hCRb 1 (by norm_num) (M X) hMX
  have h3 : ‖fderiv ℝ ((fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ∘ M) X‖ ≤ |CR| * κ := by
    rw [← norm_iteratedFDeriv_one]
    refine h1.trans ?_
    rw [pow_one]
    exact mul_le_mul (h2.trans (le_abs_self _)) hM (norm_nonneg _) (abs_nonneg _)
  have hreg : Curv.CM.hreg P = fun X => Scales.ε P * ((fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ∘ M) X := by
    funext X; rw [Curv.CM.hreg_eq]; simp [M, hκ]
  have hdreg : ‖fderiv ℝ (Curv.CM.hreg P) X‖ ≤ Scales.ε P * (|CR| * κ) := by
    have hdiff : DifferentiableAt ℝ ((fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ∘ M) X := by
      have : ContDiffAt ℝ ∞ (fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) (M X) :=
        hRd.contDiffAt (Metric.isOpen_ball.mem_nhds hMX)
      exact (this.comp X M.contDiff.contDiffAt).differentiableAt (by simp)
    rw [hreg, fderiv_const_mul hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left h3 hε
  have hAarr : fderiv ℝ (Aarr P) X = fderiv ℝ (Curv.hArr P) X := by
    rw [Aarr_eq_hArr]; exact fderiv_sub_const _
  rw [hAarr]
  refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (div_nonneg (mul_nonneg (abs_nonneg _) hε) hLT.le)
    (mul_nonneg (mul_nonneg (by norm_num) P.gs_pos.le) (inv_nonneg.2 (by positivity)))) (fun v => ?_)
  rw [Curv.CM.fderiv_hArr P X hX0 hX v]
  have e1 : abs ⟪X, v⟫ ≤ ‖X‖ * ‖v‖ := abs_real_inner_le_norm X v
  have e2 : |fderiv ℝ (Curv.CM.hreg P) X v| ≤ ‖fderiv ℝ (Curv.CM.hreg P) X‖ * ‖v‖ := by
    simpa using (fderiv ℝ (Curv.CM.hreg P) X).le_opNorm v
  have e3 : 2 * P.gs * (‖X‖ ^ 3)⁻¹ * ‖X‖ = 2 * P.gs * (‖X‖ ^ 2)⁻¹ := by field_simp
  calc |fderiv ℝ (Curv.CM.hreg P) X v + 2 * P.gs * (‖X‖ ^ 3)⁻¹ * ⟪X, v⟫|
      ≤ |fderiv ℝ (Curv.CM.hreg P) X v| + abs (2 * P.gs * (‖X‖ ^ 3)⁻¹ * ⟪X, v⟫) := abs_add_le _ _
    _ ≤ ‖fderiv ℝ (Curv.CM.hreg P) X‖ * ‖v‖ + 2 * P.gs * (‖X‖ ^ 3)⁻¹ * (‖X‖ * ‖v‖) := by
        have : abs (2 * P.gs * (‖X‖ ^ 3)⁻¹ * ⟪X, v⟫) ≤ 2 * P.gs * (‖X‖ ^ 3)⁻¹ * (‖X‖ * ‖v‖) := by
          rw [abs_mul, abs_of_nonneg (by have := P.gs_pos; positivity)]
          exact mul_le_mul_of_nonneg_left e1 (by have := P.gs_pos; positivity)
        linarith
    _ ≤ (|CR| * Scales.ε P / P.LT + 2 * P.gs * (‖X‖ ^ 2)⁻¹) * ‖v‖ := by
        have e4 : 2 * P.gs * (‖X‖ ^ 3)⁻¹ * (‖X‖ * ‖v‖) = 2 * P.gs * (‖X‖ ^ 2)⁻¹ * ‖v‖ := by
          rw [← e3]; ring
        rw [e4]
        have : ‖fderiv ℝ (Curv.CM.hreg P) X‖ ≤ |CR| * Scales.ε P / P.LT := by
          refine hdreg.trans (le_of_eq ?_)
          simp only [hκ]; ring
        nlinarith [mul_le_mul_of_nonneg_right this (norm_nonneg v)]

/-- Derivatives of order `1..3` of the array term at distance `≥ L_T/64` from the charges, WITHOUT the logarithm. -/
theorem Aarr_deriv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    ‖iteratedFDeriv ℝ k (Aarr P) X‖ ≤ C * Scales.ε P * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := cfb_array_unit
  refine ⟨Ca, hCa0, fun P X hd k hkpos hk => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set Y := κ • X with hY
  have hρY : rhoAx Y = κ * rhoAx X := fcC_rho_smul κ hκ0.le X
  have hdY : ∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • ez‖ := by
    intro j
    have e : Y - ((2 * j : ℝ)) • ez = κ • (X - ((2 * j : ℝ) * P.LT) • ez) := by
      simp only [hY, smul_sub, smul_smul]; congr 2; simp only [hκ]; field_simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    have := hd j
    calc (1 : ℝ) / 64 = κ * (P.LT / 64) := by simp only [hκ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hκ0.le
  obtain ⟨-, hk'⟩ := hCa Y hdY
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hnc := notCharge_of_dist P X hd
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMX : M X = Y := by simp [M, hY]
  have hcomp : ContDiffAt ℝ k (arrayPot ∘ M) X := by
    have h1 : ContDiffAt ℝ ∞ arrayPot (M X) := by
      rw [hMX]; exact hcd.contDiffAt (hopen.mem_nhds hnc)
    exact (h1.comp X M.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
  have e : Aarr P = (Scales.ε P • (arrayPot ∘ M)) + fun _ => -(2 * Scales.ε P * Real.eulerMascheroniConstant) := by
    funext X'; simp [Aarr, M, hκ]; ring
  have hsm : ContDiffAt ℝ k (Scales.ε P • (arrayPot ∘ M)) X := ContDiffAt.const_smul (Scales.ε P) hcomp
  rw [e, iteratedFDeriv_add_apply hsm contDiffAt_const, iteratedFDeriv_const_smul_apply hcomp,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hε]
  have h1 := cfb_iter_comp_right arrayPot chargesᶜ hopen hcd M X (by rw [hMX]; exact hnc) k
  rw [hMX] at h1
  have h2 := hk' k hkpos hk
  have h3 : ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Ca * (1 + rhoAx Y)⁻¹ ^ k * κ ^ k :=
    h1.trans (mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hM k) (by positivity)
      (mul_nonneg hCa0 (pow_nonneg (inv_nonneg.2 (by have : 0 ≤ rhoAx Y := Real.sqrt_nonneg _; linarith)) k)))
  have hσe : κ * (1 + rhoAx Y)⁻¹ = σ⁻¹ := by
    rw [hρY, hσ]; simp only [hκ]; field_simp
  have h4 : Ca * (1 + rhoAx Y)⁻¹ ^ k * κ ^ k = Ca * σ⁻¹ ^ k := by
    rw [← hσe, mul_pow]; ring
  rw [h4] at h3
  calc Scales.ε P * ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Scales.ε P * (Ca * σ⁻¹ ^ k) :=
      mul_le_mul_of_nonneg_left h3 hε
    _ = _ := by ring

theorem dist_charge_le' (LT : ℝ) (hLT : 0 < LT) (X : Assembly.Potentials.E3) :
    ∃ j : ℤ, ‖X - ((2 * j : ℝ) * LT) • ez‖ ≤ rhoAx X + LT ∧ |X 2 - (2 * j : ℝ) * LT| ≤ LT := by
  set j : ℤ := round (X 2 / (2 * LT)) with hj
  have hjb : |X 2 / (2 * LT) - j| ≤ 1 / 2 := by rw [hj]; exact abs_sub_round _
  have hz : |X 2 - (2 * j : ℝ) * LT| ≤ LT := by
    have : X 2 - (2 * j : ℝ) * LT = (2 * LT) * (X 2 / (2 * LT) - j) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  refine ⟨j, ?_, hz⟩
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have c0 : (X - ((2 * j : ℝ) * LT) • ez) 0 = X 0 := by simp [ez]
  have c1 : (X - ((2 * j : ℝ) * LT) • ez) 1 = X 1 := by simp [ez]
  have c2 : (X - ((2 * j : ℝ) * LT) • ez) 2 = X 2 - (2 * j : ℝ) * LT := by simp [ez]
  rw [c0, c1, c2]
  have hρ : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hρ2 : rhoAx X ^ 2 = X 0 ^ 2 + X 1 ^ 2 := by rw [rhoAx, Real.sq_sqrt (by positivity)]
  apply Real.sqrt_le_iff.2
  refine ⟨by positivity, ?_⟩
  simp only [Real.norm_eq_abs, sq_abs]
  have := abs_nonneg (X 2 - (2 * j : ℝ) * LT)
  nlinarith [sq_abs (X 2 - (2 * j : ℝ) * LT)]

theorem Aarr_shift (P : Params) (j : ℤ) (X : Assembly.Potentials.E3) :
    Aarr P (X + ((2 * j : ℝ) * P.LT) • ez) = Aarr P X := by
  have hLT := P.LT_pos
  unfold Aarr
  have e : (1 / P.LT) • (X + ((2 * j : ℝ) * P.LT) • ez) = (1 / P.LT) • X + ((2 * j : ℝ)) • ez := by
    rw [smul_add, smul_smul]; congr 2; field_simp
  rw [e, arrayPot_shift]

/-- Sharp gradient of the array term (no lower bound on the distance `ρ` to the charges):
`|DA(X)| ≤ C ε/ρ + 2g_s/ρ²`. -/
theorem Aarr_grad_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (ρ : ℝ), 0 < ρ → ∀ (X : Assembly.Potentials.E3),
    (∀ j : ℤ, ρ ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) →
    ‖fderiv ℝ (Aarr P) X‖ ≤ C * Scales.ε P / ρ + 2 * P.gs * (ρ ^ 2)⁻¹ := by
  obtain ⟨Cn, hCn0, hCn⟩ := Aarr_near_grad
  obtain ⟨Cd, hCd0, hCd⟩ := Aarr_deriv_bound
  refine ⟨Cn + Cd, add_nonneg hCn0 hCd0, fun P ρ hρ X hd => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  obtain ⟨j, hjn, hjz⟩ := dist_charge_le' P.LT hLT X
  set a : Assembly.Potentials.E3 := ((2 * j : ℝ) * P.LT) • ez with ha
  set X' : Assembly.Potentials.E3 := X - a with hX'
  have hXe : X = X' + a := by simp [hX']
  have hρd : ρ ≤ ‖X'‖ := hd j
  by_cases hnear : ‖X'‖ < P.LT / 64
  · have hshift : ‖fderiv ℝ (Aarr P) X‖ = ‖fderiv ℝ (Aarr P) X'‖ := by
      have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := Aarr P) 1 a X'
      have e : (fun z => Aarr P (z + a)) = Aarr P := funext (Aarr_shift P j)
      rw [e] at h
      rw [← norm_iteratedFDeriv_one, ← norm_iteratedFDeriv_one, hXe, ← h]
    rw [hshift]
    have hX0 : X' ≠ 0 := by intro h; rw [h, norm_zero] at hρd; linarith
    have h1 := hCn P X' hX0 (by linarith)
    have hρ' : ρ < P.LT / 64 := lt_of_le_of_lt hρd hnear
    have h2 : (‖X'‖ ^ 2)⁻¹ ≤ (ρ ^ 2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ.le hρd 2)
    have h3 : 1 / P.LT ≤ 1 / ρ := one_div_le_one_div_of_le hρ (by linarith)
    calc _ ≤ Cn * Scales.ε P / P.LT + 2 * P.gs * (‖X'‖ ^ 2)⁻¹ := h1
      _ ≤ (Cn + Cd) * Scales.ε P / ρ + 2 * P.gs * (ρ ^ 2)⁻¹ := by
          have e1 : Cn * Scales.ε P / P.LT = Cn * Scales.ε P * (1 / P.LT) := by ring
          have e2 : (Cn + Cd) * Scales.ε P / ρ = (Cn + Cd) * Scales.ε P * (1 / ρ) := by ring
          rw [e1, e2]
          have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCn0 hε)
          have h4 : Cn * Scales.ε P * (1 / ρ) ≤ (Cn + Cd) * Scales.ε P * (1 / ρ) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            nlinarith [mul_nonneg hCd0 hε]
          have h5 : 2 * P.gs * (‖X'‖ ^ 2)⁻¹ ≤ 2 * P.gs * (ρ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left h2 (by have := P.gs_pos; positivity)
          linarith
  · push_neg at hnear
    have hall : ∀ j' : ℤ, P.LT / 64 ≤ ‖X - ((2 * j' : ℝ) * P.LT) • ez‖ := by
      intro j'
      by_cases hjj : j' = j
      · subst hjj; exact hnear
      · have hm : (1 : ℝ) ≤ |(j' : ℝ) - j| := by
          have : (1 : ℤ) ≤ |j' - j| := Int.one_le_abs (sub_ne_zero.2 hjj)
          exact_mod_cast this
        have h2 : (X - ((2 * j' : ℝ) * P.LT) • ez) 2 = X 2 - (2 * j' : ℝ) * P.LT := by simp [ez]
        have hn2 : |(X - ((2 * j' : ℝ) * P.LT) • ez) 2| ≤ ‖X - ((2 * j' : ℝ) * P.LT) • ez‖ := by
          simpa using PiLp.norm_apply_le (X - ((2 * j' : ℝ) * P.LT) • ez) 2
        rw [h2] at hn2
        refine le_trans ?_ hn2
        set u : ℝ := X 2 - (2 * j : ℝ) * P.LT with hu
        have e : X 2 - (2 * j' : ℝ) * P.LT = u - 2 * ((j' : ℝ) - j) * P.LT := by rw [hu]; ring
        rw [e]
        have h5 := abs_sub u (u - 2 * ((j' : ℝ) - j) * P.LT)
        have e2 : u - (u - 2 * ((j' : ℝ) - j) * P.LT) = 2 * ((j' : ℝ) - j) * P.LT := by ring
        rw [e2, abs_mul, abs_mul, abs_of_pos hLT] at h5
        simp only [abs_two] at h5
        nlinarith [mul_le_mul_of_nonneg_right hm hLT.le]
    have h1 := hCd P X hall 1 le_rfl (by norm_num)
    have hρσ : ρ ≤ P.LT + rhoAx X := hρd.trans (by
      calc ‖X'‖ = ‖X - ((2 * j : ℝ) * P.LT) • ez‖ := rfl
        _ ≤ rhoAx X + P.LT := hjn
        _ = P.LT + rhoAx X := by ring)
    have hσ0 : 0 < P.LT + rhoAx X := by have : 0 ≤ rhoAx X := Real.sqrt_nonneg _; linarith
    rw [← norm_iteratedFDeriv_one]
    refine h1.trans ?_
    rw [pow_one]
    have h6 : (P.LT + rhoAx X)⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρ hρσ
    have h7 : Cd * Scales.ε P * (P.LT + rhoAx X)⁻¹ ≤ Cd * Scales.ε P * ρ⁻¹ :=
      mul_le_mul_of_nonneg_left h6 (mul_nonneg hCd0 hε)
    have h8 : Cd * Scales.ε P * ρ⁻¹ ≤ (Cn + Cd) * Scales.ε P / ρ := by
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hρ.le)
      nlinarith [mul_nonneg hCn0 hε]
    have h9 : 0 ≤ 2 * P.gs * (ρ ^ 2)⁻¹ := by have := P.gs_pos; positivity
    linarith

end Sharp

end EinsteinSmallDiameter.Approx.BulkTorsion
