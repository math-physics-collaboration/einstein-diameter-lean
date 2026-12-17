import EinsteinSmallDiameter.Approx.CFBoundAux5

/-!
# Frame derivatives of the array terms of the potentials (helper of `CFBound.lean`)

`Tarr P X = χ(ρ_X/ρ₀)(ε·arrayPot(X/L_T) − 2εγ_E)` is the term of `h_σ` for one array, as a function of the transverse
coordinates; `cfb_arr_dbound`: `|E_l (Tarr ∘ X_b)| ≤ C ε log(1/ε) ρ^{-|l|}` for `|l| ≤ 3` when the point has distance `≥ ρ ≥ L_T/64`
from every charge of the array (`ρ ≤ L_b`) and `ρ_b ≤ 3L₂/4`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section Affine

theorem aff_iter {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (c : F) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y => L y + c) x‖ ≤ ‖L‖ ∧ ∀ k : ℕ, iteratedFDeriv ℝ (k + 2) (fun y => L y + c) x = 0 := by
  have hf : fderiv ℝ (fun y => L y + c) = fun _ => L := by funext y; simp
  constructor
  · have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun y => L y + c) (x := x) (n := 0)
    rw [hf] at this
    simp only [norm_iteratedFDeriv_zero] at this
    rw [← this]
  · intro k
    have := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := fun y => L y + c) (x := x) (n := k + 1)
    rw [hf, iteratedFDeriv_const_of_ne (by omega)] at this
    have h0 : ‖iteratedFDeriv ℝ (k + 2) (fun y => L y + c) x‖ = 0 := by simpa using this.symm
    exact norm_eq_zero.1 h0

/-- The transported frame fields `wArr` are affine. -/
theorem wArr_affine (P : Params) (a : Fin 6) : ∃ (L : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3)
    (c : Assembly.Potentials.E3), wArr P a = (fun X => L X + c) ∧ ‖L‖ ≤ 2 * Scales.mt P := by
  have hm : 0 < Scales.mt P := by unfold Scales.mt; have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  let e2 : Assembly.Potentials.E3 := EuclideanSpace.single (2 : Fin 3) (1:ℝ)
  have hLn : ∀ i : Fin 3, ‖((-2 * Scales.mt P) • (EuclideanSpace.proj i : Assembly.Potentials.E3 →L[ℝ] ℝ)).smulRight e2‖
      ≤ 2 * Scales.mt P := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun X => ?_)
    have hne : ‖e2‖ = 1 := by simp [e2]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, norm_smul,
      smul_eq_mul, Real.norm_eq_abs, hne]
    simp only [mul_one]
    show |(-2 * Scales.mt P) * X i| ≤ 2 * Scales.mt P * ‖X‖
    rw [abs_mul]
    have : |X i| ≤ ‖X‖ := by simpa using PiLp.norm_apply_le X i
    have h2 : |-2 * Scales.mt P| = 2 * Scales.mt P := by rw [abs_mul, abs_neg]; simp [abs_of_pos hm]
    rw [h2]; nlinarith [mul_le_mul_of_nonneg_left this hm.le]
  fin_cases a
  · exact ⟨0, 0, by funext X; simp [wArr], by simp; positivity⟩
  · exact ⟨_, 0, by funext X; simp [wArr, e2], hLn 1⟩
  · exact ⟨_, 0, by funext X; simp [wArr, e2], hLn 0⟩
  · exact ⟨0, EuclideanSpace.single 0 1, by funext X; simp [wArr], by simp; positivity⟩
  · exact ⟨0, EuclideanSpace.single 1 1, by funext X; simp [wArr], by simp; positivity⟩
  · exact ⟨0, EuclideanSpace.single 2 1, by funext X; simp [wArr], by simp; positivity⟩

end Affine

section Tarr

/-- The term of the array sum as a function of the transverse coordinates:
`T(X) = χ(ρ_X/ρ₀)(ε·arrayPot(X/L_T) − 2εγ_E)`, `ρ₀ = L₂/4`. -/
noncomputable def Tarr (P : Params) (X : Assembly.Potentials.E3) : ℝ :=
  cutoff (rhoAx X / (P.L2 / 4)) * (Scales.ε P * arrayPot ((1 / P.LT) • X) - 2 * Scales.ε P * Real.eulerMascheroniConstant)

/-- The second factor `ε·arrayPot(X/L_T) − 2εγ_E`. -/
noncomputable def Aarr (P : Params) (X : Assembly.Potentials.E3) : ℝ :=
  Scales.ε P * arrayPot ((1 / P.LT) • X) - 2 * Scales.ε P * Real.eulerMascheroniConstant

theorem notCharge_of_dist (P : Params) (X : Assembly.Potentials.E3)
    (hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) : (1 / P.LT) • X ∉ charges := by
  rintro ⟨j, hj⟩
  have hLT := P.LT_pos
  have hX : X = ((2 * j : ℝ) * P.LT) • ez := by
    have h2 : X = P.LT • ((1 / P.LT) • X) := by rw [smul_smul]; field_simp; simp
    rw [h2, hj, smul_smul]; congr 1; ring
  have h := hd j
  rw [← hX, sub_self, norm_zero] at h
  linarith

theorem contDiffAt_Aarr (P : Params) (X : Assembly.Potentials.E3) (hX : (1 / P.LT) • X ∉ charges) :
    ContDiffAt ℝ ∞ (Aarr P) X := by
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  have h1 : ContDiffAt ℝ ∞ arrayPot ((1 / P.LT) • X) := hcd.contDiffAt (hopen.mem_nhds hX)
  have h2 : ContDiffAt ℝ ∞ (fun X : Assembly.Potentials.E3 => (1 / P.LT) • X) X :=
    (contDiff_id.const_smul (1 / P.LT)).contDiffAt
  exact (contDiffAt_const.mul (h1.comp X h2)).sub contDiffAt_const

theorem Aarr_iter_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (Aarr P) X‖ ≤
      C * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := cfb_array_unit
  refine ⟨Ca + 2 * |Real.eulerMascheroniConstant|, by positivity, fun P X hd k hk => ?_⟩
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
  obtain ⟨h0, hk'⟩ := hCa Y hdY
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hone : 1 ≤ 1 + Real.log (1 + rhoAx X / P.LT) := by
    have : 0 ≤ Real.log (1 + rhoAx X / P.LT) := Real.log_nonneg (by have := div_nonneg hρ0 hLT.le; linarith)
    linarith
  have hnc := notCharge_of_dist P X hd
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    show |Aarr P X| ≤ _
    unfold Aarr
    have e1 : |arrayPot Y| ≤ Ca * (1 + Real.log (1 + rhoAx Y)) := h0
    rw [hρY] at e1
    have e2 : κ * rhoAx X = rhoAx X / P.LT := by simp only [hκ]; ring
    rw [e2] at e1
    calc |Scales.ε P * arrayPot Y - 2 * Scales.ε P * Real.eulerMascheroniConstant|
        ≤ |Scales.ε P * arrayPot Y| + |2 * Scales.ε P * Real.eulerMascheroniConstant| := abs_sub _ _
      _ ≤ Scales.ε P * (Ca * (1 + Real.log (1 + rhoAx X / P.LT))) + 2 * Scales.ε P * |Real.eulerMascheroniConstant| := by
          rw [abs_mul, abs_of_nonneg hε, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Scales.ε P)]
          exact add_le_add (mul_le_mul_of_nonneg_left e1 hε) le_rfl
      _ ≤ _ := by nlinarith [mul_nonneg hε (abs_nonneg Real.eulerMascheroniConstant)]
  · let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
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
    have h5 : Scales.ε P * ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Scales.ε P * (Ca * σ⁻¹ ^ k) :=
      mul_le_mul_of_nonneg_left h3 hε
    have hpow : 0 ≤ σ⁻¹ ^ k := by positivity
    have h6 : Ca ≤ (Ca + 2 * |Real.eulerMascheroniConstant|) * (1 + Real.log (1 + rhoAx X / P.LT)) := by
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ Ca + 2 * |Real.eulerMascheroniConstant|)
        (by linarith : 0 ≤ Real.log (1 + rhoAx X / P.LT)), abs_nonneg Real.eulerMascheroniConstant]
    calc Scales.ε P * ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Scales.ε P * (Ca * σ⁻¹ ^ k) := h5
      _ ≤ Scales.ε P * (((Ca + 2 * |Real.eulerMascheroniConstant|) * (1 + Real.log (1 + rhoAx X / P.LT))) * σ⁻¹ ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 hpow) hε
      _ = _ := by ring

theorem Tarr_iter_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → rhoAx X ≤ 3 * P.L2 / 4 → ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (Tarr P) X‖ ≤
      C * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := Aarr_iter_bound
  obtain ⟨Cχ, hCχ0, hCχ⟩ := chiX_bound
  refine ⟨2048 * Cχ * Ca, by positivity, fun P X hd hρb k hk => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hσL : σ ≤ P.L2 := by have := P.L2_ge; linarith
  have hnc := notCharge_of_dist P X hd
  set U : Set Assembly.Potentials.E3 := {X | (1 / P.LT) • X ∉ charges} with hU
  have hUo : IsOpen U := by
    have hc : Continuous (fun X : Assembly.Potentials.E3 => (1 / P.LT) • X) := continuous_const_smul _
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hAU : ContDiffOn ℝ ∞ (Aarr P) U := fun X' hX' => (contDiffAt_Aarr P X' hX').contDiffWithinAt
  have hρ0pos : 0 < P.L2 / 4 := by positivity
  have hχU : ContDiffOn ℝ ∞ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) U :=
    (contDiff_chiX _ hρ0pos).contDiffOn
  have hT : Tarr P = fun y => cutoff (rhoAx y / (P.L2 / 4)) * Aarr P y := rfl
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hχU hAU hUo.uniqueDiffOn (x := X) hnc
    (n := k) (N := ∞) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hUo hnc] at key
  simp only [iteratedFDerivWithin_of_isOpen _ hUo hnc] at key
  rw [hT]
  refine key.trans ?_
  have hρ4 : (P.L2 / 4)⁻¹ ≤ 4 * σ⁻¹ := by
    rw [inv_div, show 4 * σ⁻¹ = 4 / σ by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hσ0 hσL
  set B : ℝ := Ca * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) with hB
  have hB0 : 0 ≤ B := by
    have : 0 ≤ Real.log (1 + rhoAx X / P.LT) := Real.log_nonneg (by have := div_nonneg hρ0 hLT.le; linarith)
    positivity
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ *
        ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖ ≤ 8 * 64 * Cχ * B * σ⁻¹ ^ k := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hCχ (P.L2 / 4) hρ0pos i (by omega) X
    have h2 := hCa P X hd (k - i) (by omega)
    have hch : (k.choose i : ℝ) ≤ 8 := by
      have : k.choose i ≤ 2 ^ k := Nat.choose_le_two_pow k i
      have : (2 : ℕ) ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk
      have : (k.choose i : ℝ) ≤ ((2 ^ 3 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      simpa using this
    have h3 : ((P.L2 / 4)⁻¹) ^ i ≤ (4 * σ⁻¹) ^ i := pow_le_pow_left₀ (by positivity) hρ4 i
    have h4 : (4 : ℝ) ^ i ≤ 64 := by
      calc (4 : ℝ) ^ i ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 64 := by norm_num
    have hσp : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ0.le
    have e : (4 * σ⁻¹) ^ i * σ⁻¹ ^ (k - i) = 4 ^ i * σ⁻¹ ^ k := by
      rw [mul_pow, mul_assoc, ← pow_add, show i + (k - i) = k by omega]
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ *
          ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖
        ≤ 8 * (Cχ * (P.L2 / 4)⁻¹ ^ i) * (B * σ⁻¹ ^ (k - i)) := by
          have h2' : ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖ ≤ B * σ⁻¹ ^ (k - i) := by
            have := h2; rw [hB]; nlinarith [this]
          apply mul_le_mul (mul_le_mul hch h1 (norm_nonneg _) (by norm_num)) h2' (norm_nonneg _) (by positivity)
      _ ≤ 8 * (Cχ * (4 * σ⁻¹) ^ i) * (B * σ⁻¹ ^ (k - i)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCχ0) (by norm_num)
      _ = 8 * Cχ * B * ((4 * σ⁻¹) ^ i * σ⁻¹ ^ (k - i)) := by ring
      _ = 8 * Cχ * B * (4 ^ i * σ⁻¹ ^ k) := by rw [e]
      _ ≤ 8 * Cχ * B * (64 * σ⁻¹ ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hσp k)
      _ = 8 * 64 * Cχ * B * σ⁻¹ ^ k := by ring
  have hsum := Finset.sum_le_card_nsmul (Finset.range (k + 1)) _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have : ((k + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega)
  have hpos : 0 ≤ 8 * 64 * Cχ * B * σ⁻¹ ^ k := by positivity
  calc ((k + 1 : ℕ) : ℝ) * (8 * 64 * Cχ * B * σ⁻¹ ^ k) ≤ 4 * (8 * 64 * Cχ * B * σ⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_right this hpos
    _ = _ := by rw [hB]; ring

/-- The distance to the nearest charge is at most `ρ_X + L_T`. -/
theorem dist_charge_le (LT : ℝ) (hLT : 0 < LT) (X : Assembly.Potentials.E3) :
    ∃ j : ℤ, ‖X - ((2 * j : ℝ) * LT) • ez‖ ≤ rhoAx X + LT := by
  refine ⟨round (X 2 / (2 * LT)), ?_⟩
  set j : ℤ := round (X 2 / (2 * LT)) with hj
  have hjb : |X 2 / (2 * LT) - j| ≤ 1 / 2 := by rw [hj]; exact abs_sub_round _
  have hz : |X 2 - (2 * j : ℝ) * LT| ≤ LT := by
    have : X 2 - (2 * j : ℝ) * LT = (2 * LT) * (X 2 / (2 * LT) - j) := by field_simp
    rw [this, abs_mul, abs_of_pos (by positivity)]
    nlinarith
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

theorem wArr_norm_le (P : Params) (a : Fin 6) (X : Assembly.Potentials.E3)
    (h : 2 * Scales.mt P * rhoAx X ≤ 1) : ‖wArr P a X‖ ≤ 1 := by
  have hm : 0 < Scales.mt P := by unfold Scales.mt; have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  have hne : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1:ℝ) : Assembly.Potentials.E3)‖ = 1 := fun i => by simp
  have hρ : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have h0 : |X 0| ≤ rhoAx X := by
    rw [rhoAx]; apply Real.abs_le_sqrt; nlinarith [sq_nonneg (X 1)]
  have h1 : |X 1| ≤ rhoAx X := by
    rw [rhoAx]; apply Real.abs_le_sqrt; nlinarith [sq_nonneg (X 0)]
  fin_cases a
  · simp [wArr]
  · simp only [wArr, norm_smul, hne, mul_one, Real.norm_eq_abs]
    rw [abs_mul, abs_mul]; simp only [abs_neg, abs_two, abs_of_pos hm]
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]
  · simp only [wArr, norm_smul, hne, mul_one, Real.norm_eq_abs]
    rw [abs_mul, abs_mul]; simp only [abs_neg, abs_two, abs_of_pos hm]
    nlinarith [mul_le_mul_of_nonneg_left h0 hm.le]
  · simp [wArr, hne]
  · simp [wArr, hne]
  · simp [wArr, hne]

theorem contDiffAt_Tarr (P : Params) (X : Assembly.Potentials.E3) (hX : (1 / P.LT) • X ∉ charges) :
    ContDiffAt ℝ ∞ (Tarr P) X := by
  have hρ0pos : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  exact ((contDiff_chiX _ hρ0pos).contDiffAt).mul (contDiffAt_Aarr P X hX)

theorem cfb_arr_dbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℤ) (z : E6) (l : List (Fin 6)), l.length ≤ 3 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ j : ℤ, ρ ≤ ‖Xarr P a b (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖) →
    rhoAx (Xarr P a b (toE6.symm z)) ≤ 3 * P.L2 / 4 →
    |DIter P l (fun w => Tarr P (Xarr P a b (toE6.symm w))) z| ≤
      C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨CT, hCT0, hCT⟩ := Tarr_iter_bound
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨3 ^ 3 * CT * (1 / Real.log 2 + 5 / 2), by positivity, fun P h23 hgs a b z l hl ρ hρ hρLb hdist hrb => ?_⟩
  obtain ⟨hf1, hf2, hf3, hf4⟩ := eps_log_facts P h23 hgs
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  set m := l.length with hm
  set X := Xarr P a b (toE6.symm z) with hX
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hσL : σ ≤ P.L2 := by have := P.L2_ge; linarith
  have hdist' : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ := fun j => hρ.trans (hdist j)
  -- geometry: ρ ≤ σ
  have hρσ : ρ ≤ σ := by
    obtain ⟨j, hj⟩ := dist_charge_le P.LT hLT X
    have := hdist j
    linarith
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; positivity
  have hmtL : 2 * Scales.mt P * P.L2 = P.LT / P.L3 := by unfold Scales.mt; field_simp
  have hL3 : 4 * P.LT ≤ P.L3 := P.L3_ge
  have h2mt : 2 * Scales.mt P * P.L2 ≤ 1 := by
    rw [hmtL, div_le_one P.L3_pos]; linarith
  have h2mtσ : 2 * Scales.mt P ≤ σ⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hσ0, inv_eq_one_div, le_div_iff₀ (by positivity)]
    · nlinarith [mul_le_mul_of_nonneg_left hσL (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
  have hmtρ : 2 * Scales.mt P * rhoAx X ≤ 1 := by
    have : rhoAx X ≤ P.L2 := by linarith [P.L2_ge]
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
  have hnc := notCharge_of_dist P X hdist'
  set V : Set Assembly.Potentials.E3 := {X | (1 / P.LT) • X ∉ charges} with hV
  have hVo : IsOpen V := by
    have hc : Continuous (fun X : Assembly.Potentials.E3 => (1 / P.LT) • X) := continuous_const_smul _
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have key : DIter P l ((Tarr P) ∘ fun w : E6 => Xarr P a b (toE6.symm w)) z =
      Dop (wArr P) l (Tarr P) X :=
    DIter_comp_intertwine P (wArr P) (fun a => by
        obtain ⟨L, c, hc, -⟩ := wArr_affine P a; rw [hc]; exact (L.contDiff).add contDiff_const)
      _ (contDiff_Xarr P a b) (fun i z => fderiv_Xarr_frame P a b i z) hVo (Tarr P)
      (fun c hc => contDiffAt_Tarr P c hc) l z hnc
  have hW : ∀ a, ContDiff ℝ ∞ (wArr P a) := fun a => by
    obtain ⟨L, c, hc, -⟩ := wArr_affine P a; rw [hc]; exact (L.contDiff).add contDiff_const
  have h0 : ∀ a, ‖wArr P a X‖ ≤ 1 := fun a => wArr_norm_le P a X hmtρ
  have h1 : ∀ a, ‖iteratedFDeriv ℝ 1 (wArr P a) X‖ ≤ 1 * σ⁻¹ := fun a => by
    obtain ⟨L, c, hc, hLn⟩ := wArr_affine P a
    rw [hc]
    exact ((aff_iter L c X).1.trans hLn).trans (by linarith)
  have h2 : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (wArr P a) X = 0 := fun a k => by
    obtain ⟨L, c, hc, -⟩ := wArr_affine P a
    rw [hc]; exact (aff_iter L c X).2 k
  set B : ℝ := CT * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) with hB
  have hlogpos : 0 ≤ Real.log (1 + rhoAx X / P.LT) := Real.log_nonneg (by have := div_nonneg hρ0 hLT.le; linarith)
  have hB0 : 0 ≤ B := by positivity
  have hdop := cfb_dop_bound (wArr P) X σ 1 hσ0 zero_le_one hW h0 h1 h2 l (Tarr P) 0 0 B
    (contDiffAt_Tarr P X hnc) hB0 (by simpa using hl) (fun j hj => by
      have := hCT P X hdist' hrb j (by omega)
      simpa using this) 0 le_rfl
  rw [show (fun w => Tarr P (Xarr P a b (toE6.symm w))) = (Tarr P) ∘ fun w : E6 => Xarr P a b (toE6.symm w) from rfl, key]
  simp only [norm_iteratedFDeriv_zero, mul_one, one_pow, zero_add, add_zero] at hdop
  rw [← Real.norm_eq_abs]
  refine hdop.trans ?_
  -- final algebra
  have hσρ : σ⁻¹ ≤ ρ⁻¹ := inv_anti₀ hρpos hρσ
  have hlogb : Real.log (1 + rhoAx X / P.LT) ≤ 5 / 2 * ℓ := by
    have hq : 1 + rhoAx X / P.LT ≤ 4 * P.L2 / P.LT := by
      have e : 1 + rhoAx X / P.LT = σ / P.LT := by rw [hσ]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hLT.le
    have := Real.log_le_log (by have := div_nonneg hρ0 hLT.le; linarith) hq
    linarith
  have h1ℓ : 1 + Real.log (1 + rhoAx X / P.LT) ≤ (1 / Real.log 2 + 5 / 2) * ℓ := by
    have : 1 ≤ ℓ / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 / Real.log 2 + 5 / 2) * ℓ = ℓ / Real.log 2 + 5 / 2 * ℓ := by field_simp
    rw [e]; linarith
  have hm3 : (3 : ℝ) ^ m ≤ 3 ^ 3 := pow_le_pow_right₀ (by norm_num) hl
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hρp : 0 ≤ ρ⁻¹ ^ m := pow_nonneg (inv_nonneg.2 hρpos.le) m
  calc (3 : ℝ) ^ m * B * σ⁻¹ ^ m ≤ 3 ^ 3 * (CT * Scales.ε P * ((1 / Real.log 2 + 5 / 2) * ℓ)) * ρ⁻¹ ^ m := by
        apply mul_le_mul _ (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) hσρ m) (pow_nonneg (inv_nonneg.2 hσ0.le) m)
          (by positivity)
        apply mul_le_mul hm3 _ hB0 (by positivity)
        rw [hB]
        exact mul_le_mul_of_nonneg_left h1ℓ (by positivity)
    _ = _ := by ring

end Tarr

end EinsteinSmallDiameter.Approx.BulkTorsion
