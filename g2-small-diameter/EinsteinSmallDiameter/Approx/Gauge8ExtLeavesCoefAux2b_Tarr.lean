import EinsteinSmallDiameter.Approx.CFBoundAux6
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Ode

/-!
# JC2b, piece 3: atom T, order-6 jets of `Tarr`

Order-6 copy of `CFBoundAux6.Aarr_iter_bound`, `Tarr_iter_bound` (orders `≤ 3` there) with the order-6 unit atoms
(`PotAux1.cfb_array_unit6`, `cutN_bound6`). Then `tarr_jets`: `‖D^jTarr‖ ≤ C ε L_T^{−j}`, `1 ≤ j ≤ 6`, since
`(1 + log(1+r))(1+r)^{−j} ≤ 1` for `j ≥ 1`; for `ρ_X > L₂/2` `Tarr` vanishes near `X`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

theorem chiX_bound6 : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ ρ0 : ℝ, 0 < ρ0 → ∀ k ≤ 6, ∀ X : Assembly.Potentials.E3,
    ‖iteratedFDeriv ℝ k (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) X‖ ≤ Cf * ρ0⁻¹ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := GaugeExtX.PotAux1.cutN_bound6
  refine ⟨Cf, hC0, fun ρ0 hρ0 k hk X => ?_⟩
  rw [chiX_eq ρ0 hρ0]
  have hN : ‖((ρ0⁻¹ : ℝ) • projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ ρ0⁻¹ := by
    refine (norm_smul_le (ρ0⁻¹ : ℝ) projE32).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ0)]
    calc ρ0⁻¹ * ‖projE32‖ ≤ ρ0⁻¹ * 1 := mul_le_mul_of_nonneg_left norm_projE32_le (by positivity)
      _ = ρ0⁻¹ := mul_one _
  rw [((ρ0⁻¹ : ℝ) • projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2)).iteratedFDeriv_comp_right
    contDiff_cutN X (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hC k hk _) (pow_le_pow_left₀ (norm_nonneg _) hN k) (by positivity) hC0

theorem Aarr_iter_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k ≤ 6,
    ‖iteratedFDeriv ℝ k (Aarr P) X‖ ≤
      C * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := GaugeExtX.PotAux1.cfb_array_unit6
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

theorem Tarr_iter_bound6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → rhoAx X ≤ 3 * P.L2 / 4 → ∀ k ≤ 6,
    ‖iteratedFDeriv ℝ k (Tarr P) X‖ ≤
      C * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := Aarr_iter_bound6
  obtain ⟨Cχ, hCχ0, hCχ⟩ := chiX_bound6
  refine ⟨7 * (64 * 4096) * Cχ * Ca, by positivity, fun P X hd hρb k hk => ?_⟩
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
        ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖ ≤ 64 * 4096 * Cχ * B * σ⁻¹ ^ k := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hCχ (P.L2 / 4) hρ0pos i (by omega) X
    have h2 := hCa P X hd (k - i) (by omega)
    have hch : (k.choose i : ℝ) ≤ 64 := by
      have : k.choose i ≤ 2 ^ k := Nat.choose_le_two_pow k i
      have : (2 : ℕ) ^ k ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hk
      have : (k.choose i : ℝ) ≤ ((2 ^ 6 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      simpa using this
    have h3 : ((P.L2 / 4)⁻¹) ^ i ≤ (4 * σ⁻¹) ^ i := pow_le_pow_left₀ (by positivity) hρ4 i
    have h4 : (4 : ℝ) ^ i ≤ 4096 := by
      calc (4 : ℝ) ^ i ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 4096 := by norm_num
    have hσp : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ0.le
    have e : (4 * σ⁻¹) ^ i * σ⁻¹ ^ (k - i) = 4 ^ i * σ⁻¹ ^ k := by
      rw [mul_pow, mul_assoc, ← pow_add, show i + (k - i) = k by omega]
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ *
          ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖
        ≤ 64 * (Cχ * (P.L2 / 4)⁻¹ ^ i) * (B * σ⁻¹ ^ (k - i)) := by
          have h2' : ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖ ≤ B * σ⁻¹ ^ (k - i) := by
            have := h2; rw [hB]; nlinarith [this]
          apply mul_le_mul (mul_le_mul hch h1 (norm_nonneg _) (by norm_num)) h2' (norm_nonneg _) (by positivity)
      _ ≤ 64 * (Cχ * (4 * σ⁻¹) ^ i) * (B * σ⁻¹ ^ (k - i)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCχ0) (by norm_num)
      _ = 64 * Cχ * B * ((4 * σ⁻¹) ^ i * σ⁻¹ ^ (k - i)) := by ring
      _ = 64 * Cχ * B * (4 ^ i * σ⁻¹ ^ k) := by rw [e]
      _ ≤ 64 * Cχ * B * (4096 * σ⁻¹ ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hσp k)
      _ = 64 * 4096 * Cχ * B * σ⁻¹ ^ k := by ring
  have hsum := Finset.sum_le_card_nsmul (Finset.range (k + 1)) _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have : ((k + 1 : ℕ) : ℝ) ≤ 7 := by exact_mod_cast (by omega)
  have hpos : 0 ≤ 64 * 4096 * Cχ * B * σ⁻¹ ^ k := by positivity
  calc ((k + 1 : ℕ) : ℝ) * (64 * 4096 * Cχ * B * σ⁻¹ ^ k) ≤ 7 * (64 * 4096 * Cχ * B * σ⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_right this hpos
    _ = _ := by rw [hB]; ring


theorem iterFDeriv_congr_ev' {f₁ f : Assembly.Potentials.E3 → ℝ} {X : Assembly.Potentials.E3}
    (h : f₁ =ᶠ[nhds X] f) (k : ℕ) : iteratedFDeriv ℝ k f₁ X = iteratedFDeriv ℝ k f X := by
  have h' : f₁ =ᶠ[nhdsWithin X Set.univ] f := by rwa [nhdsWithin_univ]
  have := Filter.EventuallyEq.iteratedFDerivWithin_eq (𝕜 := ℝ) h' (by simpa using h.eq_of_nhds) k
  simpa [iteratedFDerivWithin_univ] using this

theorem continuous_rhoAx' : Continuous (fun X : Assembly.Potentials.E3 => rhoAx X) := by
  unfold rhoAx
  have h0 : Continuous (fun X : Assembly.Potentials.E3 => X 0) := (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous (fun X : Assembly.Potentials.E3 => X 1) := (EuclideanSpace.proj (1 : Fin 3)).continuous
  exact Real.continuous_sqrt.comp ((h0.pow 2).add (h1.pow 2))

/-- **Atom T.** `‖D^jTarr‖ ≤ C ε L_T^{−j}`, `1 ≤ j ≤ 6`, at distance `≥ 3L_T/16` from the charges. -/
theorem tarr_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (X : Assembly.Potentials.E3),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (Tarr P) X ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ‖iteratedFDeriv ℝ j (Tarr P) X‖ ≤ C * Scales.ε P * P.LT ^ (-(j : ℤ)) := by
  obtain ⟨CT, hCT0, hCT⟩ := Tarr_iter_bound6
  refine ⟨CT, hCT0, fun P h23 hgs X hX => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • Assembly.Potentials.ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  have hnc := notCharge_of_dist P X hd
  refine ⟨contDiffAt_Tarr P X hnc, fun j hj1 hj6 => ?_⟩
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  by_cases hρ : rhoAx X ≤ 3 * P.L2 / 4
  · have h := hCT P X hd hρ j hj6
    refine h.trans ?_
    -- `(1 + log(1+r)) (L + ρ)^{-j} ≤ L^{-j}`
    set r : ℝ := rhoAx X / P.LT with hr
    have hr0 : 0 ≤ r := div_nonneg hρ0 hLT.le
    have hlog : Real.log (1 + r) ≤ r := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + r by linarith)
      linarith
    have hσ : P.LT + rhoAx X = P.LT * (1 + r) := by rw [hr]; field_simp
    have hone : 1 + Real.log (1 + r) ≤ (1 + r) ^ j := by
      have : 1 + r ≤ (1 + r) ^ j := le_self_pow₀ (by linarith) (by omega)
      linarith
    have hpow : (P.LT + rhoAx X)⁻¹ ^ j = P.LT ^ (-(j : ℤ)) * ((1 + r) ^ j)⁻¹ := by
      rw [hσ, mul_inv, mul_pow, zpow_neg, zpow_natCast, inv_pow, inv_pow]
    rw [hpow]
    have hp1 : 0 < (1 + r) ^ j := by positivity
    have hz : 0 ≤ P.LT ^ (-(j : ℤ)) := zpow_nonneg hLT.le _
    calc CT * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) * (P.LT ^ (-(j : ℤ)) * ((1 + r) ^ j)⁻¹)
        = CT * Scales.ε P * P.LT ^ (-(j : ℤ)) * ((1 + Real.log (1 + r)) * ((1 + r) ^ j)⁻¹) := by
          rw [← hr]; ring
      _ ≤ CT * Scales.ε P * P.LT ^ (-(j : ℤ)) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← div_eq_mul_inv, div_le_one hp1]; exact hone
      _ = _ := by ring
  · -- `Tarr` vanishes near `X`
    push_neg at hρ
    have hU : IsOpen {X' : Assembly.Potentials.E3 | P.L2 / 2 < rhoAx X'} := isOpen_lt continuous_const continuous_rhoAx'
    have hev : Tarr P =ᶠ[nhds X] fun _ => (0 : ℝ) := by
      refine Filter.eventually_of_mem (hU.mem_nhds (by show P.L2 / 2 < rhoAx X; linarith)) fun X' hX' => ?_
      show Tarr P X' = 0
      unfold Tarr
      have : cutoff (rhoAx X' / (P.L2 / 4)) = 0 := by
        apply cutoff_of_ge
        have h4 : (0:ℝ) < P.L2 / 4 := by positivity
        rw [le_div_iff₀ h4]
        have : P.L2 / 2 < rhoAx X' := hX'
        linarith
      rw [this, zero_mul]
    rw [iterFDeriv_congr_ev' hev j, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, norm_zero]
    have hz : 0 ≤ P.LT ^ (-(j : ℤ)) := zpow_nonneg hLT.le _
    positivity

end EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b
