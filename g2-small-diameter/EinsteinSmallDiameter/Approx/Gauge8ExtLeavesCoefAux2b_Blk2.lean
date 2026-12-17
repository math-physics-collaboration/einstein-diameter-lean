import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Blk1
import EinsteinSmallDiameter.Approx.BetaBound14

/-!
# JC2b, atoms M and L, piece 2: `aInt` at order 5, `χ`, `∂𝔥`, and the main block at order 5
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

theorem aInt_iter_bound5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (Y : E3a), P.LT / 2 ≤ rhoAx Y →
    ∀ i : Fin 3, i ≠ 2 → ∀ j ≤ 5,
    ‖iteratedFDeriv ℝ j (aInt P (ev3 i)) Y‖ ≤
      C * Scales.ε P * (1 / P.LT) ^ j * Real.exp (-Real.pi * rhoAx Y / P.LT) := by
  obtain ⟨C, hC0, hC⟩ := hCh_iter_bound
  refine ⟨729 * C, by positivity, fun P Y hY i hi j hj => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set E : ℝ := Real.exp (-Real.pi * rhoAx Y / P.LT) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hρY : 0 < rhoAx Y := by linarith
  have hYax : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0 := by
    intro h; unfold rhoAx at hρY; rw [h, Real.sqrt_zero] at hρY; exact lt_irrefl _ hρY
  have hrho : ∀ t, rhoAx (mk3 (Y 0) (Y 1) t) = rhoAx Y := fun t => by simp [rhoAx, mk3]
  set g : E3a → ℝ := fun Z => fderiv ℝ (hCh P) Z (ev3 i) with hg
  have hgP : PerZ g (2 * P.LT) := (PerZ_hCh P).deriv i
  have hfd : ∀ Z : E3a, Z 0 ^ 2 + Z 1 ^ 2 ≠ 0 → ContDiffAt ℝ ∞ (fderiv ℝ (hCh P)) Z := fun Z hZ =>
    (contDiffAt_hCh P hZ).fderiv_right (m := ∞) (by simp)
  have hbk : ∀ k ≤ 5, ∀ t, ‖iteratedFDeriv ℝ k g (mk3 (Y 0) (Y 1) t)‖ ≤ C * Scales.ε P * κ ^ (k + 1) * E := by
    intro k hk t
    have hZax := axisFree_mk3 hYax t
    have h1 := iter_fderiv_apply_le (hCh P) (hfd _ hZax) (ev3 i) k
    rw [norm_ev3, one_mul] at h1
    refine h1.trans ?_
    have := hC P (mk3 (Y 0) (Y 1) t) (by rw [hrho]; exact hY) (k + 1) (by omega)
    rwa [hrho] at this
  have hLκ : P.LT * κ = 1 := by rw [hκ]; field_simp
  have hnn : 0 ≤ C * Scales.ε P * E := by positivity
  show ‖iteratedFDeriv ℝ j (Ipr g) Y‖ ≤ _
  rcases j with _ | n
  · have h0 := Ipr_abs_le hgP (by positivity : 0 < 2 * P.LT) hYax _ (fun t => by
      have := hbk 0 (by norm_num) t
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    refine h0.trans ?_
    have : 2 * P.LT * (C * Scales.ε P * κ ^ (0 + 1) * E) = 2 * (C * Scales.ε P * E) := by
      calc 2 * P.LT * (C * Scales.ε P * κ ^ (0 + 1) * E) = 2 * (P.LT * κ) * (C * Scales.ε P * E) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [this]
    simp only [pow_zero, mul_one]
    nlinarith
  · have hb := Ipr_iter_boundN n hgP (by positivity : 0 < 2 * P.LT) hYax (fun k => C * Scales.ε P * κ ^ (k + 1) * E)
      (fun k hk t => hbk k (by omega) t)
    refine hb.trans ?_
    have e : 3 ^ (n + 1) * (C * Scales.ε P * κ ^ (n + 1) * E + 2 * P.LT * (C * Scales.ε P * κ ^ (n + 1 + 1) * E)) =
        3 ^ (n + 2) * (C * Scales.ε P * E * κ ^ (n + 1)) := by
      calc _ = 3 ^ (n + 1) * (C * Scales.ε P * E * κ ^ (n + 1)) * (1 + 2 * (P.LT * κ)) := by ring
        _ = _ := by rw [hLκ]; ring
    rw [e]
    have h3 : (3 : ℝ) ^ (n + 2) ≤ 729 := by
      calc (3 : ℝ) ^ (n + 2) ≤ 3 ^ 6 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 729 := by norm_num
    have : 0 ≤ C * Scales.ε P * E * κ ^ (n + 1) := by positivity
    nlinarith


/-- Order-6 copy of `Jet3.Aarr_iter_nolog_j3`: no logarithm for derivatives of `Aarr`. -/
theorem Aarr_iter_nolog6 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
    ‖iteratedFDeriv ℝ k (Aarr P) X‖ ≤ C * Scales.ε P * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := GaugeExtX.PotAux1.cfb_array_unit6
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
  obtain ⟨h0, hk'⟩ := hCa Y hdY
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

/-- The cut-off `χ(ρ_X/ρ₀)` is `σ`-good (order 5) for every `σ ≤ L₂`. -/
theorem good_chi5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), 0 < σ → σ ≤ P.L2 →
    Good5 (chiXf P) X C σ ∧ ∀ c : Fin 3, Good5 (chiG P c) X (C * σ⁻¹) σ := by
  obtain ⟨Cf, hCf0, hCf⟩ := chiX_bound6
  refine ⟨4096 * Cf, by positivity, fun P X σ hσ hσL => ?_⟩
  have hL2 := P.L2_pos
  have hρ0 : 0 < P.L2 / 4 := by positivity
  have hsm : ContDiffOn ℝ ∞ (chiXf P) Set.univ := (contDiff_chiX _ hρ0).contDiffOn
  have hinv : (P.L2 / 4)⁻¹ ≤ 4 * σ⁻¹ := by
    rw [inv_div, show (4 : ℝ) * σ⁻¹ = 4 / σ by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hσ hσL
  have hbd : ∀ k ≤ 6, ‖iteratedFDeriv ℝ k (chiXf P) X‖ ≤ (4096 * Cf) * σ⁻¹ ^ k := by
    intro k hk
    have h1 := hCf (P.L2 / 4) hρ0 k hk X
    refine h1.trans ?_
    have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
    have h2 : (P.L2 / 4)⁻¹ ^ k ≤ (4 * σ⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    have h3 : (4 : ℝ) ^ k ≤ 4096 := by
      calc (4 : ℝ) ^ k ≤ 4 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
        _ = 4096 := by norm_num
    calc Cf * (P.L2 / 4)⁻¹ ^ k ≤ Cf * (4 * σ⁻¹) ^ k := mul_le_mul_of_nonneg_left h2 hCf0
      _ = Cf * 4 ^ k * σ⁻¹ ^ k := by rw [mul_pow]; ring
      _ ≤ Cf * 4096 * σ⁻¹ ^ k := by
          have := mul_le_mul_of_nonneg_left h3 hCf0
          have hp : 0 ≤ σ⁻¹ ^ k := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this hp]
      _ = _ := by ring
  refine ⟨⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, hsm⟩, fun j hj => hbd j (by omega)⟩, fun c => ?_⟩
  exact Good5.fderiv_apply isOpen_univ (Set.mem_univ _) hsm (ev3 c) (by simp [ev3]) hσ
    (fun j hj => hbd (j + 1) (by omega))

/-- `∂_c𝔥` is `σ`-good with the sharp bound `Cεσ⁻¹` (order 5). -/
theorem good_gArr5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ c : Fin 3,
    Good5 (gArr P c) X (C * Scales.ε P * σ⁻¹) σ := by
  obtain ⟨CA, hCA0, hCA⟩ := Aarr_iter_nolog6
  refine ⟨CA, hCA0, fun P X σ hσ hd c => ?_⟩
  have hLT := P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  set U : Set E3a := {X | (1 / P.LT) • X ∉ charges} with hU
  have hUo : IsOpen U := by
    have hc : Continuous (fun X : E3a => (1 / P.LT) • X) := continuous_const_smul _
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hXU : X ∈ U := notCharge_of_dist P X hd
  have hAU : ContDiffOn ℝ ∞ (Aarr P) U := fun X' hX' => (contDiffAt_Aarr P X' hX').contDiffWithinAt
  have e : gArr P c = fun X => fderiv ℝ (Aarr P) X (ev3 c) := by
    funext X'
    unfold gArr Aarr hArr
    rw [fderiv_sub_const]
  rw [e]
  exact Good5.fderiv_apply hUo hXU hAU (ev3 c) (by simp [ev3]) hσ0 (B := CA * Scales.ε P) (fun j hj => by
    have := hCA P X hd (j + 1) (by omega) (by omega)
    rw [hσ]
    simpa [mul_assoc] using this)

/-- **The main part of the block** at order 5: `σ`-good with bound `C m̃ ε`. -/
theorem good_main5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → σ ≤ P.L2 →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ i j : Fin 6,
    Good5 (blkMain P i j) X (C * (Scales.mt P * Scales.ε P)) σ := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := good_chi5
  obtain ⟨Cg, hCg0, hCg⟩ := good_gArr5
  refine ⟨(2 * (32 * Cχ * (4 * (32 * Cg)))), by positivity, fun P X σ hσ hσL hd i j => ?_⟩
  have hLT := P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hmt : 0 < Scales.mt P := mt_pos P
  have hρσ : rhoAx X ≤ σ := by rw [hσ]; linarith
  have hχ := (hCχ P X σ hσ0 hσL).1
  have hg := fun c => hCg P X σ hσ hd c
  have hX0 : Good5 (fun X : E3a => X 0) X σ σ := Good5.coord 0 hσ0 ((abs_coord_le_rho X 0 (by decide)).trans hρσ)
  have hX1 : Good5 (fun X : E3a => X 1) X σ σ := Good5.coord 1 hσ0 ((abs_coord_le_rho X 1 (by decide)).trans hρσ)
  have t00 := (hg 0).mul hσ0 hX0
  have t01 := (hg 0).mul hσ0 hX1
  have t10 := (hg 1).mul hσ0 hX0
  have t11 := (hg 1).mul hσ0 hX1
  have s1 := t01.const_mul (evp 4 1 i j)
  have s2 := t00.const_mul (evp 4 2 i j)
  have s3 := t11.const_mul (evp 1 3 i j)
  have s4 := t10.const_mul (evp 2 3 i j)
  have hsum := ((s1.add s2).add s3).add s4
  have hprod := Good5.mul hσ0 hχ hsum
  have hres := hprod.const_mul (2 * Scales.mt P)
  refine hres.mono ?_ hσ0
  have hB0 : 32 * (Cg * Scales.ε P * σ⁻¹) * σ = 32 * Cg * Scales.ε P := by field_simp
  rw [hB0]
  have hBnn : 0 ≤ 32 * Cg * Scales.ε P := by positivity
  have e1 := mul_le_mul_of_nonneg_right (abs_evp_le 4 1 i j) hBnn
  have e2 := mul_le_mul_of_nonneg_right (abs_evp_le 4 2 i j) hBnn
  have e3 := mul_le_mul_of_nonneg_right (abs_evp_le 1 3 i j) hBnn
  have e4 := mul_le_mul_of_nonneg_right (abs_evp_le 2 3 i j) hBnn
  have hsum' : |evp 4 1 i j| * (32 * Cg * Scales.ε P) + |evp 4 2 i j| * (32 * Cg * Scales.ε P) +
      |evp 1 3 i j| * (32 * Cg * Scales.ε P) + |evp 2 3 i j| * (32 * Cg * Scales.ε P) ≤ 4 * (32 * Cg * Scales.ε P) := by
    linarith
  rw [abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
  have h8 : 0 ≤ 32 * Cχ := by positivity
  have := mul_le_mul_of_nonneg_left hsum' h8
  have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
  nlinarith [this]

/-- Conversion of a `σ`-weighted bound (`σ ≥ L_T`, `B` carrying a factor `ε ≤ 1`) into the `L_T^{-k}` form. -/
theorem jets_of_good5 {f : E3a → ℝ} {X : E3a} {B σ L : ℝ} (hL : 0 < L) (hσ : L ≤ σ) (h : Good5 f X B σ) :
    ContDiffAt ℝ ∞ f X ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f X‖ ≤ B * L ^ (-(k : ℤ)) := by
  refine ⟨h.contDiffAt, fun k hk => (h.2 k hk).trans ?_⟩
  have hB := h.nonneg
  have h1 : σ⁻¹ ≤ L⁻¹ := inv_anti₀ hL hσ
  have h2 : σ⁻¹ ^ k ≤ L ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (hL.le.trans hσ)) h1 k
  exact mul_le_mul_of_nonneg_left h2 hB

theorem iterFDeriv_zero_of_ev {f : E3a → ℝ} {X : E3a} (h : f =ᶠ[nhds X] fun _ => (0 : ℝ)) (k : ℕ) :
    iteratedFDeriv ℝ k f X = 0 := by
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h k).self_of_nhds]
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; ext m; simp
  · have := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E3a) (n := k) (by omega) (0 : ℝ)
    simp [this]

/-- **Atom M.** -/
theorem blkMain_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : Fin 6) (X : E3a),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (blkMain P a b) X ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (blkMain P a b) X‖ ≤ (C * Scales.mt P) * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := good_main5
  refine ⟨C, hC0, fun P h23 hgs a b X hX => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hε1 := eps_le_one P h23 hgs
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  by_cases hρ : rhoAx X ≤ P.L2 / 2
  · have hσL : P.LT + rhoAx X ≤ P.L2 := by have := P.L2_ge; linarith
    have h := hC P X _ rfl hσL hd a b
    have hj := jets_of_good5 hLT (by linarith : P.LT ≤ P.LT + rhoAx X) h
    refine ⟨hj.1, fun k hk => (hj.2 k hk).trans ?_⟩
    have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
    have : C * (Scales.mt P * Scales.ε P) ≤ C * Scales.mt P := by
      have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hC0 hmt.le)
      linarith
    exact mul_le_mul_of_nonneg_right this hz
  · push_neg at hρ
    have hU : IsOpen {X' : E3a | P.L2 / 2 < rhoAx X'} := isOpen_lt continuous_const continuous_rhoAx'
    have hz : ∀ W : E3a, P.L2 / 2 < rhoAx W → blkMain P a b W = 0 := fun W hW => by
      have : chiXf P W = 0 := by
        unfold chiXf
        apply cutoff_of_ge
        have h4 : (0:ℝ) < P.L2 / 4 := by positivity
        rw [le_div_iff₀ h4]
        linarith
      simp only [blkMain, this]
      ring
    have hev : blkMain P a b =ᶠ[nhds X] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hρ) hz
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun k hk => ?_⟩
    rw [iterFDeriv_zero_of_ev hev k, norm_zero]
    have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
    positivity

end EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
