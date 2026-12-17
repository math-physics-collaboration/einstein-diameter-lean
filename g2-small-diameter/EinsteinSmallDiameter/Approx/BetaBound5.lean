import EinsteinSmallDiameter.Approx.BetaBound4
import EinsteinSmallDiameter.Approx.BetaBound2

/-!
# `bt_beta_bound`, part 5: `σ`-weighted bounds of the atoms of the block

`GoodAt` bounds for `χ`, `∂_cχ`, `∂_c𝔥` and the main part `blkMain` of the block (no logarithm, `≤ C m̃ ε σ^{-j}`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

namespace GoodAt

variable {f g : E3a → ℝ} {X : E3a} {B B' σ : ℝ}

theorem neg (hf : GoodAt f X B σ) : GoodAt (fun X => -f X) X B σ := by
  have := hf.const_mul (-1)
  simpa using this

theorem sub (hf : GoodAt f X B σ) (hg : GoodAt g X B' σ) : GoodAt (fun X => f X - g X) X (B + |(-1 : ℝ)| * B') σ := by
  have := hf.add (hg.const_mul (-1))
  simpa [sub_eq_add_neg] using this

/-- Derivative along a fixed unit vector loses one order and gains one factor `σ⁻¹`. -/
theorem fderiv_apply {U : Set E3a} (hU : IsOpen U) (hXU : X ∈ U) (hf : ContDiffOn ℝ ∞ f U) (v : E3a)
    (hv : ‖v‖ ≤ 1) (hσ : 0 < σ)
    (hb : ∀ j ≤ 2, ‖iteratedFDeriv ℝ (j + 1) f X‖ ≤ B * σ⁻¹ ^ (j + 1)) :
    GoodAt (fun X => fderiv ℝ f X v) X (B * σ⁻¹) σ := by
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  refine ⟨⟨U, hU, hXU, hfd.clm_apply contDiffOn_const⟩, fun j hj => ?_⟩
  have hfdX : ContDiffAt ℝ ∞ (fderiv ℝ f) X := (hfd X hXU).contDiffAt (hU.mem_nhds hXU)
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := v) hfdX (n := j) (N := ∞) (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h1
  refine h1.trans ?_
  have h2 := hb j hj
  have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
  calc ‖v‖ * ‖iteratedFDeriv ℝ (j + 1) f X‖ ≤ 1 * (B * σ⁻¹ ^ (j + 1)) :=
        mul_le_mul hv h2 (norm_nonneg _) zero_le_one
    _ = B * σ⁻¹ * σ⁻¹ ^ j := by rw [pow_succ]; ring

end GoodAt

/-- The cut-off `χ(ρ_X/ρ₀)` is `σ`-good for every `σ ≤ L₂` (constant independent of `P`, `X`). -/
theorem good_chi : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), 0 < σ → σ ≤ P.L2 →
    GoodAt (chiXf P) X C σ ∧ ∀ c : Fin 3, GoodAt (chiG P c) X (C * σ⁻¹) σ := by
  obtain ⟨Cf, hCf0, hCf⟩ := chiX_bound
  refine ⟨64 * Cf, by positivity, fun P X σ hσ hσL => ?_⟩
  have hL2 := P.L2_pos
  have hρ0 : 0 < P.L2 / 4 := by positivity
  have hsm : ContDiffOn ℝ ∞ (chiXf P) Set.univ := (contDiff_chiX _ hρ0).contDiffOn
  have hinv : (P.L2 / 4)⁻¹ ≤ 4 * σ⁻¹ := by
    rw [inv_div, show (4 : ℝ) * σ⁻¹ = 4 / σ by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hσ hσL
  have hbd : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (chiXf P) X‖ ≤ (64 * Cf) * σ⁻¹ ^ k := by
    intro k hk
    have h1 := hCf (P.L2 / 4) hρ0 k hk X
    refine h1.trans ?_
    have hσi : 0 < σ⁻¹ := inv_pos.2 hσ
    have h2 : (P.L2 / 4)⁻¹ ^ k ≤ (4 * σ⁻¹) ^ k := pow_le_pow_left₀ (by positivity) hinv k
    have h3 : (4 : ℝ) ^ k ≤ 64 := by
      calc (4 : ℝ) ^ k ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) hk
        _ = 64 := by norm_num
    calc Cf * (P.L2 / 4)⁻¹ ^ k ≤ Cf * (4 * σ⁻¹) ^ k := mul_le_mul_of_nonneg_left h2 hCf0
      _ = Cf * 4 ^ k * σ⁻¹ ^ k := by rw [mul_pow]; ring
      _ ≤ Cf * 64 * σ⁻¹ ^ k := by
          have := mul_le_mul_of_nonneg_left h3 hCf0
          have hp : 0 ≤ σ⁻¹ ^ k := by positivity
          nlinarith [mul_le_mul_of_nonneg_right this hp]
      _ = _ := by ring
  refine ⟨⟨⟨Set.univ, isOpen_univ, Set.mem_univ _, hsm⟩, fun j hj => hbd j (by omega)⟩, fun c => ?_⟩
  exact GoodAt.fderiv_apply isOpen_univ (Set.mem_univ _) hsm (ev3 c) (by simp [ev3]) hσ
    (fun j hj => hbd (j + 1) (by omega))

theorem abs_coord_le_rho (X : E3a) (q : Fin 3) (hq : q ≠ 2) : |X q| ≤ rhoAx X := by
  unfold rhoAx
  apply Real.abs_le_sqrt
  fin_cases q
  · simp; nlinarith [sq_nonneg (X 1)]
  · simp; nlinarith [sq_nonneg (X 0)]
  · exact absurd rfl hq

/-- `∂_c𝔥` is `σ`-good with the sharp bound `Cεσ⁻¹` (distance `≥ L_T/64` from the charges). -/
theorem good_gArr : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ c : Fin 3,
    GoodAt (gArr P c) X (C * Scales.ε P * σ⁻¹) σ := by
  obtain ⟨CA, hCA0, hCA⟩ := Aarr_iter_nolog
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
  have h := GoodAt.fderiv_apply hUo hXU hAU (ev3 c) (by simp [ev3]) hσ0 (B := CA * Scales.ε P) (fun j hj => by
    have := hCA P X hd (j + 1) (by omega) (by omega)
    rw [hσ]
    simpa [mul_assoc] using this)
  exact h

/-- **The main part of the block** is `σ`-good with bound `C m̃ ε` (no logarithm). -/
theorem good_main : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → σ ≤ P.L2 →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ i j : Fin 6,
    GoodAt (blkMain P i j) X (C * (Scales.mt P * Scales.ε P)) σ := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := good_chi
  obtain ⟨Cg, hCg0, hCg⟩ := good_gArr
  refine ⟨(2 * (8 * Cχ * (4 * (8 * Cg)))), by positivity, fun P X σ hσ hσL hd i j => ?_⟩
  have hLT := P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; have := P.L2_pos; positivity
  have hρσ : rhoAx X ≤ σ := by rw [hσ]; linarith
  have hχ := (hCχ P X σ hσ0 hσL).1
  have hg := fun c => hCg P X σ hσ hd c
  have hX0 : GoodAt (fun X : E3a => X 0) X σ σ := GoodAt.coord 0 hσ0 ((abs_coord_le_rho X 0 (by decide)).trans hρσ)
  have hX1 : GoodAt (fun X : E3a => X 1) X σ σ := GoodAt.coord 1 hσ0 ((abs_coord_le_rho X 1 (by decide)).trans hρσ)
  have t00 := (hg 0).mul hσ0 hX0
  have t01 := (hg 0).mul hσ0 hX1
  have t10 := (hg 1).mul hσ0 hX0
  have t11 := (hg 1).mul hσ0 hX1
  have s1 := t01.const_mul (evp 4 1 i j)
  have s2 := t00.const_mul (evp 4 2 i j)
  have s3 := t11.const_mul (evp 1 3 i j)
  have s4 := t10.const_mul (evp 2 3 i j)
  have hsum := ((s1.add s2).add s3).add s4
  have hprod := GoodAt.mul hσ0 hχ hsum
  have hres := hprod.const_mul (2 * Scales.mt P)
  refine hres.mono ?_ hσ0
  have hB0 : 8 * (Cg * Scales.ε P * σ⁻¹) * σ = 8 * Cg * Scales.ε P := by field_simp
  rw [hB0]
  have hBnn : 0 ≤ 8 * Cg * Scales.ε P := by positivity
  have e1 := mul_le_mul_of_nonneg_right (abs_evp_le 4 1 i j) hBnn
  have e2 := mul_le_mul_of_nonneg_right (abs_evp_le 4 2 i j) hBnn
  have e3 := mul_le_mul_of_nonneg_right (abs_evp_le 1 3 i j) hBnn
  have e4 := mul_le_mul_of_nonneg_right (abs_evp_le 2 3 i j) hBnn
  have hsum' : |evp 4 1 i j| * (8 * Cg * Scales.ε P) + |evp 4 2 i j| * (8 * Cg * Scales.ε P) +
      |evp 1 3 i j| * (8 * Cg * Scales.ε P) + |evp 2 3 i j| * (8 * Cg * Scales.ε P) ≤ 4 * (8 * Cg * Scales.ε P) := by
    linarith
  rw [abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
  have h8 : 0 ≤ 8 * Cχ := by positivity
  have := mul_le_mul_of_nonneg_left hsum' h8
  have := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
  nlinarith [this]

end EinsteinSmallDiameter.Approx.BulkTorsion
