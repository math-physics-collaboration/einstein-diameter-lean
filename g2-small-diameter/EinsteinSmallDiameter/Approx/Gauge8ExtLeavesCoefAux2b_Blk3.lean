import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Blk2

/-!
# JC2b, atom L, piece 3: `blkTail` at order 5 (order-5 copy of `Jet3.goodTail3`)
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

theorem kappa_pow_le5 (LT ρ σ : ℝ) (hLT : 0 < LT) (hρ : 0 ≤ ρ) (hσ : σ = LT + ρ) (j : ℕ) (hj : j ≤ 5) :
    (1 / LT) ^ j ≤ (1 + ρ / LT) ^ 5 * σ⁻¹ ^ j := by
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have e : 1 / LT = (1 + ρ / LT) * σ⁻¹ := by rw [hσ]; field_simp
  rw [e, mul_pow]
  have h1 : 1 ≤ 1 + ρ / LT := by have : 0 ≤ ρ / LT := by positivity
                                 linarith
  have : (1 + ρ / LT) ^ j ≤ (1 + ρ / LT) ^ 5 := pow_le_pow_right₀ h1 hj
  exact mul_le_mul_of_nonneg_right this (by positivity)


/-- Conversion of an `L_T^{-j}`-weighted bound to a `σ`-weighted one. -/
theorem good_of_kappa5 (G : E3a → ℝ) (X : E3a) (K E LT ρ σ : ℝ) (hLT : 0 < LT) (hρ : 0 ≤ ρ) (hσ : σ = LT + ρ)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hsm : ∃ U : Set E3a, IsOpen U ∧ X ∈ U ∧ ContDiffOn ℝ ∞ G U)
    (hb : ∀ j ≤ 5, ‖iteratedFDeriv ℝ j G X‖ ≤ K * (1 / LT) ^ j * E) :
    Good5 G X (K * (1 + ρ / LT) ^ 5 * E) σ := by
  refine ⟨hsm, fun j hj => (hb j hj).trans ?_⟩
  have := kappa_pow_le5 LT ρ σ hLT hρ hσ j hj
  calc K * (1 / LT) ^ j * E ≤ K * ((1 + ρ / LT) ^ 5 * σ⁻¹ ^ j) * E := by gcongr
    _ = _ := by ring


theorem good_hCh5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → P.LT / 2 ≤ rhoAx X →
    Good5 (hCh P) X (C * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) σ := by
  obtain ⟨C, hC0, hC⟩ := hCh_iter_bound
  refine ⟨C, hC0, fun P X σ hσ hX => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hρ : 0 < rhoAx X := by linarith
  have hax : X 0 ^ 2 + X 1 ^ 2 ≠ 0 := by
    intro h; unfold rhoAx at hρ; rw [h, Real.sqrt_zero] at hρ; exact lt_irrefl _ hρ
  refine good_of_kappa5 _ X _ _ P.LT _ σ hLT hρ0 hσ (by positivity) (Real.exp_pos _).le
    ⟨_, isOpen_axisFree, hax, fun Z hZ => (contDiffAt_hCh P hZ).contDiffWithinAt⟩ (fun j hj => ?_)
  exact hC P X (by linarith) j (by omega)


theorem good_aInt5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → P.LT / 2 ≤ rhoAx X →
    ∀ i : Fin 3, i ≠ 2 →
    Good5 (aInt P (ev3 i)) X (C * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) σ := by
  obtain ⟨C, hC0, hC⟩ := Blk.aInt_iter_bound5
  refine ⟨C, hC0, fun P X σ hσ hX i hi => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hρ : 0 < rhoAx X := by linarith
  have hax : X 0 ^ 2 + X 1 ^ 2 ≠ 0 := by
    intro h; unfold rhoAx at hρ; rw [h, Real.sqrt_zero] at hρ; exact lt_irrefl _ hρ
  refine good_of_kappa5 _ X _ _ P.LT _ σ hLT hρ0 hσ (by positivity) (Real.exp_pos _).le
    ⟨_, isOpen_axisFree, hax, contDiffOn_aInt P (ev3 i)⟩ (fun j hj => ?_)
  exact hC P X (by linarith) i hi j hj


/-- `bbX` is `σ`-good with bound `C m̃ ε log(1/ε)` (`L_T ≤ ρ_X ≤ 3L₂/4`). -/
theorem good_bbX5 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → P.LT ≤ rhoAx X → rhoAx X ≤ 3 * P.L2 / 4 →
    Good5 (bbX P) X (C * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) σ := by
  obtain ⟨Cl, hCl0, hCl⟩ := GaugeExtX.PotAux1.cfb_log_rhoAx_bound6
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨4 * (1 / Real.log 2 + 5 / 2) + 128 * Cl / Real.log 2, by positivity, fun P h23 hgs X σ hσ hX1 hX2 => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  obtain ⟨hf1, -, -, hf4⟩ := eps_log_facts P h23 hgs
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  have hρ : 0 < rhoAx X := lt_of_lt_of_le hLT hX1
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hσρ : σ ≤ 2 * rhoAx X := by rw [hσ]; linarith
  set m := Scales.mt P * Scales.ε P with hm
  have hm0 : 0 < m := by positivity
  set c1 : ℝ := 4 * Scales.mt P * Scales.ε P with hc1
  have hc10 : 0 < c1 := by positivity
  have hc1m : c1 = 4 * m := by rw [hc1, hm]; ring
  set f1 : E3a → ℝ := fun X' => c1 * (1 + Real.log (4 * P.LT)) + (-c1) * Real.log (rhoAx X') with hf1def
  have hU : IsOpen {W : E3a | 0 < rhoAx W} := by
    have : Continuous rhoAx := by unfold rhoAx; fun_prop
    exact isOpen_lt continuous_const this
  have hfe : ∀ W : E3a, 0 < rhoAx W → bbX P W = f1 W := fun W hW => by
    simp only [bbX, hf1def, hc1]
    rw [Real.log_div hW.ne' (by positivity)]
    ring
  have hf1cd : ∀ W : E3a, 0 < rhoAx W → ContDiffAt ℝ ∞ f1 W := fun W hW =>
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_log_rhoAx W hW))
  have hcdU : ContDiffOn ℝ ∞ (bbX P) {W : E3a | 0 < rhoAx W} := fun W hW =>
    ((hf1cd W hW).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hW) (fun W' hW' => hfe W' hW'))).contDiffWithinAt
  have hev : bbX P =ᶠ[nhds X] f1 := Filter.eventually_of_mem (hU.mem_nhds hρ) (fun W' hW' => hfe W' hW')
  refine ⟨⟨_, hU, hρ, hcdU⟩, fun j hj => ?_⟩
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev j).self_of_nhds]
  have hmℓ : 0 ≤ m * ℓ := by have : 0 ≤ ℓ := by linarith
                             positivity
  rcases Nat.eq_zero_or_pos j with h0 | hjpos
  · subst h0
    simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs]
    rw [← hfe X hρ]
    simp only [bbX]
    -- |1 - log(ρ/(4LT))| ≤ ℓ(1/log 2 + 5/2)
    have hq1 : 1 / 4 ≤ rhoAx X / (4 * P.LT) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hq2 : rhoAx X / (4 * P.LT) ≤ 4 * P.L2 / P.LT := by
      rw [div_le_div_iff₀ (by positivity) hLT]
      have := P.L2_pos
      nlinarith
    have hlog_hi : Real.log (rhoAx X / (4 * P.LT)) ≤ 5 / 2 * ℓ := by
      have h1 := Real.log_le_log (by positivity) hq2
      have : Real.log (4 * P.L2 / P.LT) ≤ 5 / 2 * ℓ := by linarith
      linarith
    have hlog_lo : -(2 * ℓ) ≤ Real.log (rhoAx X / (4 * P.LT)) := by
      have h1 := Real.log_le_log (by norm_num) hq1
      have h4 : Real.log (1 / 4) = -(2 * Real.log 2) := by
        rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      linarith
    have h1l : 1 ≤ ℓ / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have hone : 1 ≤ ℓ * (1 / Real.log 2) := by rw [mul_one_div]; exact h1l
    have hℓ0 : 0 ≤ ℓ := by linarith
    have hb : |1 - Real.log (rhoAx X / (4 * P.LT))| ≤ ℓ * (1 / Real.log 2 + 5 / 2) := by
      rw [abs_le]; constructor
      · nlinarith
      · nlinarith
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 4 * Scales.mt P * Scales.ε P)]
    calc 4 * Scales.mt P * Scales.ε P * |1 - Real.log (rhoAx X / (4 * P.LT))|
        ≤ 4 * m * (ℓ * (1 / Real.log 2 + 5 / 2)) := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4 * Scales.mt P * Scales.ε P)]
      _ ≤ _ := by
        have : 0 ≤ 128 * Cl / Real.log 2 := by positivity
        nlinarith [mul_nonneg this hmℓ]
  · have hk1 : 1 ≤ j := hjpos
    have hcdlog := contDiffAt_log_rhoAx X hρ
    have hcm : ContDiffAt ℝ j ((-c1) • (fun X' => Real.log (rhoAx X'))) X :=
      (hcdlog.const_smul (-c1)).of_le (by exact_mod_cast le_top)
    have e : f1 = (fun _ => c1 * (1 + Real.log (4 * P.LT))) + (-c1) • (fun X' => Real.log (rhoAx X')) := by
      funext X'; simp [hf1def]
    rw [e, iteratedFDeriv_add_apply contDiffAt_const hcm, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, zero_add,
      iteratedFDeriv_const_smul_apply (hcdlog.of_le (by exact_mod_cast le_top)), norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos hc10]
    have h1 := hCl X hρ j hk1 (by omega)
    have hin : (rhoAx X)⁻¹ ^ j ≤ 32 * σ⁻¹ ^ j := by
      have h2 : (rhoAx X)⁻¹ ≤ 2 * σ⁻¹ := by
        have h3 : (2 * rhoAx X)⁻¹ ≤ σ⁻¹ := by
          have := inv_anti₀ hσ0 hσρ
          simpa using this
        have h4 : (rhoAx X)⁻¹ = 2 * (2 * rhoAx X)⁻¹ := by field_simp
        linarith
      calc (rhoAx X)⁻¹ ^ j ≤ (2 * σ⁻¹) ^ j := pow_le_pow_left₀ (by positivity) h2 j
        _ = 2 ^ j * σ⁻¹ ^ j := mul_pow _ _ _
        _ ≤ 32 * σ⁻¹ ^ j := by
          have : (2:ℝ) ^ j ≤ 32 := by
            calc (2:ℝ) ^ j ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hj
              _ = 32 := by norm_num
          exact mul_le_mul_of_nonneg_right this (by positivity)
    have hσp : 0 ≤ σ⁻¹ ^ j := by positivity
    have h1l : 1 ≤ ℓ / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    calc c1 * ‖iteratedFDeriv ℝ j (fun X' => Real.log (rhoAx X')) X‖
        ≤ c1 * (Cl * (32 * σ⁻¹ ^ j)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hin hCl0)) hc10.le
      _ = 128 * Cl * m * σ⁻¹ ^ j := by rw [hc1m]; ring
      _ ≤ _ := by
        have hmain : 128 * Cl * m ≤ (128 * Cl / Real.log 2) * (m * ℓ) := by
          have : 128 * Cl * m * (ℓ / Real.log 2) ≥ 128 * Cl * m * 1 :=
            mul_le_mul_of_nonneg_left h1l (by positivity)
          calc 128 * Cl * m = 128 * Cl * m * 1 := by ring
            _ ≤ 128 * Cl * m * (ℓ / Real.log 2) := this
            _ = _ := by field_simp
        have hnn : 0 ≤ (4 * (1 / Real.log 2 + 5 / 2)) * (m * ℓ) := by positivity
        have : 128 * Cl * m * σ⁻¹ ^ j ≤ (128 * Cl / Real.log 2) * (m * ℓ) * σ⁻¹ ^ j :=
          mul_le_mul_of_nonneg_right hmain hσp
        have e : (4 * (1 / Real.log 2 + 5 / 2) + 128 * Cl / Real.log 2) * (Scales.mt P * (Scales.ε P * ℓ)) * σ⁻¹ ^ j =
            ((4 * (1 / Real.log 2 + 5 / 2)) * (m * ℓ) + (128 * Cl / Real.log 2) * (m * ℓ)) * σ⁻¹ ^ j := by
          rw [hm]; ring
        rw [e]
        nlinarith [mul_nonneg hnn hσp]



/-- The exponential smallness of the pieces, in the form needed: `(1+r)²e^{-πr}/σ ≤ K m̃ ℓ` for `ρ ≥ L₂/4`. -/
theorem tail_KI5 : ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ ρ ℓ : ℝ, P.L2 / 4 ≤ ρ → Real.log 2 ≤ ℓ →
    (1 + ρ / P.LT) ^ 5 * Real.exp (-Real.pi * ρ / P.LT) / (P.LT + ρ) ≤ K * Scales.mt P * ℓ := by
  obtain ⟨D, hD0, hD⟩ := cfb_exp_decay 6
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨32 * D / Real.log 2, by positivity, fun P h23 ρ ℓ hρ hℓ => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hr1 : 1 ≤ ρ / P.LT := by
    rw [le_div_iff₀ hLT]; have := P.L2_ge; linarith
  set r := ρ / P.LT with hr
  have hρr : ρ = r * P.LT := by rw [hr]; field_simp
  have hE : Real.exp (-Real.pi * ρ / P.LT) ≤ D * (1 + r)⁻¹ ^ 6 := by
    have := hD r (by linarith)
    have e : -Real.pi * ρ / P.LT = -Real.pi * r := by rw [hr]; ring
    rw [e]; exact this
  have h1r : 0 < 1 + r := by linarith
  have hE' : (1 + r) ^ 6 * Real.exp (-Real.pi * ρ / P.LT) ≤ D := by
    have := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (1 + r) ^ 6)
    calc (1 + r) ^ 6 * Real.exp (-Real.pi * ρ / P.LT) ≤ (1 + r) ^ 6 * (D * (1 + r)⁻¹ ^ 6) := this
      _ = D := by field_simp
  have hσ : P.LT + ρ = P.LT * (1 + r) := by rw [hρr]; ring
  have hmt : Scales.mt P = P.LT / (2 * P.L2 ^ 2) := by
    unfold Scales.mt; rw [← h23]; ring
  have hL2r : P.L2 ≤ 4 * (r * P.LT) := by rw [← hρr]; linarith
  have hL2sq : P.L2 ^ 2 ≤ 16 * r ^ 2 * P.LT ^ 2 := by
    have : P.L2 ^ 2 ≤ (4 * (r * P.LT)) ^ 2 := pow_le_pow_left₀ hL2.le hL2r 2
    nlinarith
  rw [hσ, hmt]
  have hE0 := (Real.exp_pos (-Real.pi * ρ / P.LT)).le
  set E := Real.exp (-Real.pi * ρ / P.LT)
  -- (1+r)^2 E / (LT (1+r)) ≤ (32 D / log 2) * (LT/(2 L2^2)) * ℓ
  have hℓ0 : Real.log 2 ≤ ℓ := hℓ
  have key : (1 + r) ^ 4 * E * (2 * P.L2 ^ 2) ≤ 32 * D * P.LT ^ 2 := by
    have h1 : (1 + r) ^ 4 * E * (2 * P.L2 ^ 2) ≤ (1 + r) ^ 4 * E * (2 * (16 * r ^ 2 * P.LT ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    have h2 : r ^ 2 ≤ (1 + r) ^ 2 := by nlinarith
    calc (1 + r) ^ 4 * E * (2 * P.L2 ^ 2) ≤ (1 + r) ^ 4 * E * (2 * (16 * r ^ 2 * P.LT ^ 2)) := h1
      _ ≤ (1 + r) ^ 4 * E * (2 * (16 * (1 + r) ^ 2 * P.LT ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg P.LT]
      _ = 32 * ((1 + r) ^ 6 * E) * P.LT ^ 2 := by ring
      _ ≤ 32 * D * P.LT ^ 2 := by nlinarith [sq_nonneg P.LT]
  have hmain : (1 + r) ^ 5 * E / (P.LT * (1 + r)) = (1 + r) ^ 4 * E / P.LT := by field_simp
  rw [hmain, div_le_iff₀ hLT]
  have hLHS : 32 * D / Real.log 2 * (P.LT / (2 * P.L2 ^ 2)) * ℓ * P.LT = 32 * D * P.LT ^ 2 * ℓ / (Real.log 2 * (2 * P.L2 ^ 2)) := by
    field_simp
  rw [hLHS, le_div_iff₀ (by positivity)]
  have : (1 + r) ^ 4 * E * (Real.log 2 * (2 * P.L2 ^ 2)) ≤ (32 * D * P.LT ^ 2) * ℓ := by
    calc (1 + r) ^ 4 * E * (Real.log 2 * (2 * P.L2 ^ 2)) = Real.log 2 * ((1 + r) ^ 4 * E * (2 * P.L2 ^ 2)) := by ring
      _ ≤ ℓ * (32 * D * P.LT ^ 2) := by
          have h0 : 0 ≤ (1 + r) ^ 4 * E * (2 * P.L2 ^ 2) := by positivity
          calc Real.log 2 * ((1 + r) ^ 4 * E * (2 * P.L2 ^ 2)) ≤ ℓ * ((1 + r) ^ 4 * E * (2 * P.L2 ^ 2)) :=
                mul_le_mul_of_nonneg_right hℓ0 h0
            _ ≤ ℓ * (32 * D * P.LT ^ 2) := mul_le_mul_of_nonneg_left key (by linarith)
      _ = _ := by ring
  linarith



/-- Order-3 version of `GoodTailStmt`. -/
def GoodTailStmt5 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → rhoAx X ≤ 3 * P.L2 / 4 →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ i j : Fin 6,
    Good5 (blkTail P i j) X (C * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) σ

theorem goodTail5 : GoodTailStmt5 := by
  obtain ⟨Ch, hCh0, hCh⟩ := good_hCh5
  obtain ⟨Ca, hCa0, hCa⟩ := good_aInt5
  obtain ⟨Cχ, hCχ0, hCχ⟩ := good_chi5
  obtain ⟨Cb, hCb0, hCb⟩ := good_bbX5
  obtain ⟨K, hK0, hK⟩ := tail_KI5
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨64 * Cχ * (Ch + Ca) * K + 4096 * Cχ * Cb, by positivity, fun P h23 hgs X σ hσ hX2 hd i j => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  obtain ⟨hf1, -, -, -⟩ := eps_log_facts P h23 hgs
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  by_cases hcase : rhoAx X < P.L2 / 4
  · -- locally zero
    have hL2 := P.L2_pos
    have hU : IsOpen {W : E3a | rhoAx W < P.L2 / 4} := by
      have : Continuous rhoAx := by unfold rhoAx; fun_prop
      exact isOpen_lt this continuous_const
    have hz : ∀ W : E3a, rhoAx W < P.L2 / 4 → blkTail P i j W = 0 := fun W hW => by
      simp only [blkTail, chiG_eq_zero P 0 hW, chiG_eq_zero P 1 hW]
      ring
    have hev : blkTail P i j =ᶠ[nhds X] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hU.mem_nhds hcase) (fun W hW => hz W hW)
    refine ⟨⟨_, hU, hcase, contDiffOn_const.congr (fun W hW => hz W hW)⟩, fun k hk => ?_⟩
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev k).self_of_nhds]
    have : iteratedFDeriv ℝ k (fun _ : E3a => (0 : ℝ)) X = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; ext m; simp
      · have := iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E3a) (n := k) (by omega) (0 : ℝ)
        simp [this]
    rw [this, norm_zero]
    have : 0 ≤ σ⁻¹ ^ k := by positivity
    positivity
  · push_neg at hcase
    have hL2 := P.L2_pos
    have hX1 : P.LT ≤ rhoAx X := by have := P.L2_ge; linarith
    have hXh : P.LT / 2 ≤ rhoAx X := by linarith
    have hσL : σ ≤ P.L2 := by rw [hσ]; have := P.L2_ge; linarith
    have hρσ : rhoAx X ≤ σ := by rw [hσ]; linarith
    have hH := hCh P X σ hσ hXh
    have hA := hCa P X σ hσ hXh 1 (by decide)
    have hB0 := hCa P X σ hσ hXh 0 (by decide)
    have hχ := hCχ P X σ hσ0 hσL
    have hbb := hCb P h23 hgs X σ hσ hX1 hX2
    have hX0 : Good5 (fun X : E3a => X 0) X σ σ :=
      Good5.coord 0 hσ0 ((abs_coord_le_rho X 0 (by decide)).trans hρσ)
    have hX1' : Good5 (fun X : E3a => X 1) X σ σ :=
      Good5.coord 1 hσ0 ((abs_coord_le_rho X 1 (by decide)).trans hρσ)
    set Q : ℝ := (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT) with hQ
    have hQ0 : 0 ≤ Q := by positivity
    set u : ℝ := Cχ * σ⁻¹ with hu
    have hu0 : 0 ≤ u := by positivity
    set M : ℝ := Scales.mt P * (Scales.ε P * ℓ) with hM
    have hM0 : 0 ≤ M := by positivity
    have hKI : Q * σ⁻¹ ≤ K * Scales.mt P * ℓ := by
      have := hK P h23 (rhoAx X) ℓ hcase hf1
      rw [← hσ, div_eq_mul_inv] at this
      exact this
    have hc : ∀ c q : ℝ, |c| ≤ 1 → 0 ≤ q → |c| * q ≤ q := fun c q h hq => by nlinarith [abs_nonneg c]
    have g0 := (hχ.2 0)
    have g1 := (hχ.2 1)
    have t1 := hH.mul hσ0 ((g0.const_mul (evp 4 5 i j)).add (g1.const_mul (evp 5 3 i j)))
    have hBneg := hB0.neg
    have t2a := g0.mul hσ0 (show Good5 (BxF P) X _ σ from hBneg)
    have t2b := g1.mul hσ0 (show Good5 (AxF P) X _ σ from hA)
    have t2 := (t2a.sub t2b).const_mul (evp 3 4 i j)
    have p00 := g0.mul hσ0 hX0
    have p01 := g0.mul hσ0 hX1'
    have p10 := g1.mul hσ0 hX0
    have p11 := g1.mul hσ0 hX1'
    have s3 := (((p00.const_mul (evp 3 1 i j)).sub (p01.const_mul (evp 3 2 i j))).add
      (p10.const_mul (evp 4 1 i j))).sub (p11.const_mul (evp 4 2 i j))
    have hW : 32 * u * σ = 32 * Cχ := by rw [hu]; field_simp
    have s3w := s3.mono (B' := 128 * Cχ) (by
      simp only [abs_neg, abs_one, one_mul, hW]
      have e1 := hc _ (32 * Cχ) (abs_evp_le 3 1 i j) (by positivity)
      have e2 := hc _ (32 * Cχ) (abs_evp_le 3 2 i j) (by positivity)
      have e3 := hc _ (32 * Cχ) (abs_evp_le 4 1 i j) (by positivity)
      have e4 := hc _ (32 * Cχ) (abs_evp_le 4 2 i j) (by positivity)
      linarith) hσ0
    have t3 := hbb.mul hσ0 s3w
    have t1w := t1.mono (B' := 64 * (Ch * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) * u) (by
      have h1 := hc _ u (abs_evp_le 4 5 i j) hu0
      have h2 := hc _ u (abs_evp_le 5 3 i j) hu0
      have hB : 0 ≤ 32 * (Ch * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) := by positivity
      have := mul_le_mul_of_nonneg_left (by linarith : |evp 4 5 i j| * u + |evp 5 3 i j| * u ≤ 2 * u) hB
      linarith) hσ0
    have t2w := t2.mono (B' := 64 * u * (Ca * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT))) (by
      simp only [abs_neg, abs_one, one_mul]
      have hq : 0 ≤ 32 * u * (Ca * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) +
          32 * u * (Ca * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) := by positivity
      have := hc _ _ (abs_evp_le 3 4 i j) hq
      linarith) hσ0
    have tot := t1w.sub (t2w.add t3)
    refine tot.mono ?_ hσ0
    simp only [abs_neg, abs_one, one_mul]
    have hB1 : 64 * (Ch * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) * u ≤
        64 * Cχ * Ch * K * M := by
      have e : 64 * (Ch * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) * u =
          64 * Cχ * Ch * Scales.ε P * (Q * σ⁻¹) := by rw [hu, hQ]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hKI (by positivity : 0 ≤ 64 * Cχ * Ch * Scales.ε P)
      calc _ ≤ 64 * Cχ * Ch * Scales.ε P * (K * Scales.mt P * ℓ) := this
        _ = _ := by rw [hM]; ring
    have hB2 : 64 * u * (Ca * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) ≤
        64 * Cχ * Ca * K * M := by
      have e : 64 * u * (Ca * Scales.ε P * (1 + rhoAx X / P.LT) ^ 5 * Real.exp (-Real.pi * rhoAx X / P.LT)) =
          64 * Cχ * Ca * Scales.ε P * (Q * σ⁻¹) := by rw [hu, hQ]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hKI (by positivity : 0 ≤ 64 * Cχ * Ca * Scales.ε P)
      calc _ ≤ 64 * Cχ * Ca * Scales.ε P * (K * Scales.mt P * ℓ) := this
        _ = _ := by rw [hM]; ring
    have hB3 : 32 * (Cb * M) * (128 * Cχ) = 4096 * Cχ * Cb * M := by ring
    have : (64 * Cχ * (Ch + Ca) * K + 4096 * Cχ * Cb) * (Scales.mt P * (Scales.ε P * ℓ)) =
        64 * Cχ * Ch * K * M + 64 * Cχ * Ca * K * M + 4096 * Cχ * Cb * M := by rw [hM]; ring
    rw [this]
    linarith




/-- **Atom L** (`σ`-weighted order-5 bound, then `σ ≥ L_T` and `ε log(1/ε) ≤ 1`). -/
theorem blkTail_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : Fin 6) (X : E3a),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (blkTail P a b) X ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (blkTail P a b) X‖ ≤ (C * Scales.mt P) * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨C, hC0, hC⟩ := goodTail5
  refine ⟨C, hC0, fun P h23 hgs a b X hX => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  by_cases hρ : rhoAx X ≤ 3 * P.L2 / 4
  · have h := hC P h23 hgs X _ rfl hρ hd a b
    have hj := jets_of_good5 hLT (by linarith : P.LT ≤ P.LT + rhoAx X) h
    refine ⟨hj.1, fun k hk => (hj.2 k hk).trans ?_⟩
    have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
    have hε1 := eps_mul_log_le_one P
    have : C * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P))) ≤ C * Scales.mt P := by
      have := mul_le_mul_of_nonneg_left hε1 (mul_nonneg hC0 hmt.le)
      nlinarith
    exact mul_le_mul_of_nonneg_right this hz
  · push_neg at hρ
    have hU : IsOpen {X' : E3a | 3 * P.L2 / 4 < rhoAx X'} := isOpen_lt continuous_const continuous_rhoAx'
    have hz : ∀ W : E3a, 3 * P.L2 / 4 < rhoAx W → blkTail P a b W = 0 := fun W hW => by
      have hL2 := P.L2_pos
      have hc : ∀ c, chiG P c W = 0 := fun c => by
        have hU' : IsOpen {W' : E3a | P.L2 / 2 < rhoAx W'} := isOpen_lt continuous_const continuous_rhoAx'
        have hev' : chiXf P =ᶠ[nhds W] fun _ => (0 : ℝ) := by
          filter_upwards [hU'.mem_nhds (show P.L2 / 2 < rhoAx W by linarith)] with W' hW'
          unfold chiXf
          apply cutoff_of_ge
          have h4 : (0:ℝ) < P.L2 / 4 := by positivity
          rw [le_div_iff₀ h4]
          linarith
        unfold chiG
        rw [hev'.fderiv_eq]
        simp
      simp only [blkTail, hc 0, hc 1]
      ring
    have hev : blkTail P a b =ᶠ[nhds X] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hρ) hz
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun k hk => ?_⟩
    rw [iterFDeriv_zero_of_ev hev k, norm_zero]
    have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
    positivity

end EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
