import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux1

/-!
# Order-4 frame bounds of `h_F` (copy of `CFBoundAux5/6/7` with `|l| ≤ 4`, using the order-6 unit-scale atoms of `PotAux1`)
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.Jet3
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials
open EinsteinSmallDiameter.Approx.BulkTorsion

theorem cutN_comp_bound_j3 : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ (N : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2)),
    ∀ k ≤ 4, ∀ x : Assembly.Potentials.E3, ‖iteratedFDeriv ℝ k (cutN ∘ N) x‖ ≤ Cf * ‖N‖ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := GaugeExtX.PotAux1.cutN_bound6
  refine ⟨Cf, hC0, fun N k hk x => ?_⟩
  rw [N.iteratedFDeriv_comp_right contDiff_cutN x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hC k (by omega) _) (by positivity)



theorem chiX_bound_j3 : ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ ρ0 : ℝ, 0 < ρ0 → ∀ k ≤ 4, ∀ X : Assembly.Potentials.E3,
    ‖iteratedFDeriv ℝ k (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) X‖ ≤ Cf * ρ0⁻¹ ^ k := by
  obtain ⟨Cf, hC0, hC⟩ := cutN_comp_bound_j3
  refine ⟨Cf, hC0, fun ρ0 hρ0 k hk X => ?_⟩
  rw [chiX_eq ρ0 hρ0]
  refine (hC _ k hk X).trans ?_
  have hN : ‖((ρ0⁻¹ : ℝ) • projE32 : Assembly.Potentials.E3 →L[ℝ] EuclideanSpace ℝ (Fin 2))‖ ≤ ρ0⁻¹ := by
    refine (norm_smul_le (ρ0⁻¹ : ℝ) projE32).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hρ0)]
    calc ρ0⁻¹ * ‖projE32‖ ≤ ρ0⁻¹ * 1 := mul_le_mul_of_nonneg_left norm_projE32_le (by positivity)
      _ = ρ0⁻¹ := mul_one _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hN k) hC0



theorem Hb_iter_bound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), ∀ k ≤ 4, ∀ x : E2,
    ‖iteratedFDeriv ℝ k (Hb P) x‖ ≤ C * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) := by
  obtain ⟨Cg, hCg0, hCg⟩ := GaugeExtX.PotAux1.greenR1_bound6
  obtain ⟨CS, hCS0, hCS⟩ := GaugeExtX.PotAux1.Ssum_bound6
  refine ⟨2 * (Cg + CS), by positivity, fun P k hk x => ?_⟩
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set ℓ := Real.log (P.L2 / (2 * P.LT)) with hℓ
  have e : Hb P = (2 * Scales.ε P) • (greenR1 - ℓ • Ssum) := by
    funext x; simp [Hb, ℓ]
  have hg : ContDiffAt ℝ k greenR1 x := (contDiffAt_greenR1 x).of_le (by exact_mod_cast le_top)
  have hS : ContDiffAt ℝ k Ssum x := (contDiffAt_Ssum x).of_le (by exact_mod_cast le_top)
  have hSs : ContDiffAt ℝ k (ℓ • Ssum) x := hS.const_smul ℓ
  have hdiff : ContDiffAt ℝ k (greenR1 - ℓ • Ssum) x := hg.sub hSs
  rw [e, iteratedFDeriv_const_smul_apply hdiff, iteratedFDeriv_sub_apply hg hSs,
    iteratedFDeriv_const_smul_apply hS, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 := hCg k (by omega) x
  have h2 := hCS k (by omega) x
  have h3 : ‖iteratedFDeriv ℝ k greenR1 x - ℓ • iteratedFDeriv ℝ k Ssum x‖ ≤ (Cg + CS) * (1 + |ℓ|) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [abs_nonneg ℓ, mul_le_mul_of_nonneg_left h2 (abs_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 * Scales.ε P)]



theorem cfb_base_dbound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 4 →
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ Scales.Lb P →
    |DIter P l (fun w => hbarReg P (toE6.symm w)) z| ≤
      C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨CH, hCH0, hCH⟩ := Hb_iter_bound_j3
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨CH * (1 / Real.log 2 + 1) * 2 ^ 4, by positivity, fun P h23 hgs z l hl ρ hρ hρL => ?_⟩
  obtain ⟨hf1, hf2, hf3, -⟩ := eps_log_facts P h23 hgs
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  set m := l.length with hm
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hL2 := P.L2_pos
  have hρL2 : ρ ≤ P.L2 := by rwa [Lb_eq P h23] at hρL
  have hfun : (fun w => hbarReg P (toE6.symm w)) = Hb P ∘ (fun w : E6 => baseUnit P (toE6.symm w)) := rfl
  have hconst : ∀ a : Fin 6, ∃ c : E2, wBase P a = (fun _ => c) ∧ ‖c‖ ≤ 1 / (2 * P.L2) := by
    intro a
    have hn : ∀ i : Fin 2, ‖(1 / (2 * P.L2)) • (EuclideanSpace.single i (1:ℝ) : E2)‖ ≤ 1 / (2 * P.L2) := fun i => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; simp
    fin_cases a
    · exact ⟨0, rfl, by simp; positivity⟩
    · exact ⟨0, rfl, by simp; positivity⟩
    · exact ⟨0, rfl, by simp; positivity⟩
    · exact ⟨_, rfl, hn 0⟩
    · exact ⟨_, rfl, hn 1⟩
    · exact ⟨0, rfl, by simp; positivity⟩
  have hW : ∀ a, ContDiff ℝ ∞ (wBase P a) := fun a => by
    obtain ⟨c, hc, -⟩ := hconst a; rw [hc]; exact contDiff_const
  have h0 : ∀ a, ‖wBase P a (baseUnit P (toE6.symm z))‖ ≤ 1 / (2 * P.L2) := fun a => by
    obtain ⟨c, hc, hn⟩ := hconst a; rw [hc]; exact hn
  have h1 : ∀ a, ‖iteratedFDeriv ℝ 1 (wBase P a) (baseUnit P (toE6.symm z))‖ ≤ 1 / (2 * P.L2) * (1 : ℝ)⁻¹ := fun a => by
    obtain ⟨c, hc, -⟩ := hconst a; rw [hc, iteratedFDeriv_const_of_ne (by norm_num)]; simp; positivity
  have h2 : ∀ a (k : ℕ), iteratedFDeriv ℝ (k + 2) (wBase P a) (baseUnit P (toE6.symm z)) = 0 := fun a k => by
    obtain ⟨c, hc, -⟩ := hconst a; rw [hc, iteratedFDeriv_const_of_ne (by omega)]; rfl
  have key : DIter P l (Hb P ∘ fun w : E6 => baseUnit P (toE6.symm w)) z =
      Dop (wBase P) l (Hb P) (baseUnit P (toE6.symm z)) :=
    DIter_comp_intertwine P (wBase P) hW _ (contDiff_baseUnit P) (fun a z => fderiv_base_frame P a z)
      isOpen_univ (Hb P) (fun c _ => Hb_contDiffAt P c) l z (Set.mem_univ _)
  have hℓ0 : |Real.log (P.L2 / (2 * P.LT))| ≤ ℓ := by rw [abs_of_nonneg hf2]; linarith
  have hB0 : 0 ≤ CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) := by positivity
  have hdop := cfb_dop_bound_j3 (wBase P) (baseUnit P (toE6.symm z)) 1 (1 / (2 * P.L2)) one_pos (by positivity)
    hW h0 h1 h2 l (Hb P) 0 0 (CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|))
    (Hb_contDiffAt P _) hB0 (by simpa using hl) (fun j hj => by
      have := hCH P j (by omega) (baseUnit P (toE6.symm z))
      simpa using this) 0 le_rfl
  rw [hfun, key]
  simp only [norm_iteratedFDeriv_zero, inv_one, one_pow, mul_one] at hdop
  rw [← Real.norm_eq_abs]
  refine hdop.trans ?_
  have hinv : 1 / P.L2 ≤ ρ⁻¹ := by
    rw [one_div]; exact inv_anti₀ hρ hρL2
  have h3m : (4 * (1 / (2 * P.L2))) ^ m ≤ 2 ^ 4 * ρ⁻¹ ^ m := by
    have e : 4 * (1 / (2 * P.L2)) = 2 * (1 / P.L2) := by field_simp <;> norm_num
    rw [e, mul_pow]
    apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hl) (pow_le_pow_left₀ (by positivity) hinv m)
      (by positivity) (by positivity)
  have h1ℓ : 1 + |Real.log (P.L2 / (2 * P.LT))| ≤ (1 / Real.log 2 + 1) * ℓ := by
    have : 1 ≤ ℓ / Real.log 2 := by rw [le_div_iff₀ hl2]; linarith
    have e : (1 / Real.log 2 + 1) * ℓ = ℓ / Real.log 2 + ℓ := by field_simp
    rw [e]
    have := hℓ0
    linarith
  calc (4 * (1 / (2 * P.L2))) ^ m * (CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|))
      ≤ (2 ^ 4 * ρ⁻¹ ^ m) * (CH * Scales.ε P * ((1 / Real.log 2 + 1) * ℓ)) := by
        apply mul_le_mul h3m _ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left h1ℓ (by positivity)
    _ = _ := by ring


theorem Aarr_iter_bound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k ≤ 4,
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
    have h2 := hk' k hkpos (by omega)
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


theorem Tarr_iter_bound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → rhoAx X ≤ 3 * P.L2 / 4 → ∀ k ≤ 4,
    ‖iteratedFDeriv ℝ k (Tarr P) X‖ ≤
      C * Scales.ε P * (1 + Real.log (1 + rhoAx X / P.LT)) * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := Aarr_iter_bound_j3
  obtain ⟨Cχ, hCχ0, hCχ⟩ := chiX_bound_j3
  refine ⟨20480 * Cχ * Ca, by positivity, fun P X hd hρb k hk => ?_⟩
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
        ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖ ≤ 16 * 256 * Cχ * B * σ⁻¹ ^ k := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hCχ (P.L2 / 4) hρ0pos i (by omega) X
    have h2 := hCa P X hd (k - i) (by omega)
    have hch : (k.choose i : ℝ) ≤ 16 := by
      have : k.choose i ≤ 2 ^ k := Nat.choose_le_two_pow k i
      have : (2 : ℕ) ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) hk
      have : (k.choose i : ℝ) ≤ ((2 ^ 4 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      simpa using this
    have h3 : ((P.L2 / 4)⁻¹) ^ i ≤ (4 * σ⁻¹) ^ i := pow_le_pow_left₀ (by positivity) hρ4 i
    have h4 : (4 : ℝ) ^ i ≤ 256 := by
      calc (4 : ℝ) ^ i ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 256 := by norm_num
    have hσp : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ0.le
    have e : (4 * σ⁻¹) ^ i * σ⁻¹ ^ (k - i) = 4 ^ i * σ⁻¹ ^ k := by
      rw [mul_pow, mul_assoc, ← pow_add, show i + (k - i) = k by omega]
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ *
          ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖
        ≤ 16 * (Cχ * (P.L2 / 4)⁻¹ ^ i) * (B * σ⁻¹ ^ (k - i)) := by
          have h2' : ‖iteratedFDeriv ℝ (k - i) (Aarr P) X‖ ≤ B * σ⁻¹ ^ (k - i) := by
            have := h2; rw [hB]; nlinarith [this]
          apply mul_le_mul (mul_le_mul hch h1 (norm_nonneg _) (by norm_num)) h2' (norm_nonneg _) (by positivity)
      _ ≤ 16 * (Cχ * (4 * σ⁻¹) ^ i) * (B * σ⁻¹ ^ (k - i)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hCχ0) (by norm_num)
      _ = 16 * Cχ * B * ((4 * σ⁻¹) ^ i * σ⁻¹ ^ (k - i)) := by ring
      _ = 16 * Cχ * B * (4 ^ i * σ⁻¹ ^ k) := by rw [e]
      _ ≤ 16 * Cχ * B * (256 * σ⁻¹ ^ k) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right h4 (pow_nonneg hσp k)
      _ = 16 * 256 * Cχ * B * σ⁻¹ ^ k := by ring
  have hsum := Finset.sum_le_card_nsmul (Finset.range (k + 1)) _ _ hterm
  rw [Finset.card_range, nsmul_eq_mul] at hsum
  refine hsum.trans ?_
  have : ((k + 1 : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega)
  have hpos : 0 ≤ 16 * 256 * Cχ * B * σ⁻¹ ^ k := by positivity
  calc ((k + 1 : ℕ) : ℝ) * (16 * 256 * Cχ * B * σ⁻¹ ^ k) ≤ 5 * (16 * 256 * Cχ * B * σ⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_right this hpos
    _ = _ := by rw [hB]; ring


theorem cfb_arr_dbound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℤ) (z : E6) (l : List (Fin 6)), l.length ≤ 4 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ j : ℤ, ρ ≤ ‖Xarr P a b (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖) →
    rhoAx (Xarr P a b (toE6.symm z)) ≤ 3 * P.L2 / 4 →
    |DIter P l (fun w => Tarr P (Xarr P a b (toE6.symm w))) z| ≤
      C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨CT, hCT0, hCT⟩ := Tarr_iter_bound_j3
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  refine ⟨4 ^ 4 * CT * (1 / Real.log 2 + 5 / 2), by positivity, fun P h23 hgs a b z l hl ρ hρ hρLb hdist hrb => ?_⟩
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
  have hdop := cfb_dop_bound_j3 (wArr P) X σ 1 hσ0 zero_le_one hW h0 h1 h2 l (Tarr P) 0 0 B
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
  have hm3 : (4 : ℝ) ^ m ≤ 4 ^ 4 := pow_le_pow_right₀ (by norm_num) hl
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hρp : 0 ≤ ρ⁻¹ ^ m := pow_nonneg (inv_nonneg.2 hρpos.le) m
  calc (4 : ℝ) ^ m * B * σ⁻¹ ^ m ≤ 4 ^ 4 * (CT * Scales.ε P * ((1 / Real.log 2 + 5 / 2) * ℓ)) * ρ⁻¹ ^ m := by
        apply mul_le_mul _ (pow_le_pow_left₀ (inv_nonneg.2 hσ0.le) hσρ m) (pow_nonneg (inv_nonneg.2 hσ0.le) m)
          (by positivity)
        apply mul_le_mul hm3 _ hB0 (by positivity)
        rw [hB]
        exact mul_le_mul_of_nonneg_left h1ℓ (by positivity)
    _ = _ := by ring


theorem cfb_sigma_dbound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (z : E6) (l : List (Fin 6)), l.length ≤ 4 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) →
    |DIter P l (gσ P) z| ≤ C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨Cb, hCb0, hCb⟩ := cfb_base_dbound_j3
  obtain ⟨Ca, hCa0, hCa⟩ := cfb_arr_dbound_j3
  refine ⟨Cb + Ca, by positivity, fun P h23 hgs z l hl ρ hρ hρLb hz => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have hbase := hCb P h23 hgs z l hl ρ hρpos hρLb
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hbaseF : ∀ w : E6, ContDiffAt ℝ ∞ (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) w := fun w =>
    ContDiffAt.comp (g := Hb P) (f := fun w : E6 => baseUnit P (toE6.symm w)) w (Hb_contDiffAt P _)
      hΛ0.contDiffAt
  have hbk : DIter P l (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) z =
      DIter P l (fun w => hbarReg P (toE6.symm w)) z := rfl
  by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8
  · obtain ⟨mn0, hmn0⟩ := hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hA mn0 hmn0
    set a : ℤ := 2 * mn0.1 with ha
    set b : ℤ := 2 * mn0.2 with hb
    have hdist : ∀ j : ℤ, ρ ≤ ‖Xarr P a b (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz a b (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P a b (2 * j) (toE6.symm z)
      push_cast at e
      rw [e]
      push_cast at h
      exact h
    have hrb : rhoAx (Xarr P a b (toE6.symm z)) ≤ 3 * P.L2 / 4 := by
      have e : rhoAx (Xarr P a b (toE6.symm z)) = 2 * P.L2 * ‖baseUnit P (toE6.symm z) - latPt mn0‖ := by
        have := rhoB_eq P h23 mn0 (toE6.symm z)
        exact this
      rw [e]
      have := P.L2_pos
      nlinarith
    have hVo : IsOpen {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} := by
      have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P a b (toE6.symm w)) :=
        (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P a b).continuous
      exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
    have hzV : z ∈ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} :=
      notCharge_of_dist P _ (fun j => hρ.trans (hdist j))
    have hU : IsOpen (N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges}) := hNo.inter hVo
    have hzU : z ∈ N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges} := ⟨hzN, hzV⟩
    have hT : ∀ w ∈ N ∩ {w : E6 | (1 / P.LT) • Xarr P a b (toE6.symm w) ∉ charges},
        ContDiffAt ℝ ∞ (fun w : E6 => Tarr P (Xarr P a b (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := Tarr P) (f := fun w : E6 => Xarr P a b (toE6.symm w)) w
        (contDiffAt_Tarr P _ hw.2) (contDiff_Xarr P a b).contDiffAt
    have h1 : DIter P l (gσ P) z = DIter P l (fun w : E6 => Hb P (baseUnit P (toE6.symm w)) +
        Tarr P (Xarr P a b (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN l z hzN
    have h2 := DIter_add P hU (fun w : E6 => Hb P (baseUnit P (toE6.symm w)))
      (fun w : E6 => Tarr P (Xarr P a b (toE6.symm w))) (fun w _ => hbaseF w) hT l z hzU
    rw [h1, h2]
    have harr := hCa P h23 hgs a b z l hl ρ hρ hρLb hdist hrb
    refine (abs_add_le _ _).trans ?_
    rw [hbk]
    have := add_le_add hbase harr
    refine this.trans (le_of_eq ?_)
    ring
  · push_neg at hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hB hAc
    have h1 : DIter P l (gσ P) z = DIter P l (fun w : E6 => Hb P (baseUnit P (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN l z hzN
    rw [h1, hbk]
    refine hbase.trans ?_
    have : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) * ρ⁻¹ ^ l.length := by
      have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
      obtain ⟨hf1, -⟩ := eps_log_facts P h23 hgs
      have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      exact mul_nonneg (mul_nonneg hε.le (by linarith)) (pow_nonneg (inv_nonneg.2 hρpos.le) _)
    nlinarith


/-- Frame derivatives of `h_F` (bound of the potentials lemma, (iii), for the planes of the family `F` at distance `≥ ρ`). -/
theorem cfb_hF_dbound_j3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (y : H) (l : List (Fin 6)), l.length ≤ 4 →
    ∀ ρ : ℝ, P.LT / 64 ≤ ρ → ρ ≤ Scales.Lb P →
    (∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) →
    |efdIter P l (hF P F) y| ≤ C * (Scales.ε P * Real.log (1 / Scales.ε P)) * ρ⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := cfb_sigma_dbound_j3
  refine ⟨C, hC0, fun P h23 hgs F y l hl ρ hρ hρLb hpl => ?_⟩
  have hLT := P.LT_pos
  have hρpos : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  set w0 : E6 := psiE F (toE6 y) with hw0
  have hsymm : toE6.symm w0 = (Phi F)⁻¹ y := by simp [hw0, psiE]
  have hz : ∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm w0).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm w0).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm w0).y6 - c - (toE6.symm w0).y2 * ((toE6.symm w0).y5 - b) -
          (toE6.symm w0).y3 * ((toE6.symm w0).y4 - a))) ^ 2) := by
    intro a b c ha hb hc
    have hp : Fam.F0.par a b c := ⟨ha, hb, hc⟩
    have := hpl ⟨F, a, b, c, hp⟩ rfl
    unfold rPlane at this
    rw [Xpl_fst, Xpl_snd, Xpl_thd] at this
    rw [hsymm]
    exact this
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 w0 ρ hρpos hz
  rw [efdIter_eq_DIter', hF_chart_eq, DIter_psi P F hVo (gσ P) hVs l (toE6 y) hwV, abs_mul,
    abs_prod_psiSign, one_mul]
  have := hC P h23 hgs w0 (l.map (psiPerm F)) (by simpa using hl) ρ hρ hρLb hz
  simpa using this


end EinsteinSmallDiameter.Approx.Jet3
