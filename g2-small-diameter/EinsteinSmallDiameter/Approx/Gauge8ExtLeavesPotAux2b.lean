import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux2a
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Faa
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Hb
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Tarr

/-!
# Chart jets of the other-family potentials `h_F`, `F ≠ Fm` (`HRegOtherStmt`)

Near each point of the wide tube, `h_F ∘ Ψ̂ = sigLoc ∘ Θ̂` with `sigLoc = Hb ∘ xOf + Tarr` (same local form of `h_σ` as
`gsigma_local`) and `Θ̂ = thetaHat` the array coordinates, whose jets are `thetaHat_jets` and whose distance to the charges is
`≥ 3L_T/8`. Jets of `sigLoc`: `‖D^j‖ ≤ C ε L_T^{-j}` (`j ≥ 1`), `|sigLoc| ≤ C ε log(1/ε)`; then the scaled Faà di Bruno bound
`comp_scaled_bound` (applied to `sigLoc − sigLoc(Θ̂ ξ)` to avoid the logarithm at order 0).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.GaugeExtX.PotAux2b
open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion
open CoefAux2a CoefAux2b

/-! ### The local scalar formula -/

/-- Local form of `h_σ` in the array coordinates (the scalar analogue of `gsigma_local`, without any distance hypothesis). -/
theorem gsig_local (P : Params) (h23 : P.L2 = P.L3) (z : E6) :
    ∃ (mn0 : ℤ × ℤ) (N : Set E6), IsOpen N ∧ z ∈ N ∧
      ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 4 ∧
      ∀ w ∈ N, ‖baseUnit P (toE6.symm w) - latPt mn0‖ < 7 / 8 ∧
        gσ P w = sigLoc P mn0 (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) := by
  obtain ⟨hA, hB⟩ := gσ_eq_local P h23 z
  set x0 := baseUnit P (toE6.symm z) with hx0
  let N2 : Set E6 := {w | ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8}
  have hN2o : IsOpen N2 :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hzN2 : z ∈ N2 := by simp [N2, hx0]
  have key : ∃ (mn0 : ℤ × ℤ) (N1 : Set E6), IsOpen N1 ∧ z ∈ N1 ∧ ‖x0 - latPt mn0‖ < 3 / 4 ∧
      (∀ w ∈ N1 ∩ N2, gσ P w = Hb P (baseUnit P (toE6.symm w)) +
        Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w))) := by
    by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖x0 - latPt mn0‖ < 3 / 8
    · obtain ⟨mn0, hmn0⟩ := hAc
      obtain ⟨N1, hN1o, hzN1, hN1⟩ := hA mn0 hmn0
      exact ⟨mn0, N1, hN1o, hzN1, by linarith, fun w hw => hN1 w hw.1⟩
    · push_neg at hAc
      obtain ⟨mn0, hmn0⟩ := exists_nearest x0
      obtain ⟨N1, hN1o, hzN1, hN1⟩ := hB hAc
      refine ⟨mn0, N1, hN1o, hzN1, hmn0, fun w hw => ?_⟩
      rw [show gσ P w = Hb P (baseUnit P (toE6.symm w)) from hN1 w hw.1]
      have h0 : chiB P mn0 (toE6.symm w) = 0 := chiB_eq_zero_far P h23 mn0 z w (hAc mn0) hw.2
      have : Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) = 0 := by
        unfold Tarr
        have e : cutoff (Assembly.Potentials.rhoAx (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) / (P.L2 / 4)) = 0 := h0
        rw [e, zero_mul]
      rw [this, add_zero]
  obtain ⟨mn0, N1, hN1o, hzN1, hmn0, hev0⟩ := key
  refine ⟨mn0, N1 ∩ N2, hN1o.inter hN2o, ⟨hzN1, hzN2⟩, hmn0, fun w hw => ⟨?_, ?_⟩⟩
  · have hw2' : ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8 := hw.2
    have h1 := norm_sub_le_norm_sub_add_norm_sub (baseUnit P (toE6.symm w)) x0 (latPt mn0)
    linarith
  · rw [hev0 w hw]
    unfold sigLoc
    rw [baseUnit_eq_xOf P h23 mn0 (toE6.symm w)]

/-- `h_F` along the chart is `g_σ ∘ ψ_F ∘ Ψ̂`. -/
theorem hF_eq_gsig (P : Params) (Fm F : Fam) (n₀ : Construction.E3) (ξ : NX) :
    EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) = gσ P (psiE F (psiHat P Fm n₀ ξ)) := by
  simp only [gσ, psiE, EinsteinSmallDiameter.Approx.hF, Equiv.symm_apply_apply]

/-! ### Jets of `sigLoc` -/

theorem Tarr_zero_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ X : E3p,
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    |Tarr P X| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) := by
  obtain ⟨Ca, hCa0, hCa⟩ := Tarr_iter_bound6
  refine ⟨3 * Ca, by positivity, fun P h23 hgs X hd => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε := PotAux2a.eps_pos P h23 hgs
  have hL1 := PotAux2a.one_le_logeps P h23 hgs
  obtain ⟨hlog1, hlog0⟩ := PotAux2a.log_ratio_le P h23 hgs
  have hL2g := P.L2_ge
  have hρ0 : 0 ≤ Assembly.Potentials.rhoAx X := Real.sqrt_nonneg _
  by_cases hρ : Assembly.Potentials.rhoAx X ≤ 3 * P.L2 / 4
  · have h := hCa P X hd hρ 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at h
    refine h.trans ?_
    set s : ℝ := P.L2 / (2 * P.LT) with hs
    have hs2 : 2 ≤ s := by
      rw [hs, le_div_iff₀ (by positivity)]; linarith
    have h1 : 1 + Assembly.Potentials.rhoAx X / P.LT ≤ 2 * s := by
      have : Assembly.Potentials.rhoAx X / P.LT ≤ 3 * P.L2 / 4 / P.LT :=
        div_le_div_of_nonneg_right hρ hLT.le
      have e : 3 * P.L2 / 4 / P.LT = 3 / 2 * s := by rw [hs]; field_simp; ring
      linarith
    have hpos : 0 < 1 + Assembly.Potentials.rhoAx X / P.LT := by
      have : 0 ≤ Assembly.Potentials.rhoAx X / P.LT := div_nonneg hρ0 hLT.le
      linarith
    have h2 : Real.log (1 + Assembly.Potentials.rhoAx X / P.LT) ≤ Real.log 2 + Real.log s := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log hpos h1
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hfin : 1 + Real.log (1 + Assembly.Potentials.rhoAx X / P.LT) ≤ 3 * Real.log (1 / Scales.ε P) := by
      linarith
    calc Ca * Scales.ε P * (1 + Real.log (1 + Assembly.Potentials.rhoAx X / P.LT))
        ≤ Ca * Scales.ε P * (3 * Real.log (1 / Scales.ε P)) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = 3 * Ca * Scales.ε P * Real.log (1 / Scales.ε P) := by ring
  · push_neg at hρ
    have : Tarr P X = 0 := by
      unfold Tarr
      have e : cutoff (Assembly.Potentials.rhoAx X / (P.L2 / 4)) = 0 := by
        apply cutoff_of_ge
        have h4 : (0:ℝ) < P.L2 / 4 := by positivity
        rw [le_div_iff₀ h4]
        linarith
      rw [e, zero_mul]
    rw [this, abs_zero]
    positivity

theorem sigLoc_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (mn0 : ℤ × ℤ) (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (sigLoc P mn0) X ∧
    |sigLoc P mn0 X| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ‖iteratedFDeriv ℝ j (sigLoc P mn0) X‖ ≤ C * Scales.ε P * P.LT ^ (-(j : ℤ)) := by
  obtain ⟨Ch, hCh0, hCh⟩ := Hbx_jets
  obtain ⟨Ct, hCt0, hCt⟩ := tarr_jets_aux
  obtain ⟨C0, hC00, hC0⟩ := Tarr_zero_bound
  obtain ⟨Cb, hCb0, hCb⟩ := Hb_iter_bound6
  refine ⟨2 * Ch + Ct + C0 + 2 * Cb, by positivity, fun P h23 hgs mn0 X hX => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε := PotAux2a.eps_pos P h23 hgs
  have hL1 := PotAux2a.one_le_logeps P h23 hgs
  obtain ⟨hlog1, hlog0⟩ := PotAux2a.log_ratio_le P h23 hgs
  have hL2g := P.L2_ge
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • Assembly.Potentials.ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  have hnc := notCharge_of_dist P X hd
  obtain ⟨hTs, hTj⟩ := hCt P h23 hgs X hX
  have hHbs : ContDiffAt ℝ ∞ (fun X => Hb P (xOf P mn0 X)) X :=
    ContDiffAt.comp (g := Hb P) (f := xOf P mn0) X (Hb_contDiffAt P _) (contDiff_xOf P mn0).contDiffAt
  have e : sigLoc P mn0 = fun X => Hb P (xOf P mn0 X) + Tarr P X := rfl
  refine ⟨by rw [e]; exact hHbs.add hTs, ?_, ?_⟩
  · have e0 : sigLoc P mn0 X = Hb P (xOf P mn0 X) + Tarr P X := rfl
    rw [e0]
    refine (abs_add_le _ _).trans ?_
    have h1 := hCb P 0 (by norm_num) (xOf P mn0 X)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 := hC0 P h23 hgs X hd
    have h3 : (1 + |Real.log (P.L2 / (2 * P.LT))|) ≤ 2 * Real.log (1 / Scales.ε P) := by
      rw [abs_of_nonneg hlog0]; linarith
    have h4 : |Hb P (xOf P mn0 X)| ≤ 2 * Cb * Scales.ε P * Real.log (1 / Scales.ε P) := by
      refine h1.trans ?_
      calc Cb * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|)
          ≤ Cb * Scales.ε P * (2 * Real.log (1 / Scales.ε P)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 2 * Cb * Scales.ε P * Real.log (1 / Scales.ε P) := by ring
    have hq : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
    nlinarith [mul_nonneg hCh0 hq, mul_nonneg hCt0 hq]
  · intro j hj1 hj6
    have hjs : ContDiffAt ℝ j (fun X => Hb P (xOf P mn0 X)) X := hHbs.of_le (by exact_mod_cast le_top)
    have hjt : ContDiffAt ℝ j (Tarr P) X := hTs.of_le (by exact_mod_cast le_top)
    have e2 : (fun X => Hb P (xOf P mn0 X) + Tarr P X) = (fun X => Hb P (xOf P mn0 X)) + Tarr P := rfl
    rw [e, e2, iteratedFDeriv_add_apply hjs hjt]
    refine (norm_add_le _ _).trans ?_
    have h1 := hCh P mn0 X j hj6
    have h2 := hTj j hj1 hj6
    have hz : 0 ≤ P.LT ^ (-(j : ℤ)) := zpow_nonneg hLT.le _
    -- scale: (1 + |log s|) (1/(2 L₂))^j ≤ L_T^{-j}
    set s : ℝ := P.L2 / (2 * P.LT) with hs
    have hs2 : 2 ≤ s := by
      rw [hs, le_div_iff₀ (by positivity)]; linarith
    have hlogs : Real.log s ≤ s := by
      have := Real.log_le_sub_one_of_pos (show 0 < s by linarith)
      linarith
    have hbase : 1 / (2 * P.L2) = P.LT⁻¹ * (1 / (4 * s)) := by
      rw [hs]; field_simp; ring
    have hq1 : 1 / (4 * s) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hq0 : 0 ≤ 1 / (4 * s) := by positivity
    have hpow : (1 / (2 * P.L2)) ^ j ≤ P.LT ^ (-(j : ℤ)) * (1 / (4 * s)) := by
      rw [hbase, mul_pow, zpow_neg, zpow_natCast, inv_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc (1 / (4 * s)) ^ j ≤ (1 / (4 * s)) ^ 1 :=
            pow_le_pow_of_le_one hq0 hq1 hj1
        _ = 1 / (4 * s) := pow_one _
    have hsc : (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ j ≤ P.LT ^ (-(j : ℤ)) := by
      rw [← hs, abs_of_nonneg (by rw [hs]; exact hlog0)]
      have hA : 0 ≤ (1 / (2 * P.L2)) ^ j := by positivity
      calc (1 + Real.log s) * (1 / (2 * P.L2)) ^ j
          ≤ (1 + Real.log s) * (P.LT ^ (-(j : ℤ)) * (1 / (4 * s))) :=
            mul_le_mul_of_nonneg_left hpow (by have := (by rw [hs]; exact hlog0 : 0 ≤ Real.log s); linarith)
        _ = P.LT ^ (-(j : ℤ)) * ((1 + Real.log s) * (1 / (4 * s))) := by ring
        _ ≤ P.LT ^ (-(j : ℤ)) * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hz
            have : (1 + Real.log s) * (1 / (4 * s)) ≤ 1 := by
              rw [← mul_div_assoc, mul_one, div_le_one (by positivity)]
              linarith
            exact this
        _ = P.LT ^ (-(j : ℤ)) := mul_one _
    have h1' : ‖iteratedFDeriv ℝ j (fun X => Hb P (xOf P mn0 X)) X‖ ≤ Ch * Scales.ε P * P.LT ^ (-(j : ℤ)) := by
      refine h1.trans ?_
      calc Ch * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ j
          = Ch * Scales.ε P * ((1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ j) := by ring
        _ ≤ Ch * Scales.ε P * P.LT ^ (-(j : ℤ)) :=
            mul_le_mul_of_nonneg_left hsc (by positivity)
    have hq : 0 ≤ Scales.ε P * P.LT ^ (-(j : ℤ)) := by positivity
    nlinarith [mul_nonneg hCh0 hq, mul_nonneg hCt0 hq, mul_nonneg hC00 hq, mul_nonneg hCb0 hq]

/-! ### Generic shift by a constant -/

theorem iter_sub_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → ℝ) (x : E) (k : ℕ)
    (hk : 1 ≤ k) (hf : ContDiffAt ℝ k f x) (c : ℝ) :
    iteratedFDeriv ℝ k (fun y => f y - c) x = iteratedFDeriv ℝ k f x := by
  have e : (fun y => f y - c) = f - fun _ => c := rfl
  rw [e, iteratedFDeriv_sub_apply hf contDiffAt_const, iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, sub_zero]

/-! ### The statement -/

theorem hRegOther : PotAux2a.HRegOtherStmt := by
  obtain ⟨CΘ, hCΘ0, hΘ⟩ := thetaHat_jets
  obtain ⟨CS, hCS0, hS⟩ := sigLoc_jets
  set K : ℝ := max CΘ 1 with hK
  have hK1 : 1 ≤ K := le_max_right _ _
  refine ⟨720 * CS * K ^ 6, by positivity, fun P h23 hgs Fm F hF n₀ => ?_⟩
  have hLT := P.LT_pos
  have hε := PotAux2a.eps_pos P h23 hgs
  have hL1 := PotAux2a.one_le_logeps P h23 hgs
  set f : NX → ℝ := fun ξ => EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) with hf
  have hfg : ∀ ξ, f ξ = gσ P (psiE F (psiHat P Fm n₀ ξ)) := fun ξ => hF_eq_gsig P Fm F n₀ ξ
  have hdist0 : ∀ (mn0 : ℤ × ℤ) (ξ : NX), ‖ξ.2‖ < 3 * P.LT / 8 →
      ∀ c : ℤ, 3 * P.LT / 16 ≤ ‖thetaHat P Fm F mn0 n₀ ξ - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖ :=
    fun mn0 ξ hξ c => le_trans (by linarith) (thetaHat_charge_dist P Fm F hF mn0 n₀ ξ hξ c)
  -- local equality with `sigLoc ∘ Θ̂`
  have hloc : ∀ ξ : NX, ∃ (mn0 : ℤ × ℤ), ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 7 / 8 ∧
      f =ᶠ[nhds ξ] fun ξ' => sigLoc P mn0 (thetaHat P Fm F mn0 n₀ ξ') := by
    intro ξ
    obtain ⟨mn0, N, hNo, hzN, -, hN⟩ := gsig_local P h23 (psiE F (psiHat P Fm n₀ ξ))
    refine ⟨mn0, (hN _ hzN).1, ?_⟩
    have hc : Continuous (fun ξ' : NX => psiE F (psiHat P Fm n₀ ξ')) :=
      ((contDiff_psiE F).comp (contDiff_psiHat P Fm n₀)).continuous
    have h1 : ∀ᶠ ξ' in nhds ξ, psiE F (psiHat P Fm n₀ ξ') ∈ N := hc.continuousAt.eventually (hNo.mem_nhds hzN)
    filter_upwards [h1] with ξ' hξ'
    rw [hfg]
    exact (hN _ hξ').2
  refine ⟨?_, fun ξ hξ1 hξ2 => ?_⟩
  · intro ξ hξ
    obtain ⟨mn0, -, hev⟩ := hloc ξ
    refine ContDiffAt.contDiffWithinAt ?_
    have hg := (hS P h23 hgs mn0 (thetaHat P Fm F mn0 n₀ ξ) (hdist0 mn0 ξ hξ)).1
    have h1 : ContDiffAt ℝ ∞ (fun ξ' => sigLoc P mn0 (thetaHat P Fm F mn0 n₀ ξ')) ξ :=
      ContDiffAt.comp (g := sigLoc P mn0) (f := thetaHat P Fm F mn0 n₀) ξ hg
        (contDiff_thetaHat P Fm F mn0 n₀).contDiffAt
    exact h1.congr_of_eventuallyEq hev
  · have hξ2' : ‖ξ.2‖ < 3 * P.LT / 8 := by linarith
    obtain ⟨mn0, hb, hev⟩ := hloc ξ
    set g : E3p → ℝ := sigLoc P mn0 with hg
    set Θ := thetaHat P Fm F mn0 n₀ with hΘdef
    obtain ⟨hgs0, hg0, hgj⟩ := hS P h23 hgs mn0 (Θ ξ) (hdist0 mn0 ξ hξ2')
    have hξΘ : ξ ∈ thetaRegion P Fm F mn0 n₀ := ⟨by linarith, hξ2', by linarith⟩
    have hf0 : f ξ = g (Θ ξ) := hev.eq_of_nhds
    have hCle : CS ≤ 720 * CS * K ^ 6 := by
      have : 1 ≤ 720 * K ^ 6 := by
        have := one_le_pow₀ (n := 6) hK1
        linarith
      nlinarith
    refine ⟨?_, fun k hk1 hk6 => ?_⟩
    · rw [hf0]
      refine hg0.trans ?_
      have : 0 ≤ Scales.ε P * Real.log (1 / Scales.ε P) := by positivity
      nlinarith
    · have hfeq : iteratedFDeriv ℝ k f ξ = iteratedFDeriv ℝ k (fun ξ' => g (Θ ξ')) ξ := by
        have h1' : f =ᶠ[nhdsWithin ξ Set.univ] fun ξ' => g (Θ ξ') := by rwa [nhdsWithin_univ]
        have := Filter.EventuallyEq.iteratedFDerivWithin_eq (𝕜 := ℝ) h1' (by simpa using hev.eq_of_nhds) k
        simpa [iteratedFDerivWithin_univ] using this
      rw [hfeq]
      -- shift
      set c : ℝ := g (Θ ξ) with hc
      have hΦΘ : ContDiffAt ℝ ∞ (fun ξ' => g (Θ ξ')) ξ :=
        ContDiffAt.comp (g := g) (f := Θ) ξ hgs0 (contDiff_thetaHat P Fm F mn0 n₀).contDiffAt
      have hk' : ContDiffAt ℝ (k : WithTop ℕ∞) (fun ξ' => g (Θ ξ')) ξ := hΦΘ.of_le (by exact_mod_cast le_top)
      have hshift : iteratedFDeriv ℝ k (fun ξ' => g (Θ ξ')) ξ =
          iteratedFDeriv ℝ k ((fun X => g X - c) ∘ Θ) ξ := by
        have := iter_sub_const (fun ξ' => g (Θ ξ')) ξ k hk1 hk' c
        rw [← this]; rfl
      rw [hshift]
      set t : Set E3p := Metric.ball (Θ ξ) (3 * P.LT / 16) with ht
      set s : Set NX := thetaRegion P Fm F mn0 n₀ ∩ {ξ' | ‖ξ'.2‖ < 3 * P.LT / 8} ∩ (Θ ⁻¹' t) with hs
      have hso : IsOpen s :=
        ((isOpen_thetaRegion P Fm F mn0 n₀).inter (isOpen_lt continuous_snd.norm continuous_const)).inter
          (Metric.isOpen_ball.preimage (contDiff_thetaHat P Fm F mn0 n₀).continuous)
      have hξs : ξ ∈ s := ⟨⟨hξΘ, hξ2'⟩, by simp [ht, Metric.mem_ball]; positivity⟩
      have hdist : ∀ X ∈ t, ∀ c' : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c' : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
        intro X hX c'
        have hX' : ‖X - Θ ξ‖ < 3 * P.LT / 16 := by simpa [ht, Metric.mem_ball, dist_eq_norm] using hX
        have h1 := thetaHat_charge_dist P Fm F hF mn0 n₀ ξ hξ2' c'
        have h2 : ‖Θ ξ - ((2 * c' : ℝ) * P.LT) • Assembly.Potentials.ez‖ ≤
            ‖Θ ξ - X‖ + ‖X - ((2 * c' : ℝ) * P.LT) • Assembly.Potentials.ez‖ := by
          have := norm_add_le (Θ ξ - X) (X - ((2 * c' : ℝ) * P.LT) • Assembly.Potentials.ez)
          simpa using this
        have h3 : ‖Θ ξ - X‖ = ‖X - Θ ξ‖ := norm_sub_rev _ _
        have h1' : 3 * P.LT / 8 ≤ ‖Θ ξ - ((2 * c' : ℝ) * P.LT) • Assembly.Potentials.ez‖ := h1
        linarith
      have hgt : ContDiffOn ℝ k (fun X => g X - c) t := by
        intro X hX
        have := (hS P h23 hgs mn0 X (hdist X hX)).1
        exact ((this.of_le (by exact_mod_cast le_top)).sub contDiffAt_const).contDiffWithinAt
      have hΘs : ContDiffOn ℝ k Θ s :=
        (contDiff_thetaHat P Fm F mn0 n₀).contDiffOn.of_le (by exact_mod_cast le_top)
      have hmaps : Set.MapsTo Θ s t := fun ξ' hξ' => hξ'.2
      have hC : ∀ i' ≤ k, ‖iteratedFDeriv ℝ i' (fun X => g X - c) (Θ ξ)‖ ≤
          (CS * Scales.ε P) * P.LT ^ (-(i' : ℤ)) := by
        intro i' hi'
        rcases Nat.eq_zero_or_pos i' with h0 | hpos
        · subst h0
          rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
          have : g (Θ ξ) - c = 0 := sub_self _
          simp only [this, abs_zero]
          positivity
        · rw [iter_sub_const g (Θ ξ) i' hpos (hgs0.of_le (by exact_mod_cast le_top)) c]
          have := hgj i' hpos (by omega)
          linarith
      have hD : ∀ i', 1 ≤ i' → i' ≤ k → ‖iteratedFDeriv ℝ i' Θ ξ‖ ≤ K * P.LT ^ (1 - (i' : ℤ)) := by
        intro i' h1 h2
        refine (hΘ P h23 Fm F mn0 n₀ i' h1 (by omega) ξ hξΘ).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg hLT.le _)
      have key := comp_scaled_bound k P.LT (CS * Scales.ε P) K hLT hK1 (fun X => g X - c) Θ s t ξ hso
        Metric.isOpen_ball hgt hΘs hmaps hξs hC hD
      refine key.trans ?_
      have hf : (k.factorial : ℝ) ≤ 720 := by
        have : k.factorial ≤ (6 : ℕ).factorial := Nat.factorial_le hk6
        exact_mod_cast this
      have hKk : K ^ k ≤ K ^ 6 := pow_le_pow_right₀ hK1 hk6
      have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
      have hn : 0 ≤ CS * Scales.ε P := by positivity
      calc (k.factorial : ℝ) * (CS * Scales.ε P) * K ^ k * P.LT ^ (-(k : ℤ))
          ≤ 720 * (CS * Scales.ε P) * K ^ 6 * P.LT ^ (-(k : ℤ)) := by
            refine mul_le_mul_of_nonneg_right ?_ hz
            calc (k.factorial : ℝ) * (CS * Scales.ε P) * K ^ k
                ≤ 720 * (CS * Scales.ε P) * K ^ k :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hn) (by positivity)
              _ ≤ 720 * (CS * Scales.ε P) * K ^ 6 :=
                  mul_le_mul_of_nonneg_left hKk (by positivity)
        _ = 720 * CS * K ^ 6 * Scales.ε P * P.LT ^ (-(k : ℤ)) := by ring

end EinsteinSmallDiameter.Approx.GaugeExtX.PotAux2b
