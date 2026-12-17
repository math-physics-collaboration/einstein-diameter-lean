import EinsteinSmallDiameter.Approx.CFBoundAux8

/-!
# Sharp gradient of the potentials (helper of `CFBound.lean`, lemma `hF_grad_sharp`)

`sigma_sharp`: `|E_a h_σ| ≤ C (g_s/ρ + ε)/ρ` for `0 < ρ ≤ L_b` and `ρ ≤` the distance to every plane of `σ` (no lower bound on `ρ`).
Two regimes: base point at distance `≥ 1/16` from the lattice of axes (raw form `2ε green1 + χ ε osc`, exponential decay of
`osc`: `Tosc_grad`), or near an axis (`S ≡ 1`, `χ ≡ 1`, array gradient `Aarr_grad_sharp`). `cfb_hF_sharp`: transport to `h_F`.
-/

open scoped ContDiff RealInnerProductSpace
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section SharpSigma

theorem wBase_const (P : Params) (a : Fin 6) : ∃ c : E2, wBase P a = (fun _ => c) ∧ ‖c‖ ≤ 1 / (2 * P.L2) := by
  have hL2 := P.L2_pos
  have hn : ∀ i : Fin 2, ‖(1 / (2 * P.L2)) • (EuclideanSpace.single i (1:ℝ) : E2)‖ ≤ 1 / (2 * P.L2) := fun i => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; simp
  fin_cases a
  · exact ⟨0, rfl, by simp; positivity⟩
  · exact ⟨0, rfl, by simp; positivity⟩
  · exact ⟨0, rfl, by simp; positivity⟩
  · exact ⟨_, rfl, hn 0⟩
  · exact ⟨_, rfl, hn 1⟩
  · exact ⟨0, rfl, by simp; positivity⟩

theorem contDiff_wBase (P : Params) (a : Fin 6) : ContDiff ℝ ∞ (wBase P a) := by
  obtain ⟨c, hc, -⟩ := wBase_const P a; rw [hc]; exact contDiff_const

theorem contDiff_wArr (P : Params) (a : Fin 6) : ContDiff ℝ ∞ (wArr P a) := by
  obtain ⟨L, c, hc, -⟩ := wArr_affine P a; rw [hc]; exact (L.contDiff).add contDiff_const

/-- The sharp bound function. -/
noncomputable def sharpB (P : Params) (ρ : ℝ) : ℝ := (P.gs / ρ + Scales.ε P) * ρ⁻¹

theorem sigma_sharp_R2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (z : E6) (a : Fin 6) (ρ : ℝ), 0 < ρ →
    ρ ≤ P.L2 → ∀ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 1 / 16 →
    (∀ j : ℤ, ρ ≤ ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖) →
    |DIter P [a] (gσ P) z| ≤ C * sharpB P ρ := by
  obtain ⟨Cg, hCg0, hCg⟩ := greenR1_bound
  obtain ⟨Cs, hCs0, hCs⟩ := Aarr_grad_sharp
  refine ⟨Cg + Cs + 2, by positivity, fun P h23 z a ρ hρ hρL mn0 hmn0 hdist => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set a' : ℤ := 2 * mn0.1 with ha'
  set b' : ℤ := 2 * mn0.2 with hb'
  obtain ⟨N, hNo, hzN, hN⟩ := (gσ_eq_local P h23 z).1 mn0 (by linarith)
  set N2 : Set E6 := N ∩ {w : E6 | ‖baseUnit P (toE6.symm w) - latPt mn0‖ < 1 / 8} with hN2
  have hN2o : IsOpen N2 := hNo.inter (isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm)
    continuous_const)
  have hzN2 : z ∈ N2 := ⟨hzN, by simp only [Set.mem_setOf_eq]; linarith⟩
  set G1 : E2 → ℝ := fun x => 2 * Scales.ε P * (greenR1 x - Real.log (P.L2 / (2 * P.LT))) with hG1
  have hG1d : ∀ x : E2, ContDiffAt ℝ ∞ G1 x := fun x =>
    contDiffAt_const.mul ((contDiffAt_greenR1 x).sub contDiffAt_const)
  have hN' : ∀ w ∈ N2, gσ P w = G1 (baseUnit P (toE6.symm w)) + Aarr P (Xarr P a' b' (toE6.symm w)) := by
    intro w hw
    have hv : ‖baseUnit P (toE6.symm w) - latPt mn0‖ < 1 / 8 := hw.2
    rw [hN w hw.1]
    have hS : Ssum (baseUnit P (toE6.symm w)) = 1 := by
      rw [Ssum_single mn0 _ (by linarith)]
      simp only [cutN, norm_smul, Real.norm_eq_abs]
      exact cutoff_of_le (by norm_num; linarith)
    have hc : cutoff (rhoAx (Xarr P a' b' (toE6.symm w)) / (P.L2 / 4)) = 1 := by
      have e : rhoAx (Xarr P a' b' (toE6.symm w)) = 2 * P.L2 * ‖baseUnit P (toE6.symm w) - latPt mn0‖ :=
        rhoB_eq P h23 mn0 (toE6.symm w)
      rw [e]
      apply cutoff_of_le
      rw [div_le_one (by positivity)]
      nlinarith
    show Hb P _ + (cutoff (rhoAx (Xarr P a' b' (toE6.symm w)) / (P.L2 / 4)) * Aarr P (Xarr P a' b' (toE6.symm w))) = _
    rw [hc, one_mul]
    simp only [Hb, hG1, hS, mul_one]
  have hdist0 : ∀ j : ℤ, 0 < ‖Xarr P a' b' (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := fun j =>
    lt_of_lt_of_le hρ (hdist j)
  have hdistLT : True := trivial
  set V : Set E6 := {w : E6 | (1 / P.LT) • Xarr P a' b' (toE6.symm w) ∉ charges} with hV
  have hVo : IsOpen V := by
    have hc : Continuous (fun w : E6 => (1 / P.LT) • Xarr P a' b' (toE6.symm w)) :=
      (continuous_const_smul (1 / P.LT)).comp (contDiff_Xarr P a' b').continuous
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hzV : z ∈ V := notCharge_of_pos P _ hdist0
  have hU : IsOpen (N2 ∩ V) := hN2o.inter hVo
  have hzU : z ∈ N2 ∩ V := ⟨hzN2, hzV⟩
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hgd : ∀ w : E6, ContDiffAt ℝ ∞ (fun w : E6 => G1 (baseUnit P (toE6.symm w))) w := fun w =>
    ContDiffAt.comp (g := G1) (f := fun w : E6 => baseUnit P (toE6.symm w)) w (hG1d _) hΛ0.contDiffAt
  have hAd : ∀ w ∈ N2 ∩ V, ContDiffAt ℝ ∞ (fun w : E6 => Aarr P (Xarr P a' b' (toE6.symm w))) w := fun w hw =>
    ContDiffAt.comp (g := Aarr P) (f := fun w : E6 => Xarr P a' b' (toE6.symm w)) w
      (contDiffAt_Aarr P _ hw.2) (contDiff_Xarr P a' b').contDiffAt
  have h1 : DIter P [a] (gσ P) z = DIter P [a] (fun w : E6 => G1 (baseUnit P (toE6.symm w)) +
      Aarr P (Xarr P a' b' (toE6.symm w))) z := DIter_congr_open P hN2o _ _ hN' [a] z hzN2
  have h2 := DIter_add P hU (fun w : E6 => G1 (baseUnit P (toE6.symm w)))
    (fun w : E6 => Aarr P (Xarr P a' b' (toE6.symm w))) (fun w _ => hgd w) hAd [a] z hzU
  have h3 : DIter P [a] (fun w : E6 => G1 (baseUnit P (toE6.symm w))) z =
      fderiv ℝ G1 (baseUnit P (toE6.symm z)) (wBase P a (baseUnit P (toE6.symm z))) :=
    DIter_comp_intertwine P (wBase P) (contDiff_wBase P) _ hΛ0 (fun a z => fderiv_base_frame P a z)
      isOpen_univ G1 (fun c _ => hG1d c) [a] z (Set.mem_univ _)
  have h4 : DIter P [a] (fun w : E6 => Aarr P (Xarr P a' b' (toE6.symm w))) z =
      fderiv ℝ (Aarr P) (Xarr P a' b' (toE6.symm z)) (wArr P a (Xarr P a' b' (toE6.symm z))) :=
    DIter_comp_intertwine P (wArr P) (contDiff_wArr P) _ (contDiff_Xarr P a' b')
      (fun i z => fderiv_Xarr_frame P a' b' i z)
      (Assembly.Potentials.isClosed_charges.isOpen_compl.preimage (continuous_const_smul (1 / P.LT)) :
        IsOpen {X : Assembly.Potentials.E3 | (1 / P.LT) • X ∉ charges}) (Aarr P)
      (fun c hc => contDiffAt_Aarr P c hc) [a] z (notCharge_of_pos P _ hdist0)
  rw [h1, h2, h3, h4]
  -- bounds
  have hx := baseUnit P (toE6.symm z)
  have hb1 : ‖fderiv ℝ G1 (baseUnit P (toE6.symm z))‖ ≤ 2 * Scales.ε P * Cg := by
    have hd : DifferentiableAt ℝ greenR1 (baseUnit P (toE6.symm z)) :=
      (contDiffAt_greenR1 _).differentiableAt (by simp)
    have e : fderiv ℝ G1 (baseUnit P (toE6.symm z)) = (2 * Scales.ε P) • fderiv ℝ greenR1 (baseUnit P (toE6.symm z)) := by
      have : G1 = fun x => (2 * Scales.ε P) * (greenR1 x - Real.log (P.L2 / (2 * P.LT))) := rfl
      rw [this, fderiv_const_mul (hd.sub_const _), fderiv_sub_const]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_left (hCg 1 (by norm_num) _) (by positivity)
  obtain ⟨c, hc, hcn⟩ := wBase_const P a
  have hw1 : ‖wBase P a (baseUnit P (toE6.symm z))‖ ≤ 1 / (2 * P.L2) := by rw [hc]; exact hcn
  have hT1 : |fderiv ℝ G1 (baseUnit P (toE6.symm z)) (wBase P a (baseUnit P (toE6.symm z)))| ≤
      Scales.ε P * Cg * (1 / P.L2) := by
    have := (fderiv ℝ G1 (baseUnit P (toE6.symm z))).le_opNorm (wBase P a (baseUnit P (toE6.symm z)))
    rw [← Real.norm_eq_abs]
    refine this.trans ?_
    calc ‖fderiv ℝ G1 (baseUnit P (toE6.symm z))‖ * ‖wBase P a (baseUnit P (toE6.symm z))‖
        ≤ (2 * Scales.ε P * Cg) * (1 / (2 * P.L2)) := mul_le_mul hb1 hw1 (norm_nonneg _) (by positivity)
      _ = Scales.ε P * Cg * (1 / P.L2) := by field_simp
  have hrb : rhoAx (Xarr P a' b' (toE6.symm z)) ≤ 3 * P.L2 / 4 := by
    have e : rhoAx (Xarr P a' b' (toE6.symm z)) = 2 * P.L2 * ‖baseUnit P (toE6.symm z) - latPt mn0‖ :=
      rhoB_eq P h23 mn0 (toE6.symm z)
    rw [e]; nlinarith
  have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; positivity
  have h2mt : 2 * Scales.mt P * P.L2 ≤ 1 := by
    have hmtL : 2 * Scales.mt P * P.L2 = P.LT / P.L3 := by unfold Scales.mt; field_simp
    rw [hmtL, div_le_one P.L3_pos]; linarith [P.L3_ge]
  have hmtρ : 2 * Scales.mt P * rhoAx (Xarr P a' b' (toE6.symm z)) ≤ 1 := by
    have : rhoAx (Xarr P a' b' (toE6.symm z)) ≤ P.L2 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
  have hw2 : ‖wArr P a (Xarr P a' b' (toE6.symm z))‖ ≤ 1 := wArr_norm_le P a _ hmtρ
  have hb2 := hCs P ρ hρ _ hdist
  have hT2 : |fderiv ℝ (Aarr P) (Xarr P a' b' (toE6.symm z)) (wArr P a (Xarr P a' b' (toE6.symm z)))| ≤
      Cs * Scales.ε P / ρ + 2 * P.gs * (ρ ^ 2)⁻¹ := by
    have := (fderiv ℝ (Aarr P) (Xarr P a' b' (toE6.symm z))).le_opNorm (wArr P a (Xarr P a' b' (toE6.symm z)))
    rw [← Real.norm_eq_abs]
    refine this.trans ?_
    calc _ ≤ ‖fderiv ℝ (Aarr P) (Xarr P a' b' (toE6.symm z))‖ * 1 :=
          mul_le_mul_of_nonneg_left hw2 (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hb2
  refine (abs_add_le _ _).trans ?_
  have hρL' : 1 / P.L2 ≤ 1 / ρ := one_div_le_one_div_of_le hρ hρL
  have hgs : 0 < P.gs := P.gs_pos
  have hsb : sharpB P ρ = P.gs * (ρ ^ 2)⁻¹ + Scales.ε P / ρ := by
    unfold sharpB; field_simp
  rw [hsb]
  have e1 : Scales.ε P * Cg * (1 / P.L2) ≤ Cg * (Scales.ε P / ρ) := by
    have := mul_le_mul_of_nonneg_left hρL' (mul_nonneg hε hCg0)
    calc Scales.ε P * Cg * (1 / P.L2) ≤ Scales.ε P * Cg * (1 / ρ) := this
      _ = Cg * (Scales.ε P / ρ) := by ring
  have hpos1 : 0 ≤ Scales.ε P / ρ := div_nonneg hε hρ.le
  have hpos2 : 0 ≤ P.gs * (ρ ^ 2)⁻¹ := by positivity
  have e2 : Cs * Scales.ε P / ρ = Cs * (Scales.ε P / ρ) := by ring
  rw [e2] at hT2
  have e3 : 2 * P.gs * (ρ ^ 2)⁻¹ = 2 * (P.gs * (ρ ^ 2)⁻¹) := by ring
  rw [e3] at hT2
  have k1 := mul_nonneg hCs0 hpos1
  have k2 := mul_nonneg hCg0 hpos1
  have k3 := mul_nonneg hCg0 hpos2
  have k4 := mul_nonneg hCs0 hpos2
  calc _ ≤ Scales.ε P * Cg * (1 / P.L2) + (Cs * (Scales.ε P / ρ) + 2 * (P.gs * (ρ ^ 2)⁻¹)) := add_le_add hT1 hT2
    _ ≤ Cg * (Scales.ε P / ρ) + (Cs * (Scales.ε P / ρ) + 2 * (P.gs * (ρ ^ 2)⁻¹)) := by linarith
    _ ≤ (Cg + Cs + 2) * (P.gs * (ρ ^ 2)⁻¹ + Scales.ε P / ρ) := by nlinarith

/-- The oscillating array term in the transverse coordinates. -/
noncomputable def Tosc (P : Params) (X : Assembly.Potentials.E3) : ℝ :=
  cutoff (rhoAx X / (P.L2 / 4)) * (Scales.ε P * osc ((1 / P.LT) • X))

/-- `ε·osc(X/L_T)`. -/
noncomputable def Aosc (P : Params) (X : Assembly.Potentials.E3) : ℝ := Scales.ε P * osc ((1 / P.LT) • X)

theorem contDiffAt_osc (Y : Assembly.Potentials.E3) (hY : 0 < rhoAx Y) : ContDiffAt ℝ ∞ osc Y := by
  have hYn : Y ∉ charges := fun hc => by have := Assembly.PotentialDecay.rhoAx_charge hc; linarith
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  have hAP : ContDiffAt ℝ ∞ arrayPot Y := hcd.contDiffAt (hopen.mem_nhds hYn)
  have hLd := contDiffAt_log_rhoAx Y hY
  have hpos : ∀ᶠ Y' in nhds Y, 0 < rhoAx Y' :=
    Assembly.PotentialDecay.continuous_rhoAx.continuousAt.eventually (lt_mem_nhds hY)
  have hlogeq : ∀ᶠ Y' in nhds Y, Real.log (rhoAx Y' / 4) = Real.log (rhoAx Y') - Real.log 4 := by
    filter_upwards [hpos] with Y' h
    rw [Real.log_div h.ne' (by norm_num)]
  have : osc =ᶠ[nhds Y] fun Y' => arrayPot Y' - (2 * (Real.log (rhoAx Y') - Real.log 4) +
      2 * Real.eulerMascheroniConstant) := by
    filter_upwards [hlogeq] with Y' h
    simp only [osc, h]
  refine ContDiffAt.congr_of_eventuallyEq ?_ this
  exact hAP.sub (((hLd.sub contDiffAt_const).const_smul (2 : ℝ)).add contDiffAt_const)

theorem exp_neg_le (t : ℝ) (ht : 0 < t) : Real.exp (-Real.pi * t) ≤ 1 / t := by
  have h1 : Real.pi * t + 1 ≤ Real.exp (Real.pi * t) := Real.add_one_le_exp _
  have hpi : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h2 : Real.exp (-Real.pi * t) = (Real.exp (Real.pi * t))⁻¹ := by rw [neg_mul, Real.exp_neg]
  rw [h2]
  have hpos := Real.exp_pos (Real.pi * t)
  rw [inv_eq_one_div, div_le_div_iff₀ hpos ht]
  nlinarith

theorem Tosc_grad : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3), P.L2 / 8 ≤ rhoAx X →
    ContDiffAt ℝ ∞ (Tosc P) X ∧ ‖fderiv ℝ (Tosc P) X‖ ≤ C * Scales.ε P / P.L2 := by
  obtain ⟨Cu, hCu⟩ := Assembly.Potentials.arrayPot_osc_decay
  obtain ⟨Cχ, hCχ0, hCχ⟩ := chiX_bound
  refine ⟨|Cu| * (8 + 4 * Cχ), by positivity, fun P X hρb => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hρpos : 0 < rhoAx X := lt_of_lt_of_le (by positivity) hρb
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set Y := κ • X with hY
  have hρY : rhoAx Y = κ * rhoAx X := fcC_rho_smul κ hκ0.le X
  have hρYhalf : 1 / 2 ≤ rhoAx Y := by
    rw [hρY, hκ]
    have : P.L2 / 8 * (1 / P.LT) ≤ 1 / P.LT * rhoAx X := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hρb (by positivity)
    have h4 : 1 / 2 ≤ P.L2 / 8 * (1 / P.LT) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]; nlinarith [P.L2_ge]
    linarith
  have hρYpos : 0 < rhoAx Y := by linarith
  let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMX : M X = Y := by simp [M, hY]
  have hUo : IsOpen {Y : Assembly.Potentials.E3 | 0 < rhoAx Y} :=
    isOpen_lt continuous_const Assembly.PotentialDecay.continuous_rhoAx
  have hoscU : ContDiffOn ℝ ∞ osc {Y : Assembly.Potentials.E3 | 0 < rhoAx Y} :=
    fun Y' hY' => (contDiffAt_osc Y' hY').contDiffWithinAt
  have hdiff : ContDiffAt ℝ ∞ (osc ∘ M) X := by
    have h1 : ContDiffAt ℝ ∞ osc (M X) := by rw [hMX]; exact contDiffAt_osc Y hρYpos
    exact h1.comp X M.contDiff.contDiffAt
  have hAosc : Aosc P = fun X => Scales.ε P * (osc ∘ M) X := by
    funext X'; simp [Aosc, M, hκ]
  have hAd : ContDiffAt ℝ ∞ (Aosc P) X := by rw [hAosc]; exact contDiffAt_const.mul hdiff
  have hρ0pos : 0 < P.L2 / 4 := by positivity
  have hχd : ContDiff ℝ ∞ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) :=
    contDiff_chiX _ hρ0pos
  have hT : Tosc P = fun X => cutoff (rhoAx X / (P.L2 / 4)) * Aosc P X := rfl
  refine ⟨?_, ?_⟩
  · rw [hT]; exact hχd.contDiffAt.mul hAd
  -- the derivative
  have hdecay0 := hCu 0 (by norm_num) Y hρYhalf
  have hdecay1 := hCu 1 (by norm_num) Y hρYhalf
  have hosc : (fun Y : Assembly.Potentials.E3 => arrayPot Y - (2 * Real.log (rhoAx Y / 4) +
      2 * Real.eulerMascheroniConstant)) = osc := rfl
  rw [hosc] at hdecay0 hdecay1
  simp only [norm_iteratedFDeriv_zero] at hdecay0
  have hex1 : Real.exp (-Real.pi * rhoAx Y) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [Real.pi_pos]
  have hex2 := exp_neg_le (rhoAx Y) hρYpos
  have hcut : |cutoff (rhoAx X / (P.L2 / 4))| ≤ 1 := by
    rw [abs_of_nonneg (fcC_cutoff_props.1 _).1]; exact (fcC_cutoff_props.1 _).2
  have h1 := cfb_iter_comp_right osc _ hUo hoscU M X (by rw [hMX]; exact hρYpos) 1
  rw [hMX] at h1
  have hDA : ‖fderiv ℝ (Aosc P) X‖ ≤ Scales.ε P * (|Cu| * (1 / rhoAx Y) * κ) := by
    have hd : DifferentiableAt ℝ (osc ∘ M) X := hdiff.differentiableAt (by simp)
    rw [hAosc, fderiv_const_mul hd, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    apply mul_le_mul_of_nonneg_left _ hε
    rw [← norm_iteratedFDeriv_one]
    refine h1.trans ?_
    rw [pow_one]
    refine mul_le_mul ?_ hM (norm_nonneg _) (by positivity)
    calc ‖iteratedFDeriv ℝ 1 osc Y‖ ≤ Cu * Real.exp (-Real.pi * rhoAx Y) := hdecay1
      _ ≤ |Cu| * Real.exp (-Real.pi * rhoAx Y) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |Cu| * (1 / rhoAx Y) := mul_le_mul_of_nonneg_left hex2 (abs_nonneg _)
  have hAv : |Aosc P X| ≤ Scales.ε P * |Cu| := by
    show |Scales.ε P * osc ((1 / P.LT) • X)| ≤ _
    rw [abs_mul, abs_of_nonneg hε]
    apply mul_le_mul_of_nonneg_left _ hε
    calc |osc Y| ≤ Cu * Real.exp (-Real.pi * rhoAx Y) := hdecay0
      _ ≤ |Cu| * Real.exp (-Real.pi * rhoAx Y) := mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ |Cu| * 1 := mul_le_mul_of_nonneg_left hex1 (abs_nonneg _)
      _ = |Cu| := mul_one _
  have hDχ : ‖fderiv ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ ≤ Cχ * (4 / P.L2) := by
    rw [← norm_iteratedFDeriv_one]
    refine (hCχ (P.L2 / 4) hρ0pos 1 (by norm_num) X).trans ?_
    rw [pow_one, inv_div]
  have hdχ : DifferentiableAt ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X :=
    (hχd.differentiable (by simp)) X
  have hdA : DifferentiableAt ℝ (Aosc P) X := hAd.differentiableAt (by simp)
  have hmul := hdχ.hasFDerivAt.mul hdA.hasFDerivAt
  have e : fderiv ℝ (fun X' : Assembly.Potentials.E3 => cutoff (rhoAx X' / (P.L2 / 4)) * Aosc P X') X =
      cutoff (rhoAx X / (P.L2 / 4)) • fderiv ℝ (Aosc P) X +
        Aosc P X • fderiv ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X := hmul.fderiv
  rw [hT, e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hκρ : (1 / rhoAx Y) * κ = 1 / rhoAx X := by
    rw [hρY]; field_simp
  have hρb8 : 1 / rhoAx X ≤ 8 / P.L2 := by
    rw [div_le_div_iff₀ hρpos hL2]; linarith
  have e1 : ‖fderiv ℝ (Aosc P) X‖ ≤ Scales.ε P * |Cu| * (8 / P.L2) := by
    refine hDA.trans ?_
    calc Scales.ε P * (|Cu| * (1 / rhoAx Y) * κ) = Scales.ε P * |Cu| * ((1 / rhoAx Y) * κ) := by ring
      _ = Scales.ε P * |Cu| * (1 / rhoAx X) := by rw [hκρ]
      _ ≤ _ := mul_le_mul_of_nonneg_left hρb8 (by positivity)
  have e2 : |Aosc P X| * ‖fderiv ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ ≤
      Scales.ε P * |Cu| * (Cχ * (4 / P.L2)) :=
    mul_le_mul hAv hDχ (norm_nonneg _) (by positivity)
  have e3 : |cutoff (rhoAx X / (P.L2 / 4))| * ‖fderiv ℝ (Aosc P) X‖ ≤ Scales.ε P * |Cu| * (8 / P.L2) := by
    calc _ ≤ 1 * ‖fderiv ℝ (Aosc P) X‖ := mul_le_mul_of_nonneg_right hcut (norm_nonneg _)
      _ = ‖fderiv ℝ (Aosc P) X‖ := one_mul _
      _ ≤ _ := e1
  calc _ ≤ Scales.ε P * |Cu| * (8 / P.L2) + Scales.ε P * |Cu| * (Cχ * (4 / P.L2)) := add_le_add e3 e2
    _ = |Cu| * (8 + 4 * Cχ) * Scales.ε P / P.L2 := by ring

theorem gσ_raw_local (P : Params) (h23 : P.L2 = P.L3) (z : E6)
    (hfar : ∀ mn : ℤ × ℤ, 1 / 16 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖) :
    (∀ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8 →
      ∃ N : Set E6, IsOpen N ∧ z ∈ N ∧ ∀ w ∈ N,
        gσ P w = 2 * Scales.ε P * green1 (baseUnit P (toE6.symm w)) +
          Tosc P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w))) ∧
    ((∀ mn : ℤ × ℤ, 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖) →
      ∃ N : Set E6, IsOpen N ∧ z ∈ N ∧ ∀ w ∈ N, gσ P w = 2 * Scales.ε P * green1 (baseUnit P (toE6.symm w))) := by
  set x0 := baseUnit P (toE6.symm z) with hx0
  let N : Set E6 := {w | ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 32}
  have hNo : IsOpen N :=
    isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hzN : z ∈ N := by simp [N, hx0]
  have hnot : ∀ w ∈ N, baseUnit P (toE6.symm w) ∉ Assembly.Potentials.rectLattice 1 1 := by
    intro w hw hl
    obtain ⟨mn, hmn⟩ := (mem_rect_iff _).1 hl
    have h1 : ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 32 := hw
    have h2 := hfar mn
    have h3 : ‖x0 - latPt mn‖ = ‖baseUnit P (toE6.symm w) - x0‖ := by rw [← hmn, norm_sub_rev]
    linarith
  have hc : ∀ (w : E6) (mn : ℤ × ℤ), w ∈ N → 3 / 8 ≤ ‖x0 - latPt mn‖ →
      cutoff (rhoAx (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) / (P.L2 / 4)) = 0 := by
    intro w mn hw hmn
    have : chiB P mn (toE6.symm w) = 0 := by
      rw [chiB_eq P h23]
      apply cutoff_of_ge
      have h1 : ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 8 := by
        have : ‖baseUnit P (toE6.symm w) - x0‖ < 1 / 32 := hw
        linarith
      have := norm_sub_norm_le (x0 - latPt mn) (x0 - baseUnit P (toE6.symm w))
      rw [show x0 - latPt mn - (x0 - baseUnit P (toE6.symm w)) = baseUnit P (toE6.symm w) - latPt mn by abel,
        norm_sub_rev x0 (baseUnit P (toE6.symm w))] at this
      linarith
    exact this
  have hraw : ∀ w ∈ N, gσ P w = 2 * Scales.ε P * green1 (baseUnit P (toE6.symm w)) +
      ∑' mn : ℤ × ℤ, Tosc P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) := fun w hw => by
    show hσ P (toE6.symm w) = _
    rw [hσ_eq_raw P _ (hnot w hw)]
    rfl
  refine ⟨fun mn0 hmn0 => ⟨N, hNo, hzN, fun w hw => ?_⟩, fun hB => ⟨N, hNo, hzN, fun w hw => ?_⟩⟩
  · rw [hraw w hw, tsum_eq_single mn0]
    intro mn hne
    have h1 : 3 / 8 ≤ ‖x0 - latPt mn‖ := by
      have := latPt_far mn0 mn hne x0
      linarith
    unfold Tosc
    rw [hc w mn hw h1, zero_mul]
  · have hz : ∀ mn : ℤ × ℤ, Tosc P (Xarr P (2 * mn.1) (2 * mn.2) (toE6.symm w)) = 0 := fun mn => by
      unfold Tosc; rw [hc w mn hw (hB mn), zero_mul]
    rw [hraw w hw]
    simp [hz]

theorem contDiffAt_Tosc (P : Params) (X : Assembly.Potentials.E3) (hX : 0 < rhoAx X) :
    ContDiffAt ℝ ∞ (Tosc P) X := by
  have hLT := P.LT_pos
  have hρ0pos : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  have hρY : 0 < rhoAx ((1 / P.LT) • X) := by
    rw [fcC_rho_smul _ (by positivity)]; positivity
  have h1 : ContDiffAt ℝ ∞ osc ((1 / P.LT) • X) := contDiffAt_osc _ hρY
  have h2 : ContDiffAt ℝ ∞ (fun X : Assembly.Potentials.E3 => osc ((1 / P.LT) • X)) X :=
    h1.comp X (contDiff_const_smul _).contDiffAt
  exact ((contDiff_chiX _ hρ0pos).contDiffAt).mul (contDiffAt_const.mul h2)

theorem sigma_sharp_R1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (z : E6) (a : Fin 6),
    (∀ mn : ℤ × ℤ, 1 / 16 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖) →
    |DIter P [a] (gσ P) z| ≤ C * (Scales.ε P / P.L2) := by
  obtain ⟨Cg, hCg0, hCg⟩ := green1_far_bound
  obtain ⟨Ct, hCt0, hCt⟩ := Tosc_grad
  refine ⟨Cg + Ct, add_nonneg hCg0 hCt0, fun P h23 z a hfar => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  obtain ⟨hA, hB⟩ := gσ_raw_local P h23 z hfar
  set G2 : E2 → ℝ := fun x => 2 * Scales.ε P * green1 x with hG2
  have hlatc : IsClosed (rectLattice 1 1 : Set E2) := FormsAuxGreen.isClosed_lat
  have hG2d : ∀ x ∈ (rectLattice 1 1 : Set E2)ᶜ, ContDiffAt ℝ ∞ G2 x := by
    obtain ⟨C0, -, -, hG, -, -⟩ := green1_spec
    intro x hx
    exact contDiffAt_const.mul (hG.contDiffAt (hlatc.isOpen_compl.mem_nhds hx))
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hx0nl : baseUnit P (toE6.symm z) ∈ (rectLattice 1 1 : Set E2)ᶜ := by
    intro hl
    obtain ⟨mn, hmn⟩ := (mem_rect_iff _).1 hl
    have := hfar mn
    rw [hmn, sub_self, norm_zero] at this
    linarith
  -- the base part
  have hbase : |fderiv ℝ G2 (baseUnit P (toE6.symm z)) (wBase P a (baseUnit P (toE6.symm z)))| ≤
      Scales.ε P * Cg * (1 / P.L2) := by
    have hd : DifferentiableAt ℝ green1 (baseUnit P (toE6.symm z)) := by
      obtain ⟨C0, -, -, hG, -, -⟩ := green1_spec
      exact (hG.contDiffAt (hlatc.isOpen_compl.mem_nhds hx0nl)).differentiableAt (by simp)
    have e : fderiv ℝ G2 (baseUnit P (toE6.symm z)) = (2 * Scales.ε P) • fderiv ℝ green1 (baseUnit P (toE6.symm z)) :=
      fderiv_const_mul hd _
    have hn : ‖fderiv ℝ G2 (baseUnit P (toE6.symm z))‖ ≤ 2 * Scales.ε P * Cg := by
      rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← norm_iteratedFDeriv_one]
      exact mul_le_mul_of_nonneg_left (hCg 1 (by norm_num) _ hfar) (by positivity)
    obtain ⟨c, hc, hcn⟩ := wBase_const P a
    have hw1 : ‖wBase P a (baseUnit P (toE6.symm z))‖ ≤ 1 / (2 * P.L2) := by rw [hc]; exact hcn
    have := (fderiv ℝ G2 (baseUnit P (toE6.symm z))).le_opNorm (wBase P a (baseUnit P (toE6.symm z)))
    rw [← Real.norm_eq_abs]
    refine this.trans ?_
    calc ‖fderiv ℝ G2 (baseUnit P (toE6.symm z))‖ * ‖wBase P a (baseUnit P (toE6.symm z))‖
        ≤ (2 * Scales.ε P * Cg) * (1 / (2 * P.L2)) := mul_le_mul hn hw1 (norm_nonneg _) (by positivity)
      _ = Scales.ε P * Cg * (1 / P.L2) := by field_simp
  have hG2full : DIter P [a] (fun w : E6 => G2 (baseUnit P (toE6.symm w))) z =
      fderiv ℝ G2 (baseUnit P (toE6.symm z)) (wBase P a (baseUnit P (toE6.symm z))) :=
    DIter_comp_intertwine P (wBase P) (contDiff_wBase P) _ hΛ0 (fun a z => fderiv_base_frame P a z)
      hlatc.isOpen_compl G2 hG2d [a] z hx0nl
  have hbase' : |fderiv ℝ G2 (baseUnit P (toE6.symm z)) (wBase P a (baseUnit P (toE6.symm z)))| ≤
      (Cg + Ct) * (Scales.ε P / P.L2) := by
    refine hbase.trans ?_
    have : Scales.ε P * Cg * (1 / P.L2) = Cg * (Scales.ε P / P.L2) := by ring
    rw [this]
    nlinarith [mul_nonneg hCt0 (div_nonneg hε hL2.le)]
  by_cases hAc : ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8
  · obtain ⟨mn0, hmn0⟩ := hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hA mn0 hmn0
    set a' : ℤ := 2 * mn0.1 with ha'
    set b' : ℤ := 2 * mn0.2 with hb'
    have hrbe : rhoAx (Xarr P a' b' (toE6.symm z)) = 2 * P.L2 * ‖baseUnit P (toE6.symm z) - latPt mn0‖ :=
      rhoB_eq P h23 mn0 (toE6.symm z)
    have hrb1 : P.L2 / 8 ≤ rhoAx (Xarr P a' b' (toE6.symm z)) := by
      rw [hrbe]; have := hfar mn0; nlinarith
    have hrb2 : rhoAx (Xarr P a' b' (toE6.symm z)) ≤ 3 * P.L2 / 4 := by
      rw [hrbe]; nlinarith
    have hρpos : 0 < rhoAx (Xarr P a' b' (toE6.symm z)) := lt_of_lt_of_le (by positivity) hrb1
    have hVo : IsOpen {w : E6 | 0 < rhoAx (Xarr P a' b' (toE6.symm w))} :=
      isOpen_lt continuous_const (Assembly.PotentialDecay.continuous_rhoAx.comp (contDiff_Xarr P a' b').continuous)
    have hW2o : IsOpen {w : E6 | baseUnit P (toE6.symm w) ∈ (rectLattice 1 1 : Set E2)ᶜ} :=
      hlatc.isOpen_compl.preimage hΛ0.continuous
    have hU : IsOpen ((N ∩ {w : E6 | 0 < rhoAx (Xarr P a' b' (toE6.symm w))}) ∩
        {w : E6 | baseUnit P (toE6.symm w) ∈ (rectLattice 1 1 : Set E2)ᶜ}) := (hNo.inter hVo).inter hW2o
    have hzU : z ∈ (N ∩ {w : E6 | 0 < rhoAx (Xarr P a' b' (toE6.symm w))}) ∩
        {w : E6 | baseUnit P (toE6.symm w) ∈ (rectLattice 1 1 : Set E2)ᶜ} := ⟨⟨hzN, hρpos⟩, hx0nl⟩
    have hgd : ∀ w ∈ (N ∩ {w : E6 | 0 < rhoAx (Xarr P a' b' (toE6.symm w))}) ∩
        {w : E6 | baseUnit P (toE6.symm w) ∈ (rectLattice 1 1 : Set E2)ᶜ},
        ContDiffAt ℝ ∞ (fun w : E6 => G2 (baseUnit P (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := G2) (f := fun w : E6 => baseUnit P (toE6.symm w)) w (hG2d _ hw.2) hΛ0.contDiffAt
    have hTd : ∀ w ∈ (N ∩ {w : E6 | 0 < rhoAx (Xarr P a' b' (toE6.symm w))}) ∩
        {w : E6 | baseUnit P (toE6.symm w) ∈ (rectLattice 1 1 : Set E2)ᶜ},
        ContDiffAt ℝ ∞ (fun w : E6 => Tosc P (Xarr P a' b' (toE6.symm w))) w := fun w hw =>
      ContDiffAt.comp (g := Tosc P) (f := fun w : E6 => Xarr P a' b' (toE6.symm w)) w
        (contDiffAt_Tosc P _ hw.1.2) (contDiff_Xarr P a' b').contDiffAt
    have hN' : ∀ w ∈ N, gσ P w = G2 (baseUnit P (toE6.symm w)) + Tosc P (Xarr P a' b' (toE6.symm w)) :=
      fun w hw => hN w hw
    have h1 : DIter P [a] (gσ P) z = DIter P [a] (fun w : E6 => G2 (baseUnit P (toE6.symm w)) +
        Tosc P (Xarr P a' b' (toE6.symm w))) z := DIter_congr_open P hNo _ _ hN' [a] z hzN
    have h2 := DIter_add P hU (fun w : E6 => G2 (baseUnit P (toE6.symm w)))
      (fun w : E6 => Tosc P (Xarr P a' b' (toE6.symm w))) hgd hTd [a] z hzU
    have h4 : DIter P [a] (fun w : E6 => Tosc P (Xarr P a' b' (toE6.symm w))) z =
        fderiv ℝ (Tosc P) (Xarr P a' b' (toE6.symm z)) (wArr P a (Xarr P a' b' (toE6.symm z))) :=
      DIter_comp_intertwine P (wArr P) (contDiff_wArr P) _ (contDiff_Xarr P a' b')
        (fun i z => fderiv_Xarr_frame P a' b' i z)
        (isOpen_lt continuous_const Assembly.PotentialDecay.continuous_rhoAx :
          IsOpen {X : Assembly.Potentials.E3 | 0 < rhoAx X}) (Tosc P)
        (fun c hc => contDiffAt_Tosc P c hc) [a] z hρpos
    rw [h1, h2, hG2full, h4]
    have hmt : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; positivity
    have h2mt : 2 * Scales.mt P * P.L2 ≤ 1 := by
      have hmtL : 2 * Scales.mt P * P.L2 = P.LT / P.L3 := by unfold Scales.mt; field_simp
      rw [hmtL, div_le_one P.L3_pos]; linarith [P.L3_ge]
    have hmtρ : 2 * Scales.mt P * rhoAx (Xarr P a' b' (toE6.symm z)) ≤ 1 := by
      have : rhoAx (Xarr P a' b' (toE6.symm z)) ≤ P.L2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)]
    have hw2 : ‖wArr P a (Xarr P a' b' (toE6.symm z))‖ ≤ 1 := wArr_norm_le P a _ hmtρ
    obtain ⟨-, hgr⟩ := hCt P _ hrb1
    have hT2 : |fderiv ℝ (Tosc P) (Xarr P a' b' (toE6.symm z)) (wArr P a (Xarr P a' b' (toE6.symm z)))| ≤
        Ct * (Scales.ε P / P.L2) := by
      have := (fderiv ℝ (Tosc P) (Xarr P a' b' (toE6.symm z))).le_opNorm (wArr P a (Xarr P a' b' (toE6.symm z)))
      rw [← Real.norm_eq_abs]
      refine this.trans ?_
      calc _ ≤ ‖fderiv ℝ (Tosc P) (Xarr P a' b' (toE6.symm z))‖ * 1 :=
            mul_le_mul_of_nonneg_left hw2 (norm_nonneg _)
        _ ≤ Ct * Scales.ε P / P.L2 := by rw [mul_one]; exact hgr
        _ = Ct * (Scales.ε P / P.L2) := by ring
    refine (abs_add_le _ _).trans ?_
    have hbase'' : |fderiv ℝ G2 (baseUnit P (toE6.symm z)) (wBase P a (baseUnit P (toE6.symm z)))| ≤
        Cg * (Scales.ε P / P.L2) := by
      refine hbase.trans (le_of_eq ?_); ring
    have := add_le_add hbase'' hT2
    refine this.trans (le_of_eq ?_); ring
  · push_neg at hAc
    obtain ⟨N, hNo, hzN, hN⟩ := hB (fun mn => by linarith [hAc mn])
    have hN' : ∀ w ∈ N, gσ P w = G2 (baseUnit P (toE6.symm w)) := fun w hw => hN w hw
    have h1 : DIter P [a] (gσ P) z = DIter P [a] (fun w : E6 => G2 (baseUnit P (toE6.symm w))) z :=
      DIter_congr_open P hNo _ _ hN' [a] z hzN
    rw [h1, hG2full]
    exact hbase'

theorem sigma_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (z : E6) (a : Fin 6) (ρ : ℝ), 0 < ρ →
    ρ ≤ P.L2 →
    (∀ a b c : ℤ, a % 2 = 0 → b % 2 = 0 → c % 2 = 0 →
      ρ ≤ Real.sqrt ((P.L2 * (toE6.symm z).y4 - P.L2 * a) ^ 2 + (P.L3 * (toE6.symm z).y5 - P.L3 * b) ^ 2 +
        (P.LT * ((toE6.symm z).y6 - c - (toE6.symm z).y2 * ((toE6.symm z).y5 - b) -
          (toE6.symm z).y3 * ((toE6.symm z).y4 - a))) ^ 2)) →
    |DIter P [a] (gσ P) z| ≤ C * sharpB P ρ := by
  obtain ⟨C2, hC20, hC2⟩ := sigma_sharp_R2
  obtain ⟨C1, hC10, hC1⟩ := sigma_sharp_R1
  refine ⟨C1 + C2, add_nonneg hC10 hC20, fun P h23 z a ρ hρ hρL hz => ?_⟩
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hL2 := P.L2_pos
  have hsb : 0 ≤ sharpB P ρ := by
    unfold sharpB; have := P.gs_pos; positivity
  by_cases hnear : ∃ mn0 : ℤ × ℤ, ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 1 / 16
  · obtain ⟨mn0, hmn0⟩ := hnear
    have hdist : ∀ j : ℤ, ρ ≤ ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
      intro j
      have h := hz (2 * mn0.1) (2 * mn0.2) (2 * j) (by omega) (by omega) (by omega)
      have e := norm_Xarr_sub P (2 * mn0.1) (2 * mn0.2) (2 * j) (toE6.symm z)
      push_cast at e
      rw [e]
      push_cast at h
      exact h
    have := hC2 P h23 z a ρ hρ hρL mn0 hmn0 hdist
    nlinarith [mul_nonneg hC10 hsb]
  · push_neg at hnear
    have := hC1 P h23 z a hnear
    have hq : Scales.ε P / P.L2 ≤ sharpB P ρ := by
      unfold sharpB
      have h1 : Scales.ε P / P.L2 ≤ Scales.ε P / ρ := div_le_div_of_nonneg_left hε hρ hρL
      have h2 : Scales.ε P / ρ ≤ (P.gs / ρ + Scales.ε P) * ρ⁻¹ := by
        rw [div_eq_mul_inv]
        apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hρ.le)
        have := P.gs_pos; have : 0 ≤ P.gs / ρ := by positivity
        linarith
      linarith
    nlinarith [mul_nonneg hC20 hsb, mul_le_mul_of_nonneg_left hq hC10]

/-- Sharp gradient of `h_F` (pointwise form of `hF_grad_sharp`). -/
theorem cfb_hF_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (F : Fam) (y : H) (a : Fin 6)
    (ρ : ℝ), 0 < ρ → ρ ≤ Scales.Lb P → (∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) →
    |efd P a (hF P F) y| ≤ C * sharpB P ρ := by
  obtain ⟨C, hC0, hC⟩ := sigma_sharp
  refine ⟨C, hC0, fun P h23 F y a ρ hρ hρLb hpl => ?_⟩
  have hρL2 : ρ ≤ P.L2 := by rwa [Lb_eq P h23] at hρLb
  have hz := hz_transport P F y ρ hpl
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 (psiE F (toE6 y)) ρ hρ hz
  have h1 : efd P a (hF P F) y = DIter P [a] (fun w : E6 => hF P F (toE6.symm w)) (toE6 y) :=
    efdIter_eq_DIter' P [a] (hF P F) y
  rw [h1, hF_chart_eq, DIter_psi P F hVo (gσ P) hVs [a] (toE6 y) hwV, abs_mul, abs_prod_psiSign, one_mul]
  have := hC P h23 (psiE F (toE6 y)) (psiPerm F a) ρ hρ hρL2 hz
  simpa using this

end SharpSigma

end EinsteinSmallDiameter.Approx.BulkTorsion
