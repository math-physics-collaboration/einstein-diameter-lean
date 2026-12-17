import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1c
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPot

/-!
# Own-family coefficient: jets of the atoms and of `Qown`, and the jets of `ownCoef ∘ Ψ̂`

Atoms (all functions of `X`, class `JetOK L_T`): `Hb(Bm X)` (`≤ C`), `D Hb(Bm X)(w_k)` and `∂_c 𝔥̂(X)` (`≤ C m̃`),
the frame components `wArr_k(X)_c` (`≤ 1`). Inputs: `greenR1_Ssum_six`, `arrayPot_regular`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux1d

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1b
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux1c

theorem norm_iter_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ) (U : Set E)
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) (v : E) {y : E} (hy : y ∈ U) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun z => fderiv ℝ F z v) y‖ ≤ ‖v‖ * ‖iteratedFDeriv ℝ (k + 1) F y‖ := by
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ F) y :=
    (hF.fderiv_of_isOpen hU (m := ∞) le_rfl).contDiffAt (hU.mem_nhds hy)
  have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := k) (N := ∞) hd (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  exact h

theorem contDiff_Hb (P : Params) : ContDiff ℝ ∞ (Hb P) := contDiff_iff_contDiffAt.2 (Hb_contDiffAt P)

theorem Ssum_one_of_small (x : Assembly.Potentials.E2) (hx : ‖x‖ < 1 / 8) : Ssum x = 1 := by
  have hl : latPt ((0 : ℤ), (0 : ℤ)) = 0 := by ext i; fin_cases i <;> simp [latPt]
  rw [Ssum_single (0, 0) x (by rw [hl, sub_zero]; linarith), hl, sub_zero]
  simp only [cutN, norm_smul, Real.norm_eq_abs]
  exact cutoff_of_le (by norm_num; linarith)

/-- `Hb` on the ball `|x| < 1/8` around the lattice point `0`: `|Hb| ≤ C`, `|D^k Hb| ≤ C ε` (`1 ≤ k ≤ 6`). -/
theorem Hb_ball : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ x : Assembly.Potentials.E2, ‖x‖ < 1 / 8 →
    |Hb P x| ≤ C ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k (Hb P) x‖ ≤ C * Scales.ε P := by
  obtain ⟨Cg, hCg0, hCg⟩ := greenR1_Ssum_six
  refine ⟨2 * Cg + 1, by positivity, fun P h23 hgs x hx => ?_⟩
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hε1 := eps_le_one P h23 hgs
  obtain ⟨hf1, hf2, hf3, -⟩ := eps_log_facts P h23 hgs
  set ℓ := Real.log (P.L2 / (2 * P.LT)) with hℓ
  have hεℓ : Scales.ε P * ℓ ≤ 1 / 2 := by
    have := eps_mul_log_le_one P
    nlinarith [mul_le_mul_of_nonneg_left hf3 hε0.le]
  have hxb : x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 8) := by simpa using hx
  have hev : Hb P =ᶠ[nhds x] fun x' => 2 * Scales.ε P * (greenR1 x' - ℓ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hxb] with x' hx'
    have hx'' : ‖x'‖ < 1 / 8 := by simpa using hx'
    simp only [Hb, Ssum_one_of_small x' hx'', mul_one]
    rfl
  constructor
  · rw [hev.eq_of_nhds]
    have h0 := (hCg 0 (by norm_num) x).1
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Scales.ε P)]
    have h1 : |greenR1 x - ℓ| ≤ Cg + ℓ := (abs_sub _ _).trans (by rw [abs_of_nonneg hf2]; linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Scales.ε P)]
  · intro k hk1 hk6
    rw [(hev.iteratedFDeriv ℝ k).self_of_nhds]
    have hg : ContDiffAt ℝ k greenR1 x := (contDiffAt_greenR1 x).of_le (by exact_mod_cast le_top)
    have hc : ContDiffAt ℝ k (fun _ : Assembly.Potentials.E2 => ℓ) x := contDiffAt_const
    have hd : ContDiffAt ℝ k (greenR1 - fun _ : Assembly.Potentials.E2 => ℓ) x := hg.sub hc
    have e : (fun x' => 2 * Scales.ε P * (greenR1 x' - ℓ)) =
        (2 * Scales.ε P) • (greenR1 - fun _ : Assembly.Potentials.E2 => ℓ) := by
      funext x'; simp [smul_eq_mul]
    rw [e, iteratedFDeriv_const_smul_apply hd, iteratedFDeriv_sub_apply hg hc,
      iteratedFDeriv_const_of_ne (by omega)]
    simp only [Pi.zero_apply, sub_zero]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Scales.ε P)]
    have := (hCg k hk6 x).1
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * Scales.ε P)]

theorem norm_Bm_le' (P : Params) : ‖Bm P‖ ≤ 1 / (8 * P.LT) := by
  have hT := P.LT_pos
  refine (norm_Bm_le P).trans ?_
  have h := P.L2_ge
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem norm_Bm_le_inv (P : Params) : ‖Bm P‖ ≤ P.LT⁻¹ := by
  have hT := P.LT_pos
  refine (norm_Bm_le' P).trans ?_
  rw [one_div]
  exact inv_anti₀ hT (by linarith)

theorem Bm_ball (P : Params) : ∀ x ∈ Metric.ball (0 : E3a) (3 * P.LT / 8),
    Bm P x ∈ Metric.ball (0 : Assembly.Potentials.E2) (1 / 8) := by
  intro x hx
  have hT := P.LT_pos
  rw [mem_ball_zero_iff] at hx ⊢
  calc ‖Bm P x‖ ≤ ‖Bm P‖ * ‖x‖ := (Bm P).le_opNorm x
    _ ≤ 1 / (8 * P.LT) * (3 * P.LT / 8) :=
        mul_le_mul (norm_Bm_le' P) hx.le (norm_nonneg _) (by positivity)
    _ < 1 / 8 := by
        have : 1 / (8 * P.LT) * (3 * P.LT / 8) = 3 / 64 := by field_simp; norm_num
        rw [this]; norm_num

theorem zpow_neg_nat (L : ℝ) (k : ℕ) : L ^ (-(k : ℤ)) = (L⁻¹) ^ k := by
  rw [zpow_neg, zpow_natCast, inv_pow]

theorem hb_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → JetOK P.LT C (fun X => Hb P (Bm P X)) := by
  obtain ⟨C, hC0, hC⟩ := Hb_ball
  refine ⟨C, hC0, fun P h23 hgs => ?_⟩
  have hLT := P.LT_pos
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hε1 := eps_le_one P h23 hgs
  refine JetOK.comp_clm hLT (Hb P) (Metric.ball 0 (1 / 8)) Metric.isOpen_ball (contDiff_Hb P).contDiffOn (Bm P)
    (Bm_ball P) C ?_
  intro k hk x hx
  have hn : ‖Bm P x‖ < 1 / 8 := by simpa using Bm_ball P x (mem_ball_of_le hLT hx)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one, Nat.cast_zero, neg_zero, zpow_zero]
    rw [Real.norm_eq_abs]
    exact (hC P h23 hgs _ hn).1
  · have h1 := (hC P h23 hgs _ hn).2 k hk0 (by omega)
    have h2 : ‖Bm P‖ ^ k ≤ P.LT ^ (-(k : ℤ)) := by
      rw [zpow_neg_nat]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Bm_le_inv P) k
    calc ‖iteratedFDeriv ℝ k (Hb P) (Bm P x)‖ * ‖Bm P‖ ^ k ≤ (C * Scales.ε P) * P.LT ^ (-(k : ℤ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ C * P.LT ^ (-(k : ℤ)) := by
          have : 0 ≤ C * P.LT ^ (-(k : ℤ)) := by positivity
          nlinarith

theorem ds_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ k : Fin 6,
    JetOK P.LT (C * Scales.mt P) (fun X => fderiv ℝ (Hb P) (Bm P X) (wBase P k (Bm P X))) := by
  obtain ⟨C, hC0, hC⟩ := Hb_ball
  refine ⟨C, hC0, fun P h23 hgs k => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hL2 := P.L2_pos
  obtain ⟨c, hc, hcn⟩ := wBase_const P k
  have e : (fun X => fderiv ℝ (Hb P) (Bm P X) (wBase P k (Bm P X))) =
      fun X => (fun y => fderiv ℝ (Hb P) y c) (Bm P X) := by rw [hc]
  rw [e]
  have hεm : Scales.ε P * (1 / (2 * P.L2)) ≤ Scales.mt P := by
    have h1 := eps_LT_le_mt P hgs
    have h2 : Scales.ε P / P.L2 ≤ Scales.ε P / P.LT :=
      div_le_div_of_nonneg_left hε0.le hLT (by linarith [P.L2_ge])
    have : Scales.ε P * (1 / (2 * P.L2)) = Scales.ε P / P.L2 / 2 := by field_simp
    rw [this]; linarith
  have hF : ContDiff ℝ ∞ (fun y => fderiv ℝ (Hb P) y c) :=
    ((contDiff_Hb P).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
  refine JetOK.comp_clm hLT _ (Metric.ball 0 (1 / 8)) Metric.isOpen_ball hF.contDiffOn (Bm P) (Bm_ball P)
    (C * Scales.mt P) ?_
  intro k' hk' x hx
  have hn : ‖Bm P x‖ < 1 / 8 := by simpa using Bm_ball P x (mem_ball_of_le hLT hx)
  have h0 := norm_iter_fderiv_apply (Hb P) (Metric.ball 0 (1 / 8)) Metric.isOpen_ball (contDiff_Hb P).contDiffOn c
    (Bm_ball P x (mem_ball_of_le hLT hx)) k'
  have h1 := (hC P h23 hgs _ hn).2 (k' + 1) (by omega) (by omega)
  have h2 : ‖Bm P‖ ^ k' ≤ P.LT ^ (-(k' : ℤ)) := by
    rw [zpow_neg_nat]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Bm_le_inv P) k'
  have h3 : ‖c‖ * ‖iteratedFDeriv ℝ (k' + 1) (Hb P) (Bm P x)‖ ≤ (1 / (2 * P.L2)) * (C * Scales.ε P) :=
    mul_le_mul hcn h1 (norm_nonneg _) (by positivity)
  calc ‖iteratedFDeriv ℝ k' (fun y => fderiv ℝ (Hb P) y c) (Bm P x)‖ * ‖Bm P‖ ^ k'
      ≤ ((1 / (2 * P.L2)) * (C * Scales.ε P)) * P.LT ^ (-(k' : ℤ)) :=
        mul_le_mul (h0.trans h3) h2 (by positivity) (by positivity)
    _ ≤ (C * Scales.mt P) * P.LT ^ (-(k' : ℤ)) := by
        have : (1 / (2 * P.L2)) * (C * Scales.ε P) ≤ C * Scales.mt P := by
          have := mul_le_mul_of_nonneg_left hεm hC0
          nlinarith
        exact mul_le_mul_of_nonneg_right this (by positivity)

theorem fderiv_hreg_apply (P : Params) {X : E3a} (hX : ‖X‖ < P.LT) (e : E3a) :
    fderiv ℝ (hreg P) X e = Scales.ε P / P.LT *
      fderiv ℝ (fun Y : E3a => Assembly.Potentials.arrayPot Y + 2 / ‖Y‖) ((1 / P.LT) • X) e := by
  obtain ⟨C, hC, -⟩ := Assembly.Potentials.arrayPot_regular
  have hT := P.LT_pos
  have hmem : (1 / P.LT) • X ∈ Metric.ball (0 : E3a) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [one_div, inv_mul_lt_iff₀ hT]; linarith
  have hRd : DifferentiableAt ℝ (fun Y : E3a => Assembly.Potentials.arrayPot Y + 2 / ‖Y‖) ((1 / P.LT) • X) :=
    (hC.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
  let M : E3a →L[ℝ] E3a := (1 / P.LT) • ContinuousLinearMap.id ℝ E3a
  have h1 : HasFDerivAt (fun Y : E3a => (fun Y : E3a => Assembly.Potentials.arrayPot Y + 2 / ‖Y‖) ((1 / P.LT) • Y))
      ((fderiv ℝ (fun Y : E3a => Assembly.Potentials.arrayPot Y + 2 / ‖Y‖) ((1 / P.LT) • X)).comp M) X :=
    hRd.hasFDerivAt.comp X (M.hasFDerivAt (x := X))
  have h2 := h1.const_mul (Scales.ε P)
  have e1 : hreg P = fun X => Scales.ε P * (Assembly.Potentials.arrayPot ((1 / P.LT) • X) + 2 / ‖(1 / P.LT) • X‖) :=
    funext (hreg_eq P)
  rw [e1, h2.fderiv]
  simp [M]
  field_simp

theorem gR_jet : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ c : Fin 3,
    JetOK P.LT (C * Scales.mt P) (fun X => fderiv ℝ (hreg P) X (EuclideanSpace.single c (1 : ℝ))) := by
  obtain ⟨CR, hR, hRb⟩ := Assembly.Potentials.arrayPot_regular
  refine ⟨2 * |CR|, by positivity, fun P h23 hgs c => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |CR| := ⟨_, rfl⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hεm := eps_LT_le_mt P hgs
  set R : E3a → ℝ := fun Y => Assembly.Potentials.arrayPot Y + 2 / ‖Y‖ with hRdef
  have hR' : ContDiffOn ℝ ∞ R (Metric.ball 0 1) := hR.of_le (by exact_mod_cast le_top)
  set e : E3a := EuclideanSpace.single c (1 : ℝ) with hedef
  have he : ‖e‖ = 1 := by simp [hedef]
  let M : E3a →L[ℝ] E3a := (1 / P.LT) • ContinuousLinearMap.id ℝ E3a
  have hM : ‖M‖ ≤ P.LT⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hLT]
  have hMx : ∀ x ∈ Metric.ball (0 : E3a) (3 * P.LT / 8), M x ∈ Metric.ball (0 : E3a) 1 := by
    intro x hx
    rw [mem_ball_zero_iff] at hx ⊢
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / P.LT)]
    rw [one_div, inv_mul_lt_iff₀ hLT]; linarith
  have hin : JetOK P.LT A (fun X => (fun y => fderiv ℝ R y e) (M X)) := by
    have hF : ContDiffOn ℝ ∞ (fun y => fderiv ℝ R y e) (Metric.ball 0 1) :=
      (hR'.fderiv_of_isOpen Metric.isOpen_ball (m := ∞) le_rfl).clm_apply contDiffOn_const
    refine JetOK.comp_clm hLT _ (Metric.ball 0 1) Metric.isOpen_ball hF M hMx A ?_
    intro k hk x hx
    have hy := hMx x (mem_ball_of_le hLT hx)
    have h0 := norm_iter_fderiv_apply R (Metric.ball 0 1) Metric.isOpen_ball hR' e hy k
    have h1 := hRb (k + 1) (by omega) _ hy
    have h2 : ‖M‖ ^ k ≤ P.LT ^ (-(k : ℤ)) := by
      rw [zpow_neg_nat]; exact pow_le_pow_left₀ (norm_nonneg _) hM k
    have hfin : ‖iteratedFDeriv ℝ k (fun y => fderiv ℝ R y e) (M x)‖ ≤ A := by
      rw [he, one_mul] at h0
      exact h0.trans (h1.trans ((le_abs_self CR).trans hA.ge))
    exact mul_le_mul hfin h2 (by positivity) (by rw [hA]; exact abs_nonneg _)
  have h2 : JetOK P.LT (|Scales.ε P / P.LT| * A)
      (fun X => Scales.ε P / P.LT * (fun y => fderiv ℝ R y e) (M X)) :=
    JetOK.const_mul (Scales.ε P / P.LT) hLT hin
  have hB : |Scales.ε P / P.LT| * A ≤ 2 * |CR| * Scales.mt P := by
    rw [abs_of_pos (div_pos hε0 hLT), hA]
    nlinarith [abs_nonneg CR]
  have h3 := JetOK.mono hLT h2 hB
  refine JetOK.congr hLT ?_ h3
  intro X hX
  have hX' : ‖X‖ < P.LT := by
    rw [mem_ball_zero_iff] at hX; linarith
  rw [fderiv_hreg_apply P hX' e]
  first | rfl | simp [M]

/-- `|(1/L)‖`: coordinate functions of `wArr`. -/
theorem norm_proj_le (c : Fin 3) : ‖(EuclideanSpace.proj c : E3a →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
  rw [one_mul, Real.norm_eq_abs]
  exact abs_coord_le_norm x c

theorem wc_jet (P : Params) (h23 : P.L2 = P.L3) (k : Fin 6) (c : Fin 3) :
    JetOK P.LT 1 (fun X => wArr P k X c) := by
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hmL := mt_LT_le' P h23
  obtain ⟨Lw, c0, hc, hLn⟩ := wArr_affine P k
  set ℓ : E3a →L[ℝ] ℝ := (EuclideanSpace.proj c).comp Lw with hℓ
  have e : (fun X => wArr P k X c) = fun X => ℓ X + c0 c := by
    funext X; rw [hc]; simp [ℓ]
  rw [e]
  have hℓn : ‖ℓ‖ ≤ 2 * Scales.mt P := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖(EuclideanSpace.proj c : E3a →L[ℝ] ℝ)‖ * ‖Lw‖ ≤ 1 * (2 * Scales.mt P) :=
          mul_le_mul (norm_proj_le c) hLn (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine ⟨((ℓ.contDiff).add contDiff_const).contDiffOn, fun k' hk' x hx => ?_⟩
  rcases Nat.lt_or_ge k' 2 with hlt | hge
  · interval_cases k'
    · have h1 : ‖wArr P k x‖ ≤ 1 := by
        refine wArr_norm_le P k x ?_
        have h2 : Assembly.Potentials.rhoAx x ≤ 9 * P.LT / 32 := (rhoAx_le_norm x).trans hx
        have h3 : 0 ≤ Assembly.Potentials.rhoAx x := Real.sqrt_nonneg _
        nlinarith
      have hval : ℓ x + c0 c = wArr P k x c := by rw [hc]; simp [ℓ]
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one]
      rw [hval, Real.norm_eq_abs]
      exact (abs_coord_le_norm _ c).trans h1
    · have h1 := (aff_iter ℓ (c0 c) x).1
      refine h1.trans ?_
      have : P.LT ^ (-((1 : ℕ) : ℤ)) = P.LT⁻¹ := by simp
      rw [this, one_mul]
      calc ‖ℓ‖ ≤ 2 * Scales.mt P := hℓn
        _ ≤ P.LT⁻¹ := by
            rw [← one_div, le_div_iff₀ hLT]; nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, k' = j + 2 := ⟨k' - 2, by omega⟩
    rw [(aff_iter ℓ (c0 c) x).2 j]
    simp only [norm_zero]
    positivity

end CoefAux1d
end GaugeExtX
end Approx
end EinsteinSmallDiameter
