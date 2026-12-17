import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux2b

/-!
# DJ-7 helpers, part 2: SHARP jets of the atoms (array coordinates `X`, scale `L_T`)

* `rform_jets`: `Rform P mn0 a b` has `‖D^k‖ ≤ C m̃ ε log(1/ε) L_T^{-k}` (`k ≤ 5`) at distance `≥ 3L_T/16` from the charges.
  The atoms `blkMain` (`m̃ε`, `good_main5`) and `blkTail` (`m̃ε log(1/ε)`, `goodTail5`) are re-exported WITHOUT the final
  weakening to `m̃` of `blkMain_jets_aux`/`blkTail_jets_aux`; the `Hb` atom is `Hbx_jets` with `1 + |log| ≤ 2 log(1/ε)`.
* `parQ_jets`: `parQ P q X = −2m̃ X_q · χ(X) ∂_z𝔥(X)` (the parallel part of `dσloc`) has jets `C m̃ ε L_T^{-k}`.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace OtherAux2

open Construction Nil Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion
open EinsteinSmallDiameter.Approx.GaugeExtX EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2a
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b
open EinsteinSmallDiameter.Approx.GaugeExtX.CoefAux2b.Blk
open Assembly.Potentials

/-- Sharp form of `blkMain_jets_aux`: bound `C m̃ ε` (no weakening by `ε ≤ 1`). -/
theorem blkMain_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : Fin 6) (X : E3a),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    CoefAux2b.JB P.LT (blkMain P a b) X (C * (Scales.mt P * Scales.ε P)) := by
  obtain ⟨C, hC0, hC⟩ := good_main5
  refine ⟨C, hC0, fun P h23 hgs a b X hX => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  by_cases hρ : rhoAx X ≤ P.L2 / 2
  · have hσL : P.LT + rhoAx X ≤ P.L2 := by have := P.L2_ge; linarith
    have h := hC P X _ rfl hσL hd a b
    exact jets_of_good5 hLT (by linarith : P.LT ≤ P.LT + rhoAx X) h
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

/-- Sharp form of `blkTail_jets_aux`: bound `C m̃ ε log(1/ε)`. -/
theorem blkTail_sharp : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : Fin 6) (X : E3a),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    CoefAux2b.JB P.LT (blkTail P a b) X (C * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) := by
  obtain ⟨C, hC0, hC⟩ := goodTail5
  refine ⟨C, hC0, fun P h23 hgs a b X hX => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  by_cases hρ : rhoAx X ≤ 3 * P.L2 / 4
  · have h := hC P h23 hgs X _ rfl hρ hd a b
    exact jets_of_good5 hLT (by linarith : P.LT ≤ P.LT + rhoAx X) h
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
    have hε : 0 < Scales.ε P := PotAux2a.eps_pos P h23 hgs
    have hl : 1 ≤ Real.log (1 / Scales.ε P) := PotAux2a.one_le_logeps P h23 hgs
    positivity

/-- **`Rform` has jets `C m̃ ε log(1/ε) L_T^{-k}`, `k ≤ 5`** (away from the charges). -/
theorem rform_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (mn0 : ℤ × ℤ) (a b : Fin 6) (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    CoefAux2b.JB P.LT (Rform P mn0 a b) X
      (C * (Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)))) := by
  obtain ⟨CH, hCH0, hH⟩ := Hbx_jets
  obtain ⟨CM, hCM0, hM⟩ := blkMain_sharp
  obtain ⟨CL, hCL0, hL⟩ := blkTail_sharp
  refine ⟨8 * CH + CM + CL, by positivity, fun P h23 hgs mn0 a b X hX => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hε0 : 0 < Scales.ε P := PotAux2a.eps_pos P h23 hgs
  have hL1 := PotAux2a.one_le_logeps P h23 hgs
  obtain ⟨hlog1, hlog0⟩ := PotAux2a.log_ratio_le P h23 hgs
  set ℓ := Real.log (1 / Scales.ε P) with hℓ
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hL2 := P.L2_pos
  have hM0 : 0 ≤ Scales.mt P * (Scales.ε P * ℓ) := by positivity
  have cdHbx : ContDiffAt ℝ ∞ (fun Y => Hb P (xOf P mn0 Y)) X :=
    ContDiffAt.comp (g := Hb P) (f := xOf P mn0) X (Hb_contDiffAt P _) (contDiff_xOf P mn0).contDiffAt
  have h3 : (1 + |Real.log (P.L2 / (2 * P.LT))|) ≤ 2 * ℓ := by
    rw [abs_of_nonneg hlog0]; linarith
  have JH : CoefAux2b.JB P.LT (fun Y => Hb P (xOf P mn0 Y)) X (2 * CH * (Scales.ε P * ℓ)) := by
    refine ⟨cdHbx, fun k hk => ?_⟩
    have h1 := hH P mn0 X k (by omega)
    have h2 := q_pow_le P k
    refine h1.trans ?_
    calc CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ k
        ≤ CH * Scales.ε P * (2 * ℓ) * P.LT ^ (-(k : ℤ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) h2 (by positivity) (by positivity)
      _ = 2 * CH * (Scales.ε P * ℓ) * P.LT ^ (-(k : ℤ)) := by ring
  have J1 := JH.const_mul (2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b))
  have hc : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| ≤ 4 * Scales.mt P := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have h1 := abs_evp_le 1 3 a b
    have h2 := abs_evp_le 2 4 a b
    have : |evp 1 3 a b - evp 2 4 a b| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith
  have J2 := (hM P h23 hgs a b X hX).mono hLT
    (B' := CM * (Scales.mt P * (Scales.ε P * ℓ))) (by
      have := mul_le_mul_of_nonneg_left (show Scales.ε P ≤ Scales.ε P * ℓ by nlinarith)
        (mul_nonneg hCM0 hmt.le)
      nlinarith)
  have J3 := hL P h23 hgs a b X hX
  have Jtot := (J1.add J2).add J3
  have hEq : ∀ᶠ X' in nhds X, Rform P mn0 a b X' =
      (2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)) * Hb P (xOf P mn0 X') +
        blkMain P a b X' + blkTail P a b X' := by
    refine Filter.Eventually.of_forall fun X' => ?_
    unfold Rform
    ring
  refine (Jtot.congr hEq).mono hLT ?_
  have hA : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| * (2 * CH * (Scales.ε P * ℓ)) ≤
      8 * CH * (Scales.mt P * (Scales.ε P * ℓ)) := by
    have hq : 0 ≤ 2 * CH * (Scales.ε P * ℓ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hc hq]
  nlinarith [hA]

/-! ### The parallel atom -/

/-- `−2m̃ X_q · χ(X) ∂_z𝔥(X)`: the value of `dσloc(w_k)` for `k = 1, 2` (`q = 1, 0`). -/
noncomputable def parQ (P : Params) (q : Fin 3) (X : E3p) : ℝ :=
  (-2 * Scales.mt P * X q) * (chiXf P X * gArr P 2 X)

/-- `parQ` (`q ≠ 2`) has `σ`-good jets with the sharp bound `C m̃ ε` (order 5). -/
theorem good_parQ : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : E3a) (σ : ℝ), σ = P.LT + rhoAx X → σ ≤ P.L2 →
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ q : Fin 3, q ≠ 2 →
    Good5 (parQ P q) X (C * (Scales.mt P * Scales.ε P)) σ := by
  obtain ⟨Cχ, hCχ0, hCχ⟩ := good_chi5
  obtain ⟨Cg, hCg0, hCg⟩ := good_gArr5
  refine ⟨2 * (32 * Cχ * (32 * (32 * Cg))), by positivity, fun P X σ hσ hσL hd q hq => ?_⟩
  have hLT := P.LT_pos
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < σ := by rw [hσ]; positivity
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hmt : 0 < Scales.mt P := mt_pos P
  have hρσ : rhoAx X ≤ σ := by rw [hσ]; linarith
  have hχ := (hCχ P X σ hσ0 hσL).1
  have hg := hCg P X σ hσ hd 2
  have hXq : Good5 (fun X : E3a => X q) X σ σ := Good5.coord q hσ0 ((abs_coord_le_rho X q hq).trans hρσ)
  have t1 := Good5.mul hσ0 hχ hg
  have t2 := Good5.mul hσ0 hXq t1
  have t3 := t2.const_mul (-2 * Scales.mt P)
  have e : parQ P q = fun X => (-2 * Scales.mt P) * (X q * (chiXf P X * gArr P 2 X)) := by
    funext Y; unfold parQ; ring
  rw [e]
  refine t3.mono ?_ hσ0
  have hB0 : 32 * σ * (32 * Cχ * (Cg * Scales.ε P * σ⁻¹)) = 32 * (32 * Cχ * Cg) * Scales.ε P := by
    field_simp
  rw [hB0, abs_mul, abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos hmt]
  nlinarith [mul_nonneg hmt.le (mul_nonneg hCχ0 (mul_nonneg hCg0 hε))]

/-- `parQ` as a `CoefAux2b.JB` atom: `C m̃ ε`. -/
theorem parQ_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (q : Fin 3), q ≠ 2 → ∀ (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    CoefAux2b.JB P.LT (parQ P q) X (C * (Scales.mt P * Scales.ε P)) := by
  obtain ⟨C, hC0, hC⟩ := good_parQ
  refine ⟨C, hC0, fun P h23 hgs q hq X hX => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hd : ∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖ :=
    fun j => le_trans (by linarith) (hX j)
  by_cases hρ : rhoAx X ≤ P.L2 / 2
  · have hσL : P.LT + rhoAx X ≤ P.L2 := by have := P.L2_ge; linarith
    have h := hC P X _ rfl hσL hd q hq
    exact jets_of_good5 hLT (by linarith : P.LT ≤ P.LT + rhoAx X) h
  · push_neg at hρ
    have hU : IsOpen {X' : E3a | P.L2 / 2 < rhoAx X'} := isOpen_lt continuous_const continuous_rhoAx'
    have hz : ∀ W : E3a, P.L2 / 2 < rhoAx W → parQ P q W = 0 := fun W hW => by
      have : chiXf P W = 0 := by
        unfold chiXf
        apply cutoff_of_ge
        have h4 : (0:ℝ) < P.L2 / 4 := by positivity
        rw [le_div_iff₀ h4]
        linarith
      simp only [parQ, this]
      ring
    have hev : parQ P q =ᶠ[nhds X] fun _ => (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hρ) hz
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hev, fun k hk => ?_⟩
    rw [iterFDeriv_zero_of_ev hev k, norm_zero]
    have hz : 0 ≤ P.LT ^ (-(k : ℤ)) := zpow_nonneg hLT.le _
    positivity

end OtherAux2
end DJet
end Approx
end EinsteinSmallDiameter
