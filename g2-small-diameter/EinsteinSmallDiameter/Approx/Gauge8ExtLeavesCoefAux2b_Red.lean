import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2a_Ode
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Hb
import EinsteinSmallDiameter.Approx.BetaBound14
import EinsteinSmallDiameter.Approx.BetaBound11
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Tarr
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b_Blk3

/-!
# JC2b, piece 2: `phiAB_jets` reduced to three atoms

`PhiAB = 2m̃ c₁ · Hb∘xOf + blkMain + blkTail − Σ_{i=3,4,5} e_i · dσ_i`, `dσ_i = ∂_{i−3}(Hb∘xOf) + ∂_{i−3}Tarr`.
The atoms:
* `tarr_jets` (`_Tarr`): `‖D^j Tarr‖ ≤ C ε L_T^{−j}` for `1 ≤ j ≤ 6` (and smoothness) at distance `≥ 3L_T/16` from the charges;
* `blkMain_jets`, `blkTail_jets`: `‖D^k blk‖ ≤ C m̃ L_T^{−k}` for `k ≤ 5`.
Everything else (the `Hb` part, `dσ`, the sum) is proved here.
-/

open scoped ContDiff Manifold
open Filter

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2b

open Construction Nil Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion
open CoefAux2a

/-- `f` is smooth at `X` and `‖D^k f(X)‖ ≤ B L^{-k}` for `k ≤ 5`. -/
def JB (L : ℝ) (f : E3p → ℝ) (X : E3p) (B : ℝ) : Prop :=
  ContDiffAt ℝ ∞ f X ∧ ∀ k ≤ 5, ‖iteratedFDeriv ℝ k f X‖ ≤ B * L ^ (-(k : ℤ))

theorem JB.add {L : ℝ} {f g : E3p → ℝ} {X : E3p} {B B' : ℝ} (hf : JB L f X B) (hg : JB L g X B') :
    JB L (fun X => f X + g X) X (B + B') := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  have e : (fun X => f X + g X) = f + g := rfl
  have hf' : ContDiffAt ℝ k f X := hf.1.of_le (by exact_mod_cast le_top)
  have hg' : ContDiffAt ℝ k g X := hg.1.of_le (by exact_mod_cast le_top)
  rw [e, iteratedFDeriv_add_apply hf' hg']
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  exact add_le_add (hf.2 k hk) (hg.2 k hk)

theorem JB.const_mul {L : ℝ} {f : E3p → ℝ} {X : E3p} {B : ℝ} (c : ℝ) (hf : JB L f X B) :
    JB L (fun X => c * f X) X (|c| * B) := by
  refine ⟨contDiffAt_const.mul hf.1, fun k hk => ?_⟩
  have hf' : ContDiffAt ℝ k f X := hf.1.of_le (by exact_mod_cast le_top)
  have e : (fun X => c * f X) = c • f := by funext X; simp
  rw [e, iteratedFDeriv_const_smul_apply hf', norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk) (abs_nonneg c)

theorem JB.mono {L : ℝ} (hL : 0 < L) {f : E3p → ℝ} {X : E3p} {B B' : ℝ} (hf : JB L f X B) (h : B ≤ B') :
    JB L f X B' :=
  ⟨hf.1, fun k hk => (hf.2 k hk).trans (mul_le_mul_of_nonneg_right h (by positivity))⟩

theorem iterFDeriv_congr_ev {f₁ f : E3p → ℝ} {X : E3p} (h : f₁ =ᶠ[nhds X] f) (k : ℕ) :
    iteratedFDeriv ℝ k f₁ X = iteratedFDeriv ℝ k f X := by
  have h' : f₁ =ᶠ[nhdsWithin X Set.univ] f := by rwa [nhdsWithin_univ]
  have := Filter.EventuallyEq.iteratedFDerivWithin_eq (𝕜 := ℝ) h' (by simpa using h.eq_of_nhds) k
  simpa [iteratedFDerivWithin_univ] using this

theorem JB.congr {L : ℝ} {f f₁ : E3p → ℝ} {X : E3p} {B : ℝ} (hf : JB L f X B) (h : f₁ =ᶠ[nhds X] f) :
    JB L f₁ X B :=
  ⟨hf.1.congr_of_eventuallyEq h, fun k hk => by rw [iterFDeriv_congr_ev h k]; exact hf.2 k hk⟩

/-- `∂_v f` has jets one order lower. -/
theorem JB.fderiv_apply {L : ℝ} (hL : 0 < L) {f : E3p → ℝ} {X : E3p} {B : ℝ} (v : E3p) (hv : ‖v‖ ≤ 1)
    (hf : ContDiffAt ℝ ∞ f X) (hb : ∀ k, 1 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k f X‖ ≤ B * L ^ (-(k : ℤ))) :
    JB L (fun X' => fderiv ℝ f X' v) X (B * L⁻¹) := by
  have hfd : ContDiffAt ℝ ∞ (fderiv ℝ f) X := hf.fderiv_right (m := ∞) (by simp)
  refine ⟨hfd.clm_apply contDiffAt_const, fun k hk => ?_⟩
  have h1 := iter_fderiv_apply_le f hfd v k
  refine h1.trans ?_
  have h2 := hb (k + 1) (by omega) (by omega)
  have h3 : ‖v‖ * ‖iteratedFDeriv ℝ (k + 1) f X‖ ≤ 1 * (B * L ^ (-((k + 1 : ℕ) : ℤ))) :=
    mul_le_mul hv h2 (norm_nonneg _) zero_le_one
  refine h3.trans (le_of_eq ?_)
  have hL0 : L ≠ 0 := hL.ne'
  rw [one_mul, show (-((k + 1 : ℕ) : ℤ)) = -(k : ℤ) + (-1) from by push_cast; ring, zpow_add₀ hL0, zpow_neg_one]
  ring

/-! ### Scale facts -/

theorem eps_one_add_log_le (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) ≤ 2 := by
  obtain ⟨-, h0, h2, -⟩ := eps_log_facts P h23 hgs
  have h1 := eps_mul_log_le_one P
  have hε := eps_le_one P h23 hgs
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  rw [abs_of_nonneg h0]
  nlinarith

/-- `(1 + log(L₂/2L)) / (2L₂) ≤ 1/(4L)`. -/
theorem log_div_le (P : Params) : (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ≤ 1 / (4 * P.LT) := by
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have h2 := P.L2_ge
  set u : ℝ := P.L2 / (2 * P.LT) with hu
  have hu1 : 1 ≤ u := by rw [hu, le_div_iff₀ (by positivity)]; linarith
  have hlog0 : 0 ≤ Real.log u := Real.log_nonneg hu1
  have hlog : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos (by linarith)
  rw [abs_of_nonneg hlog0]
  have e : 1 / (2 * P.L2) = 1 / (4 * P.LT * u) := by
    rw [hu]; field_simp; ring
  rw [e, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem q_le (P : Params) : 1 / (2 * P.L2) ≤ 1 / P.LT := by
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have h2 := P.L2_ge
  rw [div_le_div_iff₀ (by positivity) hLT]
  nlinarith

theorem q_pow_le (P : Params) (k : ℕ) : (1 / (2 * P.L2)) ^ k ≤ P.LT ^ (-(k : ℤ)) := by
  have hLT := P.LT_pos
  have hq0 : 0 ≤ 1 / (2 * P.L2) := by have := P.L2_pos; positivity
  rw [zpow_neg, zpow_natCast, ← one_div, ← one_div_pow]
  exact pow_le_pow_left₀ hq0 (q_le P) k

/-! ### Atoms -/

/-- **Atom T (in `Gauge8ExtLeavesCoefAux2b_Tarr.lean`, order-6 copy of `Tarr_iter_bound`).** `Tarr = χ(ρ_X/(L₂/4)) (ε arrayPot(X/L_T) − 2εγ_E)`: `‖D^jTarr‖ ≤ C ε L_T^{−j}`, `1 ≤ j ≤ 6`. Plan: Leibniz
(`norm_iteratedFDeriv_mul_le`); `χ(ρ/(L₂/4)) = χ̃(X¹/L₂, X²/L₂)`, `‖D^iχ‖ ≤ C L₂^{−i}` with `D^iχ = 0` off `L₂/4 ≤ ρ ≤ L₂/2`;
`‖D^j arrayPot(Y)‖ ≤ C (1+ρ_Y)^{−j}` (`PotAux1.array_unit_six_aux`, `Y = X/L_T`, distance `≥ 3/16` from the charges), and
`|arrayPot| ≤ C (1 + log(1+ρ_Y))` with `ε log(L₂/L_T) ≤ C` on the support of `D^iχ`, `i ≥ 1`. -/
theorem tarr_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (Tarr P) X ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ 6 → ‖iteratedFDeriv ℝ j (Tarr P) X‖ ≤ C * Scales.ε P * P.LT ^ (-(j : ℤ)) :=
  tarr_jets_aux

/-- **Atom M.** `blkMain` has jets `≤ C m̃ L_T^{−k}`, `k ≤ 5` (`2m̃ χ (∂𝔥 X)` terms, `∂𝔥 ~ (ε/L_T) ∂arrayPot`, `|X_i| ≲ L_T(1+ρ_Y)`). -/
theorem blkMain_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : Fin 6) (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    JB P.LT (blkMain P a b) X (C * Scales.mt P) := by
  obtain ⟨C, hC0, hC⟩ := Blk.blkMain_jets_aux
  exact ⟨C, hC0, fun P h23 hgs a b X hX => hC P h23 hgs a b X hX⟩

/-- **Atom L.** `blkTail` has jets `≤ C m̃ L_T^{−k}`, `k ≤ 5` (supported in `L₂/4 ≤ ρ_X ≤ L₂/2`; `hCh`, `aInt` decay like
`e^{−πρ/L_T}`, the `bbX χ' X_i` terms are `~ m̃ ε (1 + log(L₂/L_T))`; needs the order-5 `Ipr` calculus for `aInt`). -/
theorem blkTail_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : Fin 6) (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    JB P.LT (blkTail P a b) X (C * Scales.mt P) := by
  obtain ⟨C, hC0, hC⟩ := Blk.blkTail_jets_aux
  exact ⟨C, hC0, fun P h23 hgs a b X hX => hC P h23 hgs a b X hX⟩

/-! ### The reduction -/

theorem fderiv_sigLoc (P : Params) (mn0 : ℤ × ℤ) (X : E3p) (hnc : (1 / P.LT) • X ∉ Assembly.Potentials.charges)
    (v : E3p) :
    fderiv ℝ (sigLoc P mn0) X v =
      fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X v + fderiv ℝ (Tarr P) X v := by
  have h1 : DifferentiableAt ℝ (fun Y => Hb P (xOf P mn0 Y)) X :=
    ((ContDiffAt.comp (g := Hb P) (f := xOf P mn0) X (Hb_contDiffAt P _)
      (contDiff_xOf P mn0).contDiffAt).differentiableAt (by simp))
  have h2 : DifferentiableAt ℝ (Tarr P) X := (contDiffAt_Tarr P X hnc).differentiableAt (by simp)
  have e : sigLoc P mn0 = fun Y => Hb P (xOf P mn0 Y) + Tarr P Y := rfl
  rw [e, fderiv_fun_add h1 h2]
  rfl

theorem phiAB_jets_aux : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (mn0 : ℤ × ℤ) (a b : Fin 6) (X : E3p),
    (∀ c : ℤ, 3 * P.LT / 16 ≤ ‖X - ((2 * c : ℝ) * P.LT) • Assembly.Potentials.ez‖) →
    ContDiffAt ℝ ∞ (PhiAB P mn0 a b) X ∧
    ∀ k ≤ 5, ‖iteratedFDeriv ℝ k (PhiAB P mn0 a b) X‖ ≤ C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  obtain ⟨CH, hCH0, hH⟩ := Hbx_jets
  obtain ⟨CT, hCT0, hT⟩ := tarr_jets
  obtain ⟨CM, hCM0, hM⟩ := blkMain_jets
  obtain ⟨CL, hCL0, hL⟩ := blkTail_jets
  refine ⟨11 * CH + CM + CL + 6 * CT, by positivity, fun P h23 hgs mn0 a b X hX => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hmt := mt_pos P
  have hε0 : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hnc : (1 / P.LT) • X ∉ Assembly.Potentials.charges :=
    notCharge_of_pos P X (fun j => lt_of_lt_of_le (by positivity) (hX j))
  have hnc_ev : ∀ᶠ X' in nhds X, (1 / P.LT) • X' ∉ Assembly.Potentials.charges := by
    have : IsOpen {X' : E3p | (1 / P.LT) • X' ∉ Assembly.Potentials.charges} :=
      (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage (continuous_const_smul (1 / P.LT))
    exact this.mem_nhds hnc
  have hεL := eps_LT_le_mt P hgs
  have hε1 := eps_one_add_log_le P h23 hgs
  have cdHbx : ContDiffAt ℝ ∞ (fun Y => Hb P (xOf P mn0 Y)) X :=
    ContDiffAt.comp (g := Hb P) (f := xOf P mn0) X (Hb_contDiffAt P _) (contDiff_xOf P mn0).contDiffAt
  -- the `Hb` part
  have JH : JB P.LT (fun Y => Hb P (xOf P mn0 Y)) X (2 * CH) := by
    refine ⟨cdHbx, fun k hk => ?_⟩
    have h1 := hH P mn0 X k (by omega)
    have h2 := q_pow_le P k
    refine h1.trans ?_
    have : CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ k =
        CH * (Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|)) * (1 / (2 * P.L2)) ^ k := by ring
    rw [this]
    calc _ ≤ CH * 2 * P.LT ^ (-(k : ℤ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hε1 hCH0) h2 (by positivity) (by positivity)
      _ = 2 * CH * P.LT ^ (-(k : ℤ)) := by ring
  have hbH : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ‖iteratedFDeriv ℝ k (fun Y => Hb P (xOf P mn0 Y)) X‖ ≤ (CH * Scales.ε P / 4) * P.LT ^ (-(k : ℤ)) := by
    intro k hk1 hk6
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have h1 := hH P mn0 X (m + 1) hk6
    have h2 := q_pow_le P m
    have h3 := log_div_le P
    refine h1.trans ?_
    have hq0 : 0 ≤ 1 / (2 * P.L2) := by have := P.L2_pos; positivity
    have e1 : CH * Scales.ε P * (1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2)) ^ (m + 1) =
        CH * Scales.ε P * (((1 + |Real.log (P.L2 / (2 * P.LT))|) * (1 / (2 * P.L2))) * (1 / (2 * P.L2)) ^ m) := by
      ring
    rw [e1]
    have e2 : (CH * Scales.ε P / 4) * P.LT ^ (-((m + 1 : ℕ) : ℤ)) =
        CH * Scales.ε P * ((1 / (4 * P.LT)) * P.LT ^ (-(m : ℤ))) := by
      rw [show (-((m + 1 : ℕ) : ℤ)) = -(m : ℤ) + (-1) from by push_cast; ring, zpow_add₀ hLT.ne', zpow_neg_one]
      field_simp
    rw [e2]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (by positivity) (by positivity))
      (mul_nonneg hCH0 hε0)
  have hεL' : Scales.ε P * P.LT⁻¹ ≤ 2 * Scales.mt P := by simpa [div_eq_mul_inv] using hεL
  have JdH : ∀ v : E3p, ‖v‖ ≤ 1 →
      JB P.LT (fun X' => fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X' v) X (CH * Scales.mt P) := by
    intro v hv
    refine (JB.fderiv_apply hLT v hv cdHbx hbH).mono hLT ?_
    have : CH * Scales.ε P / 4 * P.LT⁻¹ = (CH / 4) * (Scales.ε P * P.LT⁻¹) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hεL' (by positivity : (0:ℝ) ≤ CH / 4)]
  obtain ⟨hTc, hTb⟩ := hT P h23 hgs X hX
  have JdT : ∀ v : E3p, ‖v‖ ≤ 1 →
      JB P.LT (fun X' => fderiv ℝ (Tarr P) X' v) X (2 * CT * Scales.mt P) := by
    intro v hv
    refine (JB.fderiv_apply hLT v hv hTc (B := CT * Scales.ε P) hTb).mono hLT ?_
    have : CT * Scales.ε P * P.LT⁻¹ = CT * (Scales.ε P * P.LT⁻¹) := by ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hεL' hCT0]
  have hsingle : ∀ i : Fin 3, ‖(EuclideanSpace.single i (1:ℝ) : E3p)‖ ≤ 1 := fun i => by simp
  have Jd : ∀ i : Fin 3, JB P.LT (fun X' => fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X' (EuclideanSpace.single i (1:ℝ)) +
      fderiv ℝ (Tarr P) X' (EuclideanSpace.single i (1:ℝ))) X ((CH + 2 * CT) * Scales.mt P) := by
    intro i
    refine ((JdH _ (hsingle i)).add (JdT _ (hsingle i))).mono hLT (by nlinarith)
  have J1 := JH.const_mul (2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b))
  have J23 := (hM P h23 hgs a b X hX).add (hL P h23 hgs a b X hX)
  have J4a := (Jd 0).const_mul (evp 4 5 a b)
  have J4b := (Jd 1).const_mul (evp 5 3 a b)
  have J4c := (Jd 2).const_mul (evp 3 4 a b)
  have J4 := ((J4a.add J4b).add J4c).const_mul (-1)
  have Jtot := (J1.add J23).add J4
  have hEq : ∀ᶠ X' in nhds X, PhiAB P mn0 a b X' =
      (2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)) * Hb P (xOf P mn0 X') +
        (blkMain P a b X' + blkTail P a b X') +
      (-1) * (evp 4 5 a b * (fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X' (EuclideanSpace.single (0 : Fin 3) (1:ℝ)) +
          fderiv ℝ (Tarr P) X' (EuclideanSpace.single (0 : Fin 3) (1:ℝ))) +
        evp 5 3 a b * (fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X' (EuclideanSpace.single (1 : Fin 3) (1:ℝ)) +
          fderiv ℝ (Tarr P) X' (EuclideanSpace.single (1 : Fin 3) (1:ℝ))) +
        evp 3 4 a b * (fderiv ℝ (fun Y => Hb P (xOf P mn0 Y)) X' (EuclideanSpace.single (2 : Fin 3) (1:ℝ)) +
          fderiv ℝ (Tarr P) X' (EuclideanSpace.single (2 : Fin 3) (1:ℝ)))) := by
    refine hnc_ev.mono fun X' hX' => ?_
    have w3 : wArr P 3 X' = EuclideanSpace.single (0 : Fin 3) (1:ℝ) := rfl
    have w4 : wArr P 4 X' = EuclideanSpace.single (1 : Fin 3) (1:ℝ) := rfl
    have w5 : wArr P 5 X' = EuclideanSpace.single (2 : Fin 3) (1:ℝ) := rfl
    unfold PhiAB Rform dsig
    rw [w3, w4, w5, fderiv_sigLoc P mn0 X' hX', fderiv_sigLoc P mn0 X' hX', fderiv_sigLoc P mn0 X' hX']
    ring
  have hc : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| ≤ 4 * Scales.mt P := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have h1 := abs_evp_le 1 3 a b
    have h2 := abs_evp_le 2 4 a b
    have : |evp 1 3 a b - evp 2 4 a b| ≤ 2 := (abs_sub _ _).trans (by linarith)
    nlinarith
  have hB3 : 0 ≤ (CH + 2 * CT) * Scales.mt P := by positivity
  have he : ∀ c d : Fin 6, |evp 4 5 c d| * ((CH + 2 * CT) * Scales.mt P) ≤ (CH + 2 * CT) * Scales.mt P := fun c d =>
    mul_le_of_le_one_left hB3 (abs_evp_le _ _ _ _)
  refine (Jtot.congr hEq).mono hLT ?_
  have hA : |2 * Scales.mt P * (evp 1 3 a b - evp 2 4 a b)| * (2 * CH) ≤ 8 * CH * Scales.mt P := by
    nlinarith [mul_le_mul_of_nonneg_right hc (by positivity : (0:ℝ) ≤ 2 * CH)]
  have e1 := mul_le_of_le_one_left hB3 (abs_evp_le 4 5 a b)
  have e2 := mul_le_of_le_one_left hB3 (abs_evp_le 5 3 a b)
  have e3 := mul_le_of_le_one_left hB3 (abs_evp_le 3 4 a b)
  simp only [abs_neg, abs_one, one_mul]
  nlinarith [hA, e1, e2, e3]

end CoefAux2b
end GaugeExtX
end Approx
end EinsteinSmallDiameter
