import EinsteinSmallDiameter.Approx.BetaBound13
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux6
import EinsteinSmallDiameter.Approx.BulkTorsionFrame
import EinsteinSmallDiameter.Approx.CFBound

/-!
# Near-plane companion of `bt_beta_bound`, part B: the family terms

`term_own_bound`: the `Rc` term of the family of the nearest plane, at the transported point.
`term_far_bound`: the `Rc` terms of the other three families (distance `≥ L_T/64` from their planes: `rcBound_proved`, order `0`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials

/-- The `Rc` term of the family of the nearest plane `p₀` (`r₀ = r_{p₀}(y) < L_T/32`). -/
theorem term_own_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (p0 : PlaneIdx) (y : H) (ρ : ℝ), 0 < ρ →
    (∀ p : PlaneIdx, p.F = p0.F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) →
    rPlane P.L2 P.L3 P.LT p0 y < P.LT / 32 → ∀ i j : Fin 6,
    |Rc P i j (psiE p0.F (toE6 y))| ≤ C * (P.gs / (rPlane P.L2 P.L3 P.LT p0 y) ^ 2 + Scales.mt P) := by
  obtain ⟨C, hC0, hC⟩ := Rc_own_near
  refine ⟨C, hC0, fun P h23 hgs p0 y ρ hρ hpl hr0 i j => ?_⟩
  have hLT := P.LT_pos
  have hr0pos : 0 < rPlane P.L2 P.L3 P.LT p0 y := lt_of_lt_of_le hρ (hpl p0 rfl)
  set w : E6 := toE6 y with hw
  have hys : toE6.symm w = y := by simp [hw]
  have hrw : rPlane P.L2 P.L3 P.LT p0 (toE6.symm w) = Real.sqrt (nu2P P p0 w) := rPlane_eqP P p0 w
  have hnu : nu2P P p0 w < (3 * P.LT / 8) ^ 2 := by
    rw [← tube_iffP P p0 w (by positivity), hys]; linarith
  have hsmall := baseUnit_smallP P h23 p0 w hnu
  set z : E6 := psiE p0.F w with hz
  have hhz := hz_transport P p0.F y ρ hpl
  have hdist : ∀ j : ℤ, 0 < ‖Xarr P (2 * (mnP p0).1) (2 * (mnP p0).2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖ := by
    intro j
    have h := hhz (2 * (mnP p0).1) (2 * (mnP p0).2) (2 * j) (by omega) (by omega) (by omega)
    have e := norm_Xarr_sub P (2 * (mnP p0).1) (2 * (mnP p0).2) (2 * j) (toE6.symm z)
    push_cast at e h
    rw [e]
    exact lt_of_lt_of_le hρ h
  have hXr : ‖Xarr P (2 * (mnP p0).1) (2 * (mnP p0).2) (toE6.symm z) - ((2 * (jP p0 : ℤ) : ℝ) * P.LT) • ez‖ =
      rPlane P.L2 P.L3 P.LT p0 y := by
    have h1 := norm_Y_eq P p0 w
    have hsh : shiftP P p0 = ((2 * (jP p0 : ℤ) : ℝ) * P.LT) • ez := by
      unfold shiftP; rw [jP_c p0]; push_cast; congr 1; ring
    rw [hsh] at h1
    rw [h1, ← hrw, hys]
  exact hC P h23 hgs z (mnP p0) (jP p0) _ hr0pos hr0 (lt_of_lt_of_le hsmall (by norm_num)) hXr hdist i j

/-- The `Rc` term of a family whose planes are at distance `≥ L_T/64` from `y`. -/
theorem term_far_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (F : Fam) (y : H), (∀ p : PlaneIdx, p.F = F → P.LT / 64 ≤ rPlane P.L2 P.L3 P.LT p y) → ∀ i j : Fin 6,
    |Rc P i j (psiE F (toE6 y))| ≤ C * Scales.mt P := by
  obtain ⟨C, hC0, hC⟩ := rcBound_proved
  refine ⟨C, hC0, fun P h23 hgs F y hpl i j => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hLb := lb_ge_LT P
  obtain ⟨V, -, -, -, hb⟩ := hC P h23 hgs (psiE F (toE6 y)) [] (by simp) (P.LT / 64) le_rfl (by linarith)
    (hz_transport P F y (P.LT / 64) hpl) i j
  simp only [DIter, List.length_nil, pow_zero, mul_one] at hb
  refine hb.trans ?_
  have := eps_mul_log_le_one P
  have h1 : Scales.mt P * (Scales.ε P * Real.log (1 / Scales.ε P)) ≤ Scales.mt P * 1 :=
    mul_le_mul_of_nonneg_left this hmt.le
  nlinarith [mul_le_mul_of_nonneg_left h1 hC0]

theorem eps_le_one (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.ε P ≤ 1 := by
  have hLT := P.LT_pos
  have hmL := mt_LT_le' P h23
  have hεeq : Scales.ε P = 5 * (Scales.mt P * P.LT) / Real.pi := by
    unfold Scales.ε; rw [hgs]; field_simp
  rw [hεeq, div_le_one Real.pi_pos]
  nlinarith [Real.pi_gt_three]

/-- Frame components of `β` near a plane (order `0`). -/
theorem beta_comp_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput), HasPaperCurvature I → I.P.L2 = I.P.L3 →
    I.P.gs = 5 * Scales.mt I.P * I.P.LT ^ 2 / Real.pi →
    ∀ (y : H) (ρ : ℝ), 0 < ρ → (∀ p : PlaneIdx, ρ ≤ rPlane I.P.L2 I.P.L3 I.P.LT p y) →
    ∀ p0 : PlaneIdx, rPlane I.P.L2 I.P.L3 I.P.LT p0 y < I.P.LT / 32 → ∀ a b : Fin 6,
    |betaAt I y ![frameVec I.P y a, frameVec I.P y b]| ≤
      C * (I.P.gs / (rPlane I.P.L2 I.P.L3 I.P.LT p0 y) ^ 2 + Scales.mt I.P) := by
  obtain ⟨Co, hCo0, hCo⟩ := term_own_bound
  obtain ⟨Cf, hCf0, hCf⟩ := term_far_bound
  refine ⟨4 * (Co + Cf) + 2 * Real.pi, by positivity, fun I hF h23 hgs y ρ hρ hρall p0 hr0 a b => ?_⟩
  set P := I.P with hP
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  set r0 := rPlane P.L2 P.L3 P.LT p0 y with hr0def
  have hr0pos : 0 < r0 := lt_of_lt_of_le hρ (hρall p0)
  have hq : 0 ≤ P.gs / r0 ^ 2 := by have := P.gs_pos; positivity
  have hrmin : 0 < rmin P.L2 P.L3 P.LT y := lt_of_lt_of_le hρ (le_ciInf hρall)
  obtain ⟨a', b', ha', hb', hcomp⟩ := betaAt_comp I hF h23
  rw [hcomp y hrmin a b]
  have hterm : ∀ F : Fin 4, |psiSign (famOf F) a * psiSign (famOf F) b *
      Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) (toE6 y))| ≤
      (Co + Cf) * (P.gs / r0 ^ 2 + Scales.mt P) := by
    intro F
    rw [abs_mul, abs_mul, abs_psiSign, abs_psiSign, one_mul, one_mul]
    by_cases hF : famOf F = p0.F
    · rw [hF]
      have := hCo P h23 hgs p0 y ρ hρ (fun p _ => hρall p) hr0 (psiPerm p0.F a) (psiPerm p0.F b)
      nlinarith [mul_nonneg hCf0 (add_nonneg hq hmt.le)]
    · have hdisj : ∀ p : PlaneIdx, p.F = famOf F → P.LT / 64 ≤ rPlane P.L2 P.L3 P.LT p y := by
        intro p hp
        by_contra hlt
        push_neg at hlt
        have hpq : p ≠ p0 := fun h => hF (by rw [← hp, h])
        exact tubes_disjointW hLT P.L2_ge P.L3_ge hpq y (by linarith) (by linarith)
      have := hCf P h23 hgs (famOf F) y hdisj (psiPerm (famOf F) a) (psiPerm (famOf F) b)
      nlinarith [mul_nonneg hCo0 (add_nonneg hq hmt.le), mul_nonneg hCf0 hq]
  have hsum : |∑ F : Fin 4, psiSign (famOf F) a * psiSign (famOf F) b *
      Rc P (psiPerm (famOf F) a) (psiPerm (famOf F) b) (psiE (famOf F) (toE6 y))| ≤
      4 * ((Co + Cf) * (P.gs / r0 ^ 2 + Scales.mt P)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ (fun F _ => hterm F)).trans ?_
    simp
  have hω := omega_const_bound P h23 a' b' ha' hb' a b
  have hεle := eps_le_one P h23 hgs
  refine (abs_sub _ _).trans ?_
  have h2 : 2 * Real.pi * (Scales.mt P * Scales.ε P) ≤ 2 * Real.pi * Scales.mt P := by
    have := mul_le_mul_of_nonneg_left hεle hmt.le
    nlinarith [Real.pi_pos]
  have h3 : 0 ≤ 2 * Real.pi * (P.gs / r0 ^ 2) := by positivity
  nlinarith [hsum, hω, h2, h3]

end EinsteinSmallDiameter.Approx.BulkTorsion
