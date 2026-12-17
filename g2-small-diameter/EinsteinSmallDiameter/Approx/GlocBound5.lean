import EinsteinSmallDiameter.Approx.GlocBound4

/-!
# Uniform frame bound of `G_loc`, part 5: `dA` bound and `gauge8_bound`

`dA_frame_bound`: `|dA(u,v)| ≤ C m̃ ν(u) ν(v)` on `0 < ‖X‖ < r₁` (`GlocBound4`).
`dA_frame_bound_all`: also at `X = 0`, by continuity of `dA` (`A` smooth) along `X = t e`, `t → 0⁺` (`ν` depends on `n` only).
`gauge8_bound'`: the statement of `Gauge8.gauge8_bound`, from `Gauge8.gauge8_of_G`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials
open Construction.PrequantumCert

theorem dA_frame_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : ConstructionInput), HasPaperCurvature I → I.P.L2 = I.P.L3 →
    I.P.gs = 5 * Scales.mt I.P * I.P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (p : Construction.E3 × Construction.E3), 0 < ‖p.2‖ → ‖p.2‖ < I.P.r1 →
    ∀ u v : Construction.E3 × Construction.E3, |fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u| ≤
      C * Scales.mt I.P * (Gauge8.lamNormE I.P p.1 u.1 + ‖u.2‖) * (Gauge8.lamNormE I.P p.1 v.1 + ‖v.2‖) := by
  obtain ⟨Cg, hCg0, hCg⟩ := gloc_frame_comps
  refine ⟨144 * Cg + 52, by positivity, fun I hF h23 hgs Fm p h0 h1 u v => ?_⟩
  obtain ⟨a', b', ha, hb, hEq⟩ := dA_eq_Gloc I hF h23 Fm p h0 h1
  rw [hEq u v]
  have hLT := I.P.LT_pos
  have hmt : 0 < Scales.mt I.P := mt_pos I.P
  have hX : ‖p.2‖ < I.P.LT / 4 := lt_of_lt_of_le h1 I.P.r1_le
  have e : toE6.symm (npd6C I.P Fm p) = chartF I.P Fm p.1 p.2 := by simp [npd6C]
  set νu := Gauge8.lamNormE I.P p.1 u.1 + ‖u.2‖ with hνu
  set νv := Gauge8.lamNormE I.P p.1 v.1 + ‖v.2‖ with hνv
  have hνu0 : 0 ≤ νu := by
    have := norm_nonneg u.2
    unfold Gauge8.lamNormE at hνu
    have := abs_nonneg (I.P.LT * (u.1 0 - p.1 1 * u.1 2))
    have := abs_nonneg (I.P.L2 * u.1 1)
    have := abs_nonneg (I.P.L3 * u.1 2)
    linarith
  have hνv0 : 0 ≤ νv := by
    have := norm_nonneg v.2
    unfold Gauge8.lamNormE at hνv
    have := abs_nonneg (I.P.LT * (v.1 0 - p.1 1 * v.1 2))
    have := abs_nonneg (I.P.L2 * v.1 1)
    have := abs_nonneg (I.P.L3 * v.1 2)
    linarith
  have hcu : ∀ a, |eLin I.P (chartF I.P Fm p.1 p.2) a (fderiv ℝ (npd6C I.P Fm) p u)| ≤ 2 * νu :=
    fun a => chart_frame_coeff I.P Fm p u hX a
  have hcv : ∀ a, |eLin I.P (chartF I.P Fm p.1 p.2) a (fderiv ℝ (npd6C I.P Fm) p v)| ≤ 2 * νv :=
    fun a => chart_frame_coeff I.P Fm p v hX a
  have hnu : nu2P I.P (basePlane Fm) (npd6C I.P Fm p) < (I.P.LT / 4) ^ 2 := by
    rw [nu2P_chart]; nlinarith [norm_nonneg p.2]
  have hG : ∀ a b : Fin 6, |GlocP I.P (basePlane Fm) (npd6C I.P Fm p)
      ![frameVec I.P (chartF I.P Fm p.1 p.2) a, frameVec I.P (chartF I.P Fm p.1 p.2) b]| ≤ Cg * Scales.mt I.P := by
    intro a b
    have := hCg I.P h23 hgs (basePlane Fm) (npd6C I.P Fm p) hnu a b
    have e2 : ![Xf I.P a (npd6C I.P Fm p), Xf I.P b (npd6C I.P Fm p)] =
        ![frameVec I.P (chartF I.P Fm p.1 p.2) a, frameVec I.P (chartF I.P Fm p.1 p.2) b] := by
      simp only [Xf, e]
    rwa [e2] at this
  have h1' := alt2_frame_bound I.P (chartF I.P Fm p.1 p.2) _ (Cg * Scales.mt I.P) (by positivity) hG _ _ _ _ hcu hcv
  have h2' := omega_part_bound I.P h23 hgs (chartF I.P Fm p.1 p.2) a' b' ha hb _ _ _ _ hcu hcv
  refine (abs_sub _ _).trans ?_
  have hp : 0 ≤ Scales.mt I.P * (νu * νv) := by positivity
  nlinarith [mul_nonneg hCg0 hp]

end EinsteinSmallDiameter.Approx.BulkTorsion
