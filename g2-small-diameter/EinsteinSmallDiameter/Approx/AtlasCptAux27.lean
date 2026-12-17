import EinsteinSmallDiameter.Approx.AtlasCptAux24
import EinsteinSmallDiameter.Approx.AtlasEndRawAux16

/-!
# Core compact pieces: raw charts of late members

`coreCpt_raw_late'` has the statement of the lemma `coreCpt_raw_late` of `AtlasFamilyLeavesCpt.lean`. It applies the generic
`appRaw_generic` (`AtlasEndRawAux16`, `close3` + `close`) to the globally smooth `CoreCover`-valued chart
`Φ = toCoreCover ∘ coreCptRaw ∘ sqBall(2c₀)` and the unit-chart reading `acpt_unit_refPhi` of `φ_prod`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt27

open Construction Existence AHEndModel Models Phi1RR2 AtlasCpt15 AtlasCpt16 AtlasCpt17 AtlasCpt18 AtlasCpt19 AtlasCpt20
  AtlasCpt21 AtlasCpt22 AtlasCpt23

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- The globally smooth `CoreCover`-valued raw chart (squash radius `2c₀`). -/
noncomputable def cptPhi (I : ConstructionInput) (c₀ : ℝ) (B : CoreCptPiece I) (q : E8) (w : E7) : CoreCover I.P I.AH :=
  toCoreCover I B.d (coreCptRaw I B q (sqBall (2 * c₀) w))

/-- The scaled reading of `φ_prod` in the squashed chart on `B(0, 2c₀)` is the unit-chart reading at `v/(2c₀)`. -/
theorem acpt_cover_reading2 {hI : FamilyScales Is} {c₀ Cy : ℝ} (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 8) (N : ℕ) {B : CoreCptPiece (Is N)} (hB : CoreCptPieceOK (Is N) c₀ Cy B) {q : E8}
    (hq : q ∈ coreCptKp (Is N) c₀ B) {v : E7} (hv : ‖v‖ < 2 * c₀) :
    (q 7)⁻¹ ^ 3 • chartReading (cptPhi (Is N) c₀ B q) (phiProd (Is N).P (Is N).AH) v =
      (2 * c₀ * q 7)⁻¹ ^ 3 • chartReading (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y))
        (phiProdX (Is N).P (Is N).AH) ((2 * c₀)⁻¹ • v) := by
  have hc2 : 0 < 2 * c₀ := by positivity
  have hΦsm := acpt_Phi_smooth (Is N) hB.1 hB.2.1 hB.2.2.1 hc2 (le_refl _) q
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ (cptPhi (Is N) c₀ B q) v := (hΦsm.mdifferentiable (by simp)) v
  rw [reading_val_phiProd _ _ _ v hΦd]
  have hval : (fun w => (cptPhi (Is N) c₀ B q w).1) = fun w => coreCptRaw (Is N) B q (sqBall (2 * c₀) w) :=
    funext fun w => (acpt_Phi_val (Is N) hB.1 hB.2.1 hB.2.2.1 hc2 (le_refl _) q w).1
  rw [hval]
  have hmem : (2 * c₀)⁻¹ • v ∈ ball (0 : E7) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (2 * c₀)⁻¹ * ‖v‖ < (2 * c₀)⁻¹ * (2 * c₀) := by gcongr
      _ = 1 := by field_simp
  have hUd := acpt_unit_mdiff hB hq _ hmem
  have hRd0 : MDifferentiableAt 𝓘₇ 𝓘₇ (coreCptRaw (Is N) B q) v := by
    have hl : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : E7 => (2 * c₀)⁻¹ • p) v :=
      (((hasFDerivAt_id v).const_smul ((2 * c₀)⁻¹ : ℝ)).differentiableAt).mdifferentiableAt
    have h := hUd.comp v hl
    rw [raw_eq_unit (Is N) B q hc₀]
    exact h
  have hread : chartReading (fun w => coreCptRaw (Is N) B q (sqBall (2 * c₀) w)) (phiProdX (Is N).P (Is N).AH) v =
      chartReading (coreCptRaw (Is N) B q) (phiProdX (Is N).P (Is N).AH) v := by
    have hτv : sqBall (2 * c₀) v = v := acpt_sqBall_eq hc2 hv.le
    have hev : (sqBall (2 * c₀) : E7 → E7) =ᶠ[nhds v] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)] with w hw
      exact acpt_sqBall_eq hc2 (le_of_lt (mem_ball_zero_iff.1 hw))
    have hfd : fderiv ℝ (sqBall (2 * c₀) : E7 → E7) v = ContinuousLinearMap.id ℝ E7 := by
      rw [hev.fderiv_eq]; exact fderiv_id
    have hτd : DifferentiableAt ℝ (sqBall (2 * c₀) : E7 → E7) v :=
      ((acpt_sqBall_contDiff (2 * c₀)).contDiffAt.differentiableAt (by simp))
    have hRd : MDifferentiableAt 𝓘₇ 𝓘₇ (coreCptRaw (Is N) B q) (sqBall (2 * c₀) v) := by
      rw [hτv]; exact hRd0
    rw [reading_comp_at (coreCptRaw (Is N) B q) _ (sqBall (2 * c₀)) v hτd hRd, hfd, hτv, pullAlt_id]
  rw [hread]
  have hd := reading_dil_at (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y)) (phiProdX (Is N).P (Is N).AH)
    (2 * c₀)⁻¹ v hUd
  have hr : chartReading (coreCptRaw (Is N) B q) (phiProdX (Is N).P (Is N).AH) v =
      chartReading (fun p => (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y)) ((2 * c₀)⁻¹ • p))
        (phiProdX (Is N).P (Is N).AH) v :=
    congrArg (fun f => chartReading f (phiProdX (Is N).P (Is N).AH) v) (raw_eq_unit (Is N) B q hc₀)
  rw [hr, hd, smul_smul]
  congr 1
  rw [mul_inv, mul_pow]
  ring

theorem cpt_xlog_tendsto (C : ℝ) {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ C * ε k * Real.log (1 / ε k)) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun k ↦ -C * (ε k * Real.log (ε k))) Filter.atTop
      (nhds (-C * (0 * Real.log 0))) :=
    (((Real.continuous_mul_log.tendsto 0).comp hε).const_mul (-C))
  simp only [zero_mul, mul_zero] at h1
  refine h1.congr (fun k ↦ ?_)
  rw [one_div, Real.log_inv]
  ring

end AtlasCpt27
end Approx
end EinsteinSmallDiameter
