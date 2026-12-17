import EinsteinSmallDiameter.Approx.AtlasCptAux19
import EinsteinSmallDiameter.Approx.AtlasCptAux21
import EinsteinSmallDiameter.Approx.AtlasCptAux22

/-!
# Core compact pieces: the reading of `φ_prod` in the family chart equals the unit-chart reading
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle Set

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt23

open Construction Existence AHEndModel Models Phi1RR2 AtlasCpt15 AtlasCpt16 AtlasCpt17 AtlasCpt18 AtlasCpt19 AtlasCpt20
  AtlasCpt21 AtlasCpt22

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The raw chart is the unit chart composed with the dilation `(2c₀)⁻¹`. -/
theorem raw_eq_unit (I : ConstructionInput) (B : CoreCptPiece I) (q : E8) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    coreCptRaw I B q = fun v => (fun y => coreCptRaw I B q ((2 * c₀) • y)) ((2 * c₀)⁻¹ • v) := by
  funext v
  show coreCptRaw I B q v = coreCptRaw I B q ((2 * c₀) • ((2 * c₀)⁻¹ • v))
  rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- Chain rule for readings at a point (`brc_chartReading_comp` with pointwise differentiability of `Φ`). -/
theorem reading_comp_at {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] (Φ : E7 → X) {k : ℕ}
    (u : TauCeti.RoughForm 𝓘₇ X ℝ k) (τ : E7 → E7) (y : E7) (hτ : DifferentiableAt ℝ τ y)
    (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (τ y)) :
    chartReading (fun p => Φ (τ p)) u y = pullAlt (fderiv ℝ τ y) (chartReading Φ u (τ y)) := by
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ τ y := hτ.mdifferentiableAt
  unfold chartReading
  rw [show (fun p => Φ (τ p)) = Φ ∘ τ from rfl, mfderiv_comp y hΦ h2, mfderiv_eq_fderiv]
  ext v
  rfl

/-- The scaled reading of `φ_prod` in the family chart, at a point of the ball `B(0, c₀)`, is the scaled reading in the unit chart at
`v/(2c₀)`. -/
theorem acpt_cover_reading {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) {c₀ Cy : ℝ} (hc₀ : 0 < c₀)
    (hc₀' : c₀ ≤ 1 / 8) (N : ℕ) {B : CoreCptPiece (Is N)} (hB : CoreCptPieceOK (Is N) c₀ Cy B) {q : E8}
    (hq : q ∈ coreCptKp (Is N) c₀ B) {v : E7} (hv : ‖v‖ < c₀) :
    (q 7)⁻¹ ^ 3 • chartReading (fun w => toCoreCover (Is N) B.d (coreCptRaw (Is N) B q (sqBall c₀ w)))
        (phiProd (Is N).P (Is N).AH) v =
      (2 * c₀ * q 7)⁻¹ ^ 3 • chartReading (fun y => coreCptRaw (Is N) B q ((2 * c₀) • y))
        (phiProdX (Is N).P (Is N).AH) ((2 * c₀)⁻¹ • v) := by
  have hg := (Is N).P.gs_pos
  have hc7 : 0 < q 7 := lt_of_lt_of_le hB.1.2.2.2.1 hq.2.2.1.1
  have hΦsm := acpt_Phi_smooth (Is N) hB.1 hB.2.1 hB.2.2.1 hc₀ (by linarith : c₀ ≤ 2 * c₀) q
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇
      (fun w => toCoreCover (Is N) B.d (coreCptRaw (Is N) B q (sqBall c₀ w))) v :=
    (hΦsm.mdifferentiable (by simp)) v
  rw [reading_val_phiProd _ _ _ v hΦd]
  have hval : (fun w => (toCoreCover (Is N) B.d (coreCptRaw (Is N) B q (sqBall c₀ w))).1) =
      fun w => coreCptRaw (Is N) B q (sqBall c₀ w) :=
    funext fun w => (acpt_Phi_val (Is N) hB.1 hB.2.1 hB.2.2.1 hc₀ (by linarith) q w).1
  rw [hval]
  have hmem : (2 * c₀)⁻¹ • v ∈ ball (0 : E7) 1 := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc (2 * c₀)⁻¹ * ‖v‖ < (2 * c₀)⁻¹ * c₀ := by gcongr
      _ = 1 / 2 := by field_simp
      _ < 1 := by norm_num
  have hUd := acpt_unit_mdiff hB hq _ hmem
  have hRd0 : MDifferentiableAt 𝓘₇ 𝓘₇ (coreCptRaw (Is N) B q) v := by
    have hl : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p : E7 => (2 * c₀)⁻¹ • p) v :=
      (((hasFDerivAt_id v).const_smul ((2 * c₀)⁻¹ : ℝ)).differentiableAt).mdifferentiableAt
    have h := hUd.comp v hl
    rw [raw_eq_unit (Is N) B q hc₀]
    exact h
  have hread : chartReading (fun w => coreCptRaw (Is N) B q (sqBall c₀ w)) (phiProdX (Is N).P (Is N).AH) v =
      chartReading (coreCptRaw (Is N) B q) (phiProdX (Is N).P (Is N).AH) v := by
    have hτv : sqBall c₀ v = v := acpt_sqBall_eq hc₀ hv.le
    have hev : (sqBall c₀ : E7 → E7) =ᶠ[nhds v] id := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv)] with w hw
      exact acpt_sqBall_eq hc₀ (le_of_lt (mem_ball_zero_iff.1 hw))
    have hfd : fderiv ℝ (sqBall c₀ : E7 → E7) v = ContinuousLinearMap.id ℝ E7 := by
      rw [hev.fderiv_eq]; exact fderiv_id
    have hτd : DifferentiableAt ℝ (sqBall c₀ : E7 → E7) v :=
      ((acpt_sqBall_contDiff c₀).contDiffAt.differentiableAt (by simp))
    have hRd : MDifferentiableAt 𝓘₇ 𝓘₇ (coreCptRaw (Is N) B q) (sqBall c₀ v) := by
      rw [hτv]; exact hRd0
    rw [reading_comp_at (coreCptRaw (Is N) B q) _ (sqBall c₀) v hτd hRd, hfd, hτv, pullAlt_id]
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

end AtlasCpt23
end Approx
end EinsteinSmallDiameter
