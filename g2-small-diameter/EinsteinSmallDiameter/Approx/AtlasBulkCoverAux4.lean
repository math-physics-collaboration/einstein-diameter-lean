import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux3
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux6

/-!
# Bulk cover clause, auxiliary 4: `θ̃` reading in `C³`, general chart (`cvr_theta_gen`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem cvr_theta_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (c : BulkCover (Is N).D) {r : ℝ}, 0 < r → r ≤ 1 →
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkChartUp (Is N) c ρ) (ball 0 r) →
      (∀ y ∈ ball (0 : E7) r, ∀ τ : ℝ, |τ| < 3 →
        (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y))) →
      (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p)) =
        abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) p) →
      (∀ q ∈ ball (0 : E7) r, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ q ∈ ball (0 : E7) r, ρ / 2 ≤ varrho (Is N).P
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      ContDiffOn ℝ 3 (fun p => ρ⁻¹ • chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val p) (ball 0 r) ∧
      (∀ x ∈ ball (0 : E7) r, ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j
        (fun p => ρ⁻¹ • chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val p) x‖ ≤ 4 * K) ∧
      (∀ x ∈ ball (0 : E7) r, ‖ρ⁻¹ • chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val x -
        abxJ (E7.coord 0)‖ ≤ 4 * K * r) := by
  obtain ⟨K, N₀, hK0, hJ⟩ := cvr_G_jets3 hI hF
  refine ⟨K, N₀, hK0, fun N hN ρ hρp hmρ c r hr0 hr1 hΦM hdomτ hG hrm hvr => ?_⟩
  set u : E6 := toE6 (bulkProj (Is N).D c) with hu
  set U : Set E7 := ball 0 r with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ r := fun p hp => (mem_ball_zero_iff.1 hp).le
  set Φr : E7 → BulkCover (Is N).D := bulkChartUp (Is N) c ρ with hΦr
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φr p := fun p hp =>
    (hΦM p hp).contMDiffAt (isOpen_ball.mem_nhds hp)
  set G : E7 → Alt 2 := chartReading Φr (TauCeti.mextDeriv (thetaCover (Is N).D).val) with hGdef
  have hGid : ∀ x ∈ U, G x = pullAlt (abxLam (Is N).P ρ x) (FF (Is N) (abxBase (Is N).P ρ u x)) := fun x hx =>
    abk_G_identity (Is N) Φr isOpen_ball hΦsm ρ u hG hx
  have hq1 : ∀ q' ∈ U, ‖q'‖ ≤ 1 := fun p hp => (hn2 p hp).trans hr1
  have hJ' := hJ N hN ρ hρp hmρ u isOpen_ball hq1 hrm hvr
  have hGb : ∀ x ∈ U, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i G x‖ ≤ K * ρ := by
    intro x hx i hi
    have hev : G =ᶠ[nhds x] fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hGid p hp
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    exact hJ' x hx i hi
  have hGsm : ContDiffOn ℝ 3 G U := by
    intro x hx
    have hpos : abxBase (Is N).P ρ u x ∈ posSet (Is N).P := by
      show 0 < rmin _ _ _ (toE6.symm (abxBase (Is N).P ρ u x))
      exact lt_of_lt_of_le (by have := (Is N).P.LT_pos; positivity) (hrm x hx)
    have hg : ContDiffAt ℝ ∞ (FF (Is N)) (abxBase (Is N).P ρ u x) := FF_smooth (Is N) (hF N) (hI.L2_eq_L3 N) _ hpos
    have hpair : ContDiffAt ℝ ∞ (fun p => (abxLam (Is N).P ρ p, FF (Is N) (abxBase (Is N).P ρ u p))) x :=
      (abxLam_contDiff (Is N).P ρ).contDiffAt.prodMk (hg.comp x (abx_base_contDiff (Is N).P ρ u).contDiffAt)
    have hcd : ContDiffAt ℝ ∞ (fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p))) x :=
      ContDiffAt.comp (g := fun z : (E7 →L[ℝ] E7) × Alt 2 => pullAlt z.1 z.2) x
        ((csn_contDiff_pullAlt_joint 2).contDiffAt (x := (abxLam (Is N).P ρ x, FF (Is N) (abxBase (Is N).P ρ u x)))) hpair
    have hev : G =ᶠ[nhds x] fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hGid p hp
    exact ((hcd.of_le (by norm_cast)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U := by
    intro x hx t ht
    rw [hUdef, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := mem_ball_zero_iff.1 hx
    nlinarith [ht.2, norm_nonneg x]
  obtain ⟨hβc, hβj⟩ := abt_beta_jets (E := E7) abtIota abtIota_bound isOpen_ball hstar hn2 hGsm
    (g := fun _ => K * ρ) hGb
  set β := abtBeta (E := E7) abtIota G with hβ
  set c'' : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hc''
  have hread : ∀ x ∈ U, ρ⁻¹ • chartReading Φr (thetaCover (Is N).D).val x = c'' + ρ⁻¹ • β x := by
    intro x hx
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv, ContinuousAlternatingMap.smul_apply, abt_chart_theta (Is N) c ρ hdomτ hΦM hx (v 0)]
    simp only [hc'', ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, abxJ_apply,
      smul_eq_mul]
    field_simp
    rfl
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρp
  have hKρ : 0 ≤ K * ρ := by positivity
  have hbd : ∀ j ≤ 3, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fun y => ρ⁻¹ • β y) x‖ ≤ ρ⁻¹ * (r * (K * ρ) + j * (K * ρ)) := by
    intro j hj x hx
    have hcdβ : ContDiffAt ℝ 3 β x := hβc.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [iteratedFDeriv_const_smul_apply' (hcdβ.of_le (by exact_mod_cast hj)), norm_smul, Real.norm_eq_abs,
      abs_of_pos hρi]
    have h := hβj j hj x hx
    gcongr
  have hbd' : ∀ j ≤ 3, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fun y => ρ⁻¹ • β y) x‖ ≤ 4 * K := by
    intro j hj x hx
    refine (hbd j hj x hx).trans ?_
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have h3 : r * (K * ρ) + j * (K * ρ) ≤ 4 * (K * ρ) := by
      nlinarith [mul_le_mul_of_nonneg_right hr1 hKρ, mul_le_mul_of_nonneg_right hjr hKρ]
    calc ρ⁻¹ * (r * (K * ρ) + j * (K * ρ)) ≤ ρ⁻¹ * (4 * (K * ρ)) := by gcongr
      _ = 4 * K := by field_simp
  have hev : ∀ x ∈ U, (fun p => ρ⁻¹ • chartReading Φr (thetaCover (Is N).D).val p) =ᶠ[nhds x]
      fun y => c'' + ρ⁻¹ • β y := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hread p hp
  refine ⟨?_, fun x hx j h1 h3 => ?_, fun x hx => ?_⟩
  · intro x hx
    have hcd : ContDiffAt ℝ 3 (fun y => c'' + ρ⁻¹ • β y) x :=
      contDiffAt_const.add ((hβc.contDiffAt (isOpen_ball.mem_nhds hx)).const_smul ρ⁻¹)
    exact (hcd.congr_of_eventuallyEq (hev x hx)).contDiffWithinAt
  · have hcdβ : ContDiffAt ℝ j (fun y => ρ⁻¹ • β y) x :=
      ((hβc.contDiffAt (isOpen_ball.mem_nhds hx)).const_smul ρ⁻¹).of_le (by exact_mod_cast h3)
    rw [((hev x hx).iteratedFDeriv ℝ j).self_of_nhds, abk_iter_const_add c'' _ hcdβ (by omega)]
    exact hbd' j h3 x hx
  · rw [hread x hx, add_sub_cancel_left]
    have h0 := hbd 0 (by norm_num) x hx
    rw [norm_iteratedFDeriv_zero] at h0
    refine h0.trans ?_
    have : ρ⁻¹ * (r * (K * ρ) + ((0 : ℕ) : ℝ) * (K * ρ)) = K * r := by push_cast; field_simp; ring
    rw [this]
    nlinarith [mul_nonneg hK0 hr0.le]

end Approx
end EinsteinSmallDiameter
