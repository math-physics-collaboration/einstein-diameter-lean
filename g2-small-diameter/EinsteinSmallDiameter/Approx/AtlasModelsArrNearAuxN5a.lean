import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB3

/-!
# `arrN_theta`, part a: the `θ̃`-reading of a bulk chart from a bound on the curvature jets

`n5_theta_of_FF` is `hiB_theta_close` (+ `hiB_G_jets`) with the input `hiB_FF_jets` replaced by a HYPOTHESIS: if the
frame components of the curvature along the chart, `q ↦ FF(abxBase ρ u q)`, are smooth on the unit ball with jets
`≤ B` (orders `≤ 3`, derivatives in the chart variable `q`), then `ρ⁻¹ Φ^*θ̃ − dx⁰` has jets `≤ K₀ ρ B` there, `K₀`
universal. The near-plane bound of `B` is a separate lemma (part c); this file contains no geometry.
Also: `n5_reading_contDiff`, the reading is `C⁴` (indeed `Cⁿ` for every `n`) on the ball (radial-integral form).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter MeasureTheory intervalIntegral Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Smoothness of the radial integral `abtBeta` of a `Cⁿ` field on a star-shaped open set (the first half of
`abt_beta_jets`, without jet bounds). -/
theorem n5_beta_contDiff.{u} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Y : Type u} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (B : X →L[ℝ] E →L[ℝ] Y) {U : Set E} (hU : IsOpen U)
    (hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U) {G : E → X} {n : ℕ} (hG : ContDiffOn ℝ n G U) :
    ContDiffOn ℝ n (abtBeta B G) U := by
  have hmaps : Set.MapsTo (fun p : E × ℝ => p.2 • p.1) (U ×ˢ uIcc (0 : ℝ) 1) U := by
    intro p hp
    rw [uIcc_of_le zero_le_one] at hp
    exact hstar p.1 hp.1 p.2 hp.2
  have h1 : ContDiffOn ℝ n (fun p : E × ℝ => G (p.2 • p.1)) (U ×ˢ uIcc (0 : ℝ) 1) :=
    hG.comp (contDiff_snd.smul contDiff_fst).contDiffOn hmaps
  have h2 : ContDiffOn ℝ n (fun p : E × ℝ => B (G (p.2 • p.1)) p.1) (U ×ˢ uIcc (0 : ℝ) 1) :=
    (B.contDiff.comp_contDiffOn h1).clm_apply contDiff_fst.contDiffOn
  have hK : ContDiffOn ℝ n (Function.uncurry fun (x : E) (t : ℝ) => t • B (G (t • x)) x)
      (U ×ˢ uIcc (0 : ℝ) 1) := contDiff_snd.contDiffOn.smul h2
  exact ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume) hU hK

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **The `θ̃`-reading of a bulk chart from a curvature-jet bound** (copy of `hiB_G_jets` + `hiB_theta_close` with the
bound of `FF ∘ abxBase` as a hypothesis). Chart `bulkChartUp I c ρ` on the unit ball, flows on `[0,1]`, base identity;
if `q ↦ FF(abxBase ρ u q)` is smooth on the ball with jets `≤ B` (`j ≤ 3`), then the reading is `Cⁿ` for every `n` and
`‖Dʲ(ρ⁻¹Φ^*θ̃ − dx⁰)‖ ≤ K₀ ρ B`, `j ≤ 3`, with `K₀` universal. -/
theorem n5_theta_of_FF : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ (I : ConstructionInput) (c : BulkCover I.D) (ρ B : ℝ), 0 < ρ →
    Scales.mt I.P * ρ ≤ 1 / 2 → 0 ≤ B →
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I c ρ) (ball 0 1) →
    (∀ y ∈ ball (0 : E7) 1, ∀ τ ∈ Icc (0 : ℝ) 1, (τ, c) ∈ TauCeti.flowDomain (hVec I (ρ • v16 y))) →
    (∀ p ∈ ball (0 : E7) 1, toE6 (bulkProj I.D (bulkChartUp I c ρ p)) =
      abxBase I.P ρ (toE6 (bulkProj I.D c)) p) →
    ContDiffOn ℝ ∞ (fun q => FF I (abxBase I.P ρ (toE6 (bulkProj I.D c)) q)) (ball 0 1) →
    (∀ q ∈ ball (0 : E7) 1, ∀ j ≤ 3,
      ‖iteratedFDeriv ℝ j (fun q => FF I (abxBase I.P ρ (toE6 (bulkProj I.D c)) q)) q‖ ≤ B) →
    (∀ n : ℕ, ContDiffOn ℝ n (fun p => ρ⁻¹ • chartReading (bulkChartUp I c ρ) (thetaCover I.D).val p -
      abxJ (E7.coord 0)) (ball 0 1)) ∧
    ∀ x ∈ ball (0 : E7) 1, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
      (fun p => ρ⁻¹ • chartReading (bulkChartUp I c ρ) (thetaCover I.D).val p - abxJ (E7.coord 0)) x‖ ≤
      K₀ * ρ * B := by
  obtain ⟨K1, hK1, hpull⟩ := cvr_pull_jets3 2 9 6
  refine ⟨4 * K1, by positivity, fun I c ρ B hρp hmρ hB0 hΦM hdomτ hG hFFsm hFFj => ?_⟩
  set u : E6 := toE6 (bulkProj I.D c) with hu
  set U : Set E7 := ball 0 1 with hUdef
  have hn2 : ∀ p ∈ U, ‖p‖ ≤ 1 := fun p hp => (mem_ball_zero_iff.1 hp).le
  set Φr : E7 → BulkCover I.D := bulkChartUp I c ρ with hΦr
  have hΦsm : ∀ p ∈ U, ContMDiffAt 𝓘₇ 𝓘₇ ∞ Φr p := fun p hp =>
    (hΦM p hp).contMDiffAt (isOpen_ball.mem_nhds hp)
  set G : E7 → Alt 2 := chartReading Φr (TauCeti.mextDeriv (thetaCover I.D).val) with hGdef
  have hGid : ∀ x ∈ U, G x = pullAlt (abxLam I.P ρ x) (FF I (abxBase I.P ρ u x)) := fun x hx =>
    abk_G_identity I Φr isOpen_ball hΦsm ρ u hG hx
  -- jets of `G` (copy of `hiB_G_jets`)
  set Λh : E7 → E7 →L[ℝ] E7 := fun p => ρ⁻¹ • abxLam I.P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff I.P ρ).const_smul ρ⁻¹
  have hres := hpull isOpen_ball hΛc (fun p hp => (cvr_lamh_jets I.P hρp hmρ (hn2 p hp)).1)
    (fun p hp i h1 h3 => (cvr_lamh_jets I.P hρp hmρ (hn2 p hp)).2 i h1 h3)
    (T := fun p => FF I (abxBase I.P ρ u p)) (B := B) hB0 (hFFsm.of_le (by norm_cast)) hFFj
  have hfun : (fun p => pullAlt (abxLam I.P ρ p) (FF I (abxBase I.P ρ u p))) =
      fun p => ρ ^ 2 • pullAlt (Λh p) (FF I (abxBase I.P ρ u p)) := by
    funext p
    rw [← abk_pull_smul]
    congr 1
    simp only [hΛh, smul_smul, mul_inv_cancel₀ hρp.ne', one_smul]
  have hpsm : ContDiffOn ℝ ∞ (fun p => pullAlt (Λh p) (FF I (abxBase I.P ρ u p))) U := by
    intro x hx
    have hpair : ContDiffAt ℝ ∞ (fun p => (Λh p, FF I (abxBase I.P ρ u p))) x :=
      hΛc.contDiffAt.prodMk (hFFsm.contDiffAt (isOpen_ball.mem_nhds hx))
    exact (((csn_contDiff_pullAlt_joint 2).contDiffAt (x := (Λh x, FF I (abxBase I.P ρ u x)))).comp x
      hpair).contDiffWithinAt
  set g : ℝ := ρ ^ 2 * (K1 * B) with hg
  have hGb : ∀ x ∈ U, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i G x‖ ≤ g := by
    intro x hx i hi
    have hev : G =ᶠ[nhds x] fun p => pullAlt (abxLam I.P ρ p) (FF I (abxBase I.P ρ u p)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hGid p hp
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds, hfun]
    have hcd : ContDiffAt ℝ i (fun p => pullAlt (Λh p) (FF I (abxBase I.P ρ u p))) x :=
      (hpsm.contDiffAt (isOpen_ball.mem_nhds hx)).of_le (by exact_mod_cast le_top)
    rw [iteratedFDeriv_const_smul_apply' hcd, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hres x hx i hi) (sq_nonneg ρ)
  have hGsm : ∀ n : ℕ, ContDiffOn ℝ n G U := by
    intro n x hx
    have hev : G =ᶠ[nhds x] fun p => ρ ^ 2 • pullAlt (Λh p) (FF I (abxBase I.P ρ u p)) := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp
      rw [hGid p hp]; exact congrFun hfun p
    exact ((((hpsm.contDiffAt (isOpen_ball.mem_nhds hx)).const_smul (ρ ^ 2)).of_le
      (by exact_mod_cast le_top)).congr_of_eventuallyEq hev).contDiffWithinAt
  have hstar : ∀ x ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ U := by
    intro x hx t ht
    rw [hUdef, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have := mem_ball_zero_iff.1 hx
    nlinarith [ht.2, norm_nonneg x]
  obtain ⟨-, hβj⟩ := abt_beta_jets (E := E7) abtIota abtIota_bound isOpen_ball hstar hn2 (hGsm 3)
    (g := fun _ => g) hGb
  set β := abtBeta (E := E7) abtIota G with hβ
  set c'' : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hc''
  have hread : ∀ x ∈ U, ρ⁻¹ • chartReading Φr (thetaCover I.D).val x = c'' + ρ⁻¹ • β x := by
    intro x hx
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv, ContinuousAlternatingMap.smul_apply, hiB_chart_theta I c ρ hdomτ hΦM hx (v 0)]
    simp only [hc'', ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, abxJ_apply,
      smul_eq_mul]
    field_simp
    rfl
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρp
  have hg0 : 0 ≤ g := by rw [hg]; positivity
  have hev : ∀ x ∈ U, (fun p => ρ⁻¹ • chartReading Φr (thetaCover I.D).val p - c'') =ᶠ[nhds x]
      fun y => ρ⁻¹ • β y := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp
    rw [hread p hp]; abel
  refine ⟨fun n x hx => ?_, fun x hx j hj => ?_⟩
  · have hβn := n5_beta_contDiff (E := E7) abtIota isOpen_ball hstar (hGsm n)
    exact (((hβn.contDiffAt (isOpen_ball.mem_nhds hx)).const_smul ρ⁻¹).congr_of_eventuallyEq
      (hev x hx)).contDiffWithinAt
  · rw [((hev x hx).iteratedFDeriv ℝ j).self_of_nhds]
    have hcdβ : ContDiffAt ℝ j β x :=
      (n5_beta_contDiff (E := E7) abtIota isOpen_ball hstar (hGsm j)).contDiffAt (isOpen_ball.mem_nhds hx)
    rw [iteratedFDeriv_const_smul_apply' hcdβ, norm_smul, Real.norm_eq_abs, abs_of_pos hρi]
    have h : ‖iteratedFDeriv ℝ j β x‖ ≤ 1 * g + j * g := hβj j hj x hx
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have h3 : 1 * g + j * g ≤ 4 * g := by nlinarith [mul_le_mul_of_nonneg_right hjr hg0]
    calc ρ⁻¹ * ‖iteratedFDeriv ℝ j β x‖ ≤ ρ⁻¹ * (4 * g) := by gcongr; linarith
      _ = 4 * K1 * ρ * B := by rw [hg]; field_simp

end ArrNearN5
end Approx
end EinsteinSmallDiameter
