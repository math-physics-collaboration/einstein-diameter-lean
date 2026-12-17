import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB2
import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux4

/-!
# L3: radial-ray reading of `θ̃` with smallness, flow domain only on `τ ∈ [0,1]`

* `hiB_hFlow_scale`: if the flow of `hVec ξ` through `p` exists on `[0,1]` then `hFlow (a•ξ) p = flowOf (hVec ξ) a p` for `a` near `1`.
* `hiB_chartUp_ray`, `hiB_chart_theta`: the proofs of `abt_chartUp_ray`, `abt_chart_theta` with this weaker hypothesis.
* `hiB_theta_close`: `ρ⁻¹ Φ^*θ̃ = abxJ(coord 0) + ρ⁻¹ β` with `‖D^j(ρ⁻¹β)‖ ≤ 4K R³ (m̃ρ + E R)`, `j ≤ 3`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter MeasureTheory intervalIntegral Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

theorem hiB_hFlow_scale (I : ConstructionInput) (ξ : E6) (p : BulkCover I.D)
    (hdom : ∀ τ ∈ Icc (0 : ℝ) 1, (τ, p) ∈ TauCeti.flowDomain (hVec I ξ)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : ℝ, |a - 1| < δ → hFlow I (a • ξ) p = TauCeti.flowOf (hVec I ξ) a p := by
  have hv := abx_hVec_smooth1 I ξ
  have hJ : IsOpen {t : ℝ | (t, p) ∈ TauCeti.flowDomain (hVec I ξ)} :=
    (TauCeti.isOpen_flowDomain hv).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨η₀, hη₀, hth⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_thickening_subset_open hJ
    (fun t ht => hdom t ht)
  set η := min η₀ 1 with hη
  have hη0 : 0 < η := lt_min hη₀ one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hJη : ∀ τ : ℝ, -η < τ → τ < 1 + η → (τ, p) ∈ TauCeti.flowDomain (hVec I ξ) := by
    intro τ h1 h2
    have : τ ∈ Metric.thickening η₀ (Icc (0 : ℝ) 1) := by
      rw [Metric.mem_thickening_iff]
      have hmin : η ≤ η₀ := min_le_left _ _
      by_cases hneg : τ < 0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      by_cases hpos : 1 < τ
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [Real.dist_eq, abs_lt]; constructor <;> linarith⟩
      · exact ⟨τ, ⟨not_lt.1 hneg, not_lt.1 hpos⟩, by rw [dist_self]; exact hη₀⟩
    exact hth this
  refine ⟨η / 4, by positivity, fun a ha => ?_⟩
  have haa := abs_lt.1 ha
  have hcurve := TauCeti.isMIntegralCurveOn_flowOf hv p
  have hc := hcurve.comp_mul a
  rw [← abx_hVec_smul] at hc
  have hsub : Ioo (-(η / 4)) (1 + η / 4) ⊆ {t | t * a ∈ {t | (t, p) ∈ TauCeti.flowDomain (hVec I ξ)}} := by
    intro t ht
    have ht1 := ht.1; have ht2 := ht.2
    have ha1 : 1 - η / 4 < a := by linarith [haa.1]
    have ha2 : a < 1 + η / 4 := by linarith [haa.2]
    have ha0 : 0 < a := by linarith
    show (t * a, p) ∈ TauCeti.flowDomain (hVec I ξ)
    apply hJη
    · by_cases ht0 : 0 ≤ t
      · nlinarith [mul_nonneg ht0 ha0.le]
      · push_neg at ht0
        nlinarith
    · nlinarith
  have hc' := hc.mono hsub
  have hγ0 : (fun s => TauCeti.flowOf (hVec I ξ) s p) ((0 : ℝ) * a) = p := by simp
  have hv' := abx_hVec_smooth1 I (a • ξ)
  have key := hc'.eqOn_maximalIntegralCurve hv' (a := -(η / 4)) (b := 1 + η / 4)
    ⟨by linarith, by linarith⟩ hγ0
  rw [abx_hFlow_eq]
  have h1 := key (show (1 : ℝ) ∈ Ioo (-(η / 4)) (1 + η / 4) from ⟨by linarith, by linarith⟩)
  simpa [TauCeti.flowOf_apply, Function.comp] using h1

/-- Ray structure of `bulkChartUp` near `t = 1` (flow only on `[0,1]`). -/
theorem hiB_chartUp_ray (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (y : E7)
    (hdom : ∀ τ ∈ Icc (0 : ℝ) 1, (τ, p₀) ∈ TauCeti.flowDomain (hVec I (s • v16 y))) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, |t - 1| < δ → bulkChartUp I p₀ s (t • y) =
      rotB I (t * (s * E7.coord 0 y / I.P.gs)) (TauCeti.flowOf (hVec I (s • v16 y)) t p₀) := by
  obtain ⟨δ, hδ, hsc⟩ := hiB_hFlow_scale I (s • v16 y) p₀ hdom
  refine ⟨δ, hδ, fun t ht => ?_⟩
  unfold bulkChartUp
  have h16 : v16 (t • y) = t • v16 y := by
    ext i; simp [v16]
  have hc : E7.coord 0 (t • y) = t * E7.coord 0 y := by simp
  rw [h16, smul_comm s t, hc, hsc t ht]
  congr 2
  ring

/-- **The reading of `θ̃` in the bulk chart** (flow domain on `[0,1]` only). -/
theorem hiB_chart_theta (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) {r : ℝ}
    (hdom : ∀ y ∈ ball (0 : E7) r, ∀ τ ∈ Icc (0 : ℝ) 1, (τ, p₀) ∈ TauCeti.flowDomain (hVec I (s • v16 y)))
    (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I p₀ s) (ball 0 r)) {x : E7} (hx : x ∈ ball (0 : E7) r) (ξ : E7) :
    chartReading (bulkChartUp I p₀ s) (thetaCover I.D).val x ![ξ] = s * E7.coord 0 ξ +
      (abtBeta abtIota (chartReading (bulkChartUp I p₀ s) (TauCeti.mextDeriv (thetaCover I.D).val)) x) ![ξ] := by
  have hgs := I.P.gs_pos
  have hu : TauCeti.IsSmoothForm 𝓘₇ ∞ (thetaCover I.D).val := (TauCeti.isSmoothForm_def ∞ _).2 (thetaCover I.D).contMDiff
  have := abt_reading_decomp (bulkChartUp I p₀ s) hΦ (thetaCover I.D).val hu (s • E7.coord 0) ?_ hx ξ
  · simpa using this
  intro y hy
  obtain ⟨δ, hδ, hray⟩ := hiB_chartUp_ray I p₀ s y (hdom y hy)
  set Φ := bulkChartUp I p₀ s with hΦdef
  set γ : ℝ → BulkCover I.D := fun t' =>
    rotB I (t' * (s * E7.coord 0 y / I.P.gs)) (TauCeti.flowOf (hVec I (s • v16 y)) t' p₀) with hγ
  have hΦd : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y :=
    ((hΦ y hy).contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have hL : HasDerivAt (fun t' : ℝ => t' • y) y 1 := by simpa using (hasDerivAt_id' (1 : ℝ)).smul_const y
  have hLm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => t' • y) 1 :=
    (hL.differentiableAt).mdifferentiableAt
  have hLv : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => t' • y) 1 1 = y := by
    rw [mfderiv_eq_fderiv, hL.hasFDerivAt.fderiv]
    change (1 : ℝ) • y = y
    exact one_smul _ _
  have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => Φ (t' • y)) 1 1 = mfderiv 𝓘₇ 𝓘₇ Φ y y := by
    have hΦd' : MDifferentiableAt 𝓘₇ 𝓘₇ Φ ((fun t' : ℝ => t' • y) 1) := by simpa using hΦd
    have := congrArg (fun L => L (1 : ℝ)) (mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘₇) (I'' := 𝓘₇) (1 : ℝ) hΦd' hLm)
    refine this.trans ?_
    show mfderiv 𝓘₇ 𝓘₇ Φ ((fun t' : ℝ => t' • y) 1) (mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => t' • y) 1 1) = _
    rw [hLv]
    have key2 : ∀ z : E7, z = y → (mfderiv 𝓘₇ 𝓘₇ Φ z y : E7) = mfderiv 𝓘₇ 𝓘₇ Φ y y := by
      rintro z rfl; rfl
    exact key2 _ (one_smul ℝ y)
  have hev : (fun t' : ℝ => Φ (t' • y)) =ᶠ[nhds 1] γ := by
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) hδ] with t' ht'
    rw [Metric.mem_ball, Real.dist_eq] at ht'
    exact hray t' ht'
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ (fun t' : ℝ => Φ (t' • y)) 1 := (hev.mfderiv_eq).symm
  have hdm := hdom y hy 1 ⟨zero_le_one, le_rfl⟩
  have key := abt_ray_theta I (s • v16 y) p₀ (s * E7.coord 0 y / I.P.gs) hdm
  have hΦy : Φ y = γ 1 := by
    have := hray 1 (by simpa using hδ)
    simpa [hγ] using this
  have e : mfderiv 𝓘₇ 𝓘₇ Φ y y = mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 1 1 := (h1.symm).trans (congrArg (fun L => L (1 : ℝ)) h2.symm)
  rw [e, hΦy]
  have hk : (thetaCover I.D).val (γ 1) ![mfderiv 𝓘(ℝ, ℝ) 𝓘₇ γ 1 1] = I.P.gs * (s * E7.coord 0 y / I.P.gs) := by
    exact key
  rw [hk]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
  field_simp

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **L3.** Smallness of the reading of `θ̃` in a bulk chart on a ball of radius `r ≤ 1`. -/
theorem hiB_theta_close (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ R : ℝ, 1 ≤ R → ∀ (c : BulkCover (Is N).D) {r : ℝ}, 0 < r → r ≤ 1 →
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkChartUp (Is N) c ρ) (ball 0 r) →
      (∀ y ∈ ball (0 : E7) r, ∀ τ ∈ Icc (0 : ℝ) 1,
        (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y))) →
      (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p)) =
        abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) p) →
      (∀ q ∈ ball (0 : E7) r, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ q ∈ ball (0 : E7) r, ρ / (2 * R) ≤ varrho (Is N).P
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      ContDiffOn ℝ 3 (fun p => ρ⁻¹ • chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val p) (ball 0 r) ∧
      ∀ x ∈ ball (0 : E7) r, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j
        (fun p => ρ⁻¹ • chartReading (bulkChartUp (Is N) c ρ) (thetaCover (Is N).D).val p - abxJ (E7.coord 0)) x‖ ≤
        K * R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R) := by
  obtain ⟨K, N₀, hK0, hJ⟩ := hiB_G_jets hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨4 * K, max N₀ Ne, by positivity, fun N hN' ρ hρp hmρ R hR c r hr0 hr1 hΦM hdomτ hG hrm hvr => ?_⟩
  have hN : N₀ ≤ N := (le_max_left _ _).trans hN'
  obtain ⟨hε0, hε3, hE1⟩ := hε N ((le_max_right _ _).trans hN')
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
  have hJ' := hJ N hN ρ hρp hmρ R hR u isOpen_ball hq1 hrm hvr
  set g : ℝ := K * R ^ 3 * ρ * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R)
    with hg
  have hGb : ∀ x ∈ U, ∀ i ≤ 3, ‖iteratedFDeriv ℝ i G x‖ ≤ g := by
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
    (g := fun _ => g) hGb
  set β := abtBeta (E := E7) abtIota G with hβ
  set c'' : E7 [⋀^Fin 1]→L[ℝ] ℝ := abxJ (E7.coord 0) with hc''
  have hread : ∀ x ∈ U, ρ⁻¹ • chartReading Φr (thetaCover (Is N).D).val x = c'' + ρ⁻¹ • β x := by
    intro x hx
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv, ContinuousAlternatingMap.smul_apply, hiB_chart_theta (Is N) c ρ hdomτ hΦM hx (v 0)]
    simp only [hc'', ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, abxJ_apply,
      smul_eq_mul]
    field_simp
    rfl
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρp
  have hR0 : 0 < R := by linarith
  have hg0 : 0 ≤ g := by
    have : 0 ≤ Scales.mt (Is N).P := abx_mt_nonneg _
    rw [hg]
    have hE : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := by
      refine mul_nonneg hε0.le (Real.log_nonneg ?_)
      rw [le_div_iff₀ hε0]; linarith
    positivity
  have hbd : ∀ j ≤ 3, ∀ x ∈ U, ‖iteratedFDeriv ℝ j (fun y => ρ⁻¹ • β y) x‖ ≤ ρ⁻¹ * (r * g + j * g) := by
    intro j hj x hx
    have hcdβ : ContDiffAt ℝ 3 β x := hβc.contDiffAt (isOpen_ball.mem_nhds hx)
    rw [iteratedFDeriv_const_smul_apply' (hcdβ.of_le (by exact_mod_cast hj)), norm_smul, Real.norm_eq_abs,
      abs_of_pos hρi]
    have h : ‖iteratedFDeriv ℝ j β x‖ ≤ r * g + j * g := by
      exact hβj j hj x hx
    exact mul_le_mul_of_nonneg_left h hρi.le
  have hev : ∀ x ∈ U, (fun p => ρ⁻¹ • chartReading Φr (thetaCover (Is N).D).val p - c'') =ᶠ[nhds x]
      fun y => ρ⁻¹ • β y := fun x hx => by
    filter_upwards [isOpen_ball.mem_nhds hx] with p hp
    rw [hread p hp]; abel
  refine ⟨?_, fun x hx j hj => ?_⟩
  · intro x hx
    have hcd : ContDiffAt ℝ 3 (fun y => c'' + ρ⁻¹ • β y) x :=
      contDiffAt_const.add ((hβc.contDiffAt (isOpen_ball.mem_nhds hx)).const_smul ρ⁻¹)
    have hev' : (fun p => ρ⁻¹ • chartReading Φr (thetaCover (Is N).D).val p) =ᶠ[nhds x]
        fun y => c'' + ρ⁻¹ • β y := by
      filter_upwards [isOpen_ball.mem_nhds hx] with p hp using hread p hp
    exact (hcd.congr_of_eventuallyEq hev').contDiffWithinAt
  · rw [((hev x hx).iteratedFDeriv ℝ j).self_of_nhds]
    refine (hbd j hj x hx).trans ?_
    have hjr : (j : ℝ) ≤ 3 := by exact_mod_cast hj
    have h3 : r * g + j * g ≤ 4 * g := by
      nlinarith [mul_le_mul_of_nonneg_right hr1 hg0, mul_le_mul_of_nonneg_right hjr hg0]
    calc ρ⁻¹ * (r * g + j * g) ≤ ρ⁻¹ * (4 * g) := by gcongr
      _ = 4 * K * R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R) := by
        rw [hg]; field_simp

end Approx
end EinsteinSmallDiameter
