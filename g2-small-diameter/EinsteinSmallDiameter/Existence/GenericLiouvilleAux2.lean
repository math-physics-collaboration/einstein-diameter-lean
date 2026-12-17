import EinsteinSmallDiameter.Existence.GenericLiouvilleAux1
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Aux for the Liouville theorem: smooth cut-offs adapted to the distance function

For every set `L` and `s > 0` there is a smooth `χ`, `0 ≤ χ ≤ 1`, vanishing where `d_L ≤ s`,
equal to `1` where `d_L ≥ 3s`, with `‖∇χ‖ ≤ K/s` (`K` depending only on the dimension):
`χ = ρ_s ⋆ 1_{d_L > 2s}` for a scaled mollifier `ρ_s`.
-/

open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace ContDiff Convolution

namespace EinsteinSmallDiameter.Existence

/-- Scaled mollifier. -/
noncomputable def rhoS {n : ℕ} (r : Eu n → ℝ) (s : ℝ) (t : Eu n) : ℝ :=
  ((s ^ n)⁻¹) * r (s⁻¹ • t)

theorem exists_mollifier (n : ℕ) :
    ∃ (r : Eu n → ℝ) (G : ℝ), ContDiff ℝ ∞ r ∧ HasCompactSupport r ∧ (∀ t, 0 ≤ r t) ∧
      (∀ t, 1 ≤ ‖t‖ → r t = 0) ∧ ∫ t, r t = 1 ∧ 0 ≤ G ∧ ∀ t, ‖fderiv ℝ r t‖ ≤ G := by
  let f : ContDiffBump (0 : Eu n) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hcd : ContDiff ℝ ∞ (f.normed volume) := f.contDiff_normed
  have hcs : HasCompactSupport (f.normed volume) := f.hasCompactSupport_normed
  obtain ⟨C, hC⟩ := ((hcd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv ℝ))
  refine ⟨f.normed volume, max C 0, hcd, hcs, f.nonneg_normed, ?_, f.integral_normed,
    le_max_right _ _, fun t => (hC t).trans (le_max_left _ _)⟩
  intro t ht
  by_contra h
  have : t ∈ Function.support (f.normed volume) := h
  rw [f.support_normed_eq] at this
  have h1 : ‖t‖ < 1 := by simpa [f] using this
  linarith

theorem rhoS_props {n : ℕ} {r : Eu n → ℝ} {G : ℝ} (hr : ContDiff ℝ ∞ r) (hcs : HasCompactSupport r)
    (hr0 : ∀ t, 0 ≤ r t) (hr1 : ∀ t, 1 ≤ ‖t‖ → r t = 0) (hint : ∫ t, r t = 1) (hG0 : 0 ≤ G)
    (hG : ∀ t, ‖fderiv ℝ r t‖ ≤ G) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (rhoS r s) ∧ HasCompactSupport (rhoS r s) ∧ (∀ t, 0 ≤ rhoS r s t) ∧
      (∀ t, s ≤ ‖t‖ → rhoS r s t = 0) ∧ ∫ t, rhoS r s t = 1 ∧
      (∀ t, ‖fderiv ℝ (rhoS r s) t‖ ≤ (s ^ n)⁻¹ * (G * s⁻¹)) ∧
      (∀ t, s < ‖t‖ → fderiv ℝ (rhoS r s) t = 0) := by
  have hsn : 0 < s ^ n := pow_pos hs n
  have hzero : ∀ t, s ≤ ‖t‖ → rhoS r s t = 0 := by
    intro t ht
    unfold rhoS
    rw [hr1 _ (by rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le]; rw [inv_mul_eq_div, le_div_iff₀ hs]; linarith), mul_zero]
  have hsm : ContDiff ℝ ∞ (rhoS r s) :=
    contDiff_const.mul (hr.comp (contDiff_const_smul s⁻¹))
  have hcs' : HasCompactSupport (rhoS r s) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Eu n) s) fun x hx => ?_
    refine hzero x ?_
    rw [mem_closedBall, dist_zero_right] at hx; exact (not_le.1 hx).le
  refine ⟨hsm, hcs', fun t => mul_nonneg (by positivity) (hr0 _), hzero, ?_, ?_, ?_⟩
  · unfold rhoS
    rw [integral_const_mul, Measure.integral_comp_smul (μ := volume) (fun t => r t) s⁻¹, hint]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, mul_one, inv_pow, inv_inv]
    rw [abs_of_pos hsn, inv_mul_cancel₀ hsn.ne']
  · intro t
    have h1 : HasFDerivAt (fun t : Eu n => r (s⁻¹ • t))
        ((fderiv ℝ r (s⁻¹ • t)).comp (s⁻¹ • ContinuousLinearMap.id ℝ (Eu n))) t :=
      ((hr.differentiable (by simp)) (s⁻¹ • t)).hasFDerivAt.comp t
        ((hasFDerivAt_id t).const_smul s⁻¹)
    have h2 := (h1.const_mul ((s ^ n)⁻¹)).fderiv
    unfold rhoS
    rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine mul_le_mul (hG _) ?_ (norm_nonneg _) hG0
    refine (norm_smul_le s⁻¹ (ContinuousLinearMap.id ℝ (Eu n))).trans ?_
    rw [norm_inv, Real.norm_of_nonneg hs.le]
    calc s⁻¹ * ‖ContinuousLinearMap.id ℝ (Eu n)‖ ≤ s⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (by positivity)
      _ = s⁻¹ := mul_one _
  · intro t ht
    have : rhoS r s =ᶠ[nhds t] fun _ => 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_norm |>.mem_nhds ht] with y hy
      exact hzero y (le_of_lt hy)
    rw [this.fderiv_eq]; simp

theorem exists_cutoff (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : Set (Eu n)) (s : ℝ), 0 < s →
    ∃ χ : Eu n → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x, infDist x L ≤ s → χ x = 0) ∧ (∀ x, 3 * s ≤ infDist x L → χ x = 1) ∧
      (∀ x, ‖fderiv ℝ χ x‖ ≤ K / s) ∧
      (∀ x, (infDist x L < s ∨ 3 * s < infDist x L) → fderiv ℝ χ x = 0) := by
  obtain ⟨r, G, hr, hrcs, hr0, hr1, hrint, hG0, hG⟩ := exists_mollifier n
  refine ⟨G * (volume (ball (0 : Eu n) 1)).toReal, by positivity, ?_⟩
  intro L s hs
  obtain ⟨hsm, hcs', hρ0, hρz, hρint, hρd, hρdz⟩ := rhoS_props hr hrcs hr0 hr1 hrint hG0 hG hs
  set ρ := rhoS r s with hρ
  set A : Set (Eu n) := {y | 2 * s < infDist y L} with hA
  have hAm : MeasurableSet A := (isOpen_lt continuous_const (continuous_infDist_pt L)).measurableSet
  set g : Eu n → ℝ := A.indicator (fun _ => (1 : ℝ)) with hg
  have hgl : LocallyIntegrable g volume := (locallyIntegrable_const (1 : ℝ)).indicator hAm
  have hgm : Measurable g := measurable_const.indicator hAm
  have hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := by
    intro y; by_cases h : y ∈ A <;> simp [hg, h]
  have hρi : Integrable ρ := hsm.continuous.integrable_of_hasCompactSupport hcs'
  have hint : ∀ x, Integrable (fun t => ρ t • g (x - t)) := by
    intro x
    refine Integrable.mono' hρi ?_ (Eventually.of_forall fun t => ?_)
    · exact (hsm.continuous.measurable.smul (hgm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [smul_eq_mul, norm_mul, Real.norm_of_nonneg (hρ0 t), Real.norm_of_nonneg (hg01 _).1]
      exact mul_le_of_le_one_right (hρ0 t) (hg01 _).2
  set χ := ρ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g with hχdef
  have hχ : ∀ x, χ x = ∫ t, ρ t • g (x - t) := fun x => by
    rw [hχdef, convolution_def]; rfl
  have hzero : ∀ x, infDist x L ≤ s → χ x = 0 := by
    intro x hx
    rw [hχ]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : s ≤ ‖t‖
    · simp [hρz t ht]
    · push Not at ht
      have : x - t ∉ A := by
        simp only [hA, mem_setOf_eq, not_lt]
        have := infDist_le_infDist_add_dist (s := L) (x := x - t) (y := x)
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg] at this
        linarith
      simp [hg, this]
  have hone : ∀ x, 3 * s ≤ infDist x L → χ x = 1 := by
    intro x hx
    rw [hχ, ← hρint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    by_cases ht : s ≤ ‖t‖
    · simp [hρz t ht]
    · push Not at ht
      have : x - t ∈ A := by
        simp only [hA, mem_setOf_eq]
        have := infDist_le_infDist_add_dist (s := L) (x := x) (y := x - t)
        rw [dist_eq_norm, sub_sub_cancel] at this
        linarith
      simp [hg, this]
  refine ⟨χ, hcs'.contDiff_convolution_left _ hsm hgl, fun x => ⟨?_, ?_⟩, hzero, hone, ?_, ?_⟩
  · rw [hχ]; exact integral_nonneg fun t => by
      rw [smul_eq_mul]; exact mul_nonneg (hρ0 t) (hg01 _).1
  · rw [hχ, ← hρint]
    refine integral_mono (hint x) hρi fun t => ?_
    rw [smul_eq_mul]; exact mul_le_of_le_one_right (hρ0 t) (hg01 _).2
  · intro x
    have hd := hcs'.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (hsm.of_le (by simp)) hgl x
    rw [hd.fderiv, convolution_def]
    set c := (s ^ n)⁻¹ * (G * s⁻¹) with hc
    have hc0 : 0 ≤ c := by positivity
    have hpt : ∀ t, ‖((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eu n)) (fderiv ℝ ρ t) (g (x - t))‖
        ≤ (closedBall (0 : Eu n) s).indicator (fun _ => c) t := by
      intro t
      have h1 : ‖((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Eu n)) (fderiv ℝ ρ t) (g (x - t))‖
          ≤ ‖fderiv ℝ ρ t‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simp only [ContinuousLinearMap.precompL_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [norm_mul, Real.norm_of_nonneg (hg01 (x - t)).1]
        calc ‖fderiv ℝ ρ t v‖ * g (x - t) ≤ ‖fderiv ℝ ρ t v‖ * 1 :=
              mul_le_mul_of_nonneg_left (hg01 _).2 (norm_nonneg _)
          _ = ‖fderiv ℝ ρ t v‖ := mul_one _
          _ ≤ ‖fderiv ℝ ρ t‖ * ‖v‖ := (fderiv ℝ ρ t).le_opNorm v
      by_cases ht : t ∈ closedBall (0 : Eu n) s
      · rw [indicator_of_mem ht]; exact h1.trans (hρd t)
      · rw [indicator_of_notMem ht]
        have : s < ‖t‖ := by
          rw [mem_closedBall, dist_zero_right, not_le] at ht; exact ht
        exact h1.trans (by rw [hρdz t this, norm_zero])
    have hib : Integrable ((closedBall (0 : Eu n) s).indicator (fun _ => c)) :=
      (integrableOn_const (measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
    refine (norm_integral_le_of_norm_le hib (Eventually.of_forall hpt)).trans ?_
    rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    rw [measureReal_def, Measure.addHaar_closedBall _ _ hs.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [finrank_euclideanSpace_fin]
    rw [hc]
    have hsn : 0 < s ^ n := pow_pos hs n
    field_simp
    exact le_of_eq (by ring)
  · intro x hx
    rcases hx with hx | hx
    · have : χ =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [(isOpen_lt (continuous_infDist_pt L) continuous_const).mem_nhds hx]
          with y hy using hzero y (le_of_lt hy)
      rw [this.fderiv_eq]; simp
    · have : χ =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_const (continuous_infDist_pt L)).mem_nhds hx]
          with y hy using hone y (le_of_lt hy)
      rw [this.fderiv_eq]; simp

end EinsteinSmallDiameter.Existence
