import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux3
import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux4
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Helper material for `SolvInstL2Forms`, part 5

Finite-dimensional bounds for the dual-basis quadratic form, comparison of a set integral with
another integral under pointwise two-sided bounds, and `normVol` read in a chart.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal
open Bundle TauCeti MeasureTheory Filter Set
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace L2FormsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem exists_dualBasis_sq_bounds {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ (G →L[ℝ] ℝ)) :
    ∃ n₁ n₂ : ℝ, 0 < n₁ ∧ 0 < n₂ ∧ ∀ ξ : G,
      n₁ * ‖ξ‖ ^ 2 ≤ ∑ j, (b j ξ) ^ 2 ∧ ∑ j, (b j ξ) ^ 2 ≤ n₂ * ‖ξ‖ ^ 2 := by
  have hup : ∀ ξ : G, ∑ j, (b j ξ) ^ 2 ≤ (1 + ∑ j, ‖b j‖ ^ 2) * ‖ξ‖ ^ 2 := by
    intro ξ
    have : ∀ j, (b j ξ) ^ 2 ≤ ‖b j‖ ^ 2 * ‖ξ‖ ^ 2 := fun j => by
      rw [← mul_pow, ← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) ((b j).le_opNorm ξ) 2
    calc ∑ j, (b j ξ) ^ 2 ≤ ∑ j, ‖b j‖ ^ 2 * ‖ξ‖ ^ 2 := Finset.sum_le_sum fun j _ => this j
      _ = (∑ j, ‖b j‖ ^ 2) * ‖ξ‖ ^ 2 := by rw [Finset.sum_mul]
      _ ≤ _ := by nlinarith [sq_nonneg ‖ξ‖]
  have hpos : ∀ ξ : G, ξ ≠ 0 → 0 < ∑ j, (b j ξ) ^ 2 := by
    intro ξ hξ
    by_contra hle
    have h0 : ∑ j, (b j ξ) ^ 2 = 0 :=
      le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun j _ => sq_nonneg _)
    have hj : ∀ j, b j ξ = 0 := fun j =>
      pow_eq_zero_iff (two_ne_zero) |>.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (b j ξ)).1 h0 j (Finset.mem_univ j))
    have key : ∀ f ∈ Submodule.span ℝ (Set.range b), f ξ = 0 := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hj j
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ ξ (norm_ne_zero_iff.2 hξ)
    have hgs : g ξ = 0 := key g (by rw [b.span_eq]; trivial)
    rw [hgs] at hg
    exact hξ (norm_eq_zero.1 (by simpa using hg.symm))
  have hn2 : 0 < 1 + ∑ j, ‖b j‖ ^ 2 := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖b j‖); linarith
  by_cases hex : ∃ ξ : G, ‖ξ‖ = 1
  · obtain ⟨ξ₀, hξ₀⟩ := hex
    have hS : IsCompact (Metric.sphere (0 : G) 1) := isCompact_sphere _ _
    have hne : (Metric.sphere (0 : G) 1).Nonempty := ⟨ξ₀, by simpa using hξ₀⟩
    have hcont : Continuous fun ξ : G => ∑ j, (b j ξ) ^ 2 :=
      continuous_finsetSum _ fun j _ => ((b j).continuous).pow 2
    obtain ⟨p, hp, hmin⟩ := hS.exists_isMinOn hne hcont.continuousOn
    have hp0 : p ≠ 0 := by
      intro h; rw [h] at hp; simp at hp
    have hm : 0 < ∑ j, (b j p) ^ 2 := hpos p hp0
    refine ⟨∑ j, (b j p) ^ 2, 1 + ∑ j, ‖b j‖ ^ 2, hm, hn2, fun ξ => ⟨?_, hup ξ⟩⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
      have hu : (‖ξ‖⁻¹ • ξ) ∈ Metric.sphere (0 : G) 1 := by
        simp [norm_smul, hn.ne']
      have e : ∑ j, (b j ξ) ^ 2 = ‖ξ‖ ^ 2 * ∑ j, (b j (‖ξ‖⁻¹ • ξ)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne']
        ring
      rw [e]
      have := isMinOn_iff.1 hmin _ hu
      nlinarith [sq_nonneg ‖ξ‖]
  · refine ⟨1, 1 + ∑ j, ‖b j‖ ^ 2, one_pos, hn2, fun ξ => ⟨?_, hup ξ⟩⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · exfalso
      exact hex ⟨‖ξ‖⁻¹ • ξ, by simp [norm_smul, (norm_pos_iff.2 hξ).ne']⟩

/-- Two-sided bounds for `∑ⱼ (b_j ξ)²` against `‖ξ‖²` (generic fibre). -/
theorem exists_dualSq_bounds (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] :
    ∃ n₁ n₂ : ℝ, 0 < n₁ ∧ 0 < n₂ ∧ ∀ ξ : F,
      n₁ * ‖ξ‖ ^ 2 ≤ SolvOpsAux.dualSq F ξ ∧ SolvOpsAux.dualSq F ξ ≤ n₂ * ‖ξ‖ ^ 2 :=
  exists_dualBasis_sq_bounds (Module.finBasis ℝ (F →L[ℝ] ℝ))

/-- Two-sided comparison of a set integral of `a` with the integral of `b`. -/
theorem integral_compare {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} {T : Set E} (hT : MeasurableSet T) {a b : E → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hb0 : ∀ y, 0 ≤ b y) (hbint : Integrable b μ) (hbT : ∀ y ∉ T, b y = 0)
    (ha : ContinuousOn a T) (hpt : ∀ y ∈ T, c₁ * b y ≤ a y ∧ a y ≤ c₂ * b y) :
    c₁ * ∫ y, b y ∂μ ≤ ∫ y in T, a y ∂μ ∧ ∫ y in T, a y ∂μ ≤ c₂ * ∫ y, b y ∂μ := by
  have hbT' : ∫ y in T, b y ∂μ = ∫ y, b y ∂μ := setIntegral_eq_integral_of_forall_compl_eq_zero hbT
  have hbI : IntegrableOn b T μ := hbint.integrableOn
  have haI : IntegrableOn a T μ := by
    refine Integrable.mono' (hbI.const_mul c₂) (ha.aestronglyMeasurable hT) ?_
    filter_upwards [ae_restrict_mem hT] with y hy
    obtain ⟨h1, h2⟩ := hpt y hy
    have : 0 ≤ a y := le_trans (mul_nonneg hc₁ (hb0 y)) h1
    rw [Real.norm_eq_abs, abs_of_nonneg this]; exact h2
  constructor
  · rw [← hbT', ← integral_const_mul]
    exact setIntegral_mono_on (hbI.const_mul c₁) haI hT fun y hy => (hpt y hy).1
  · rw [← hbT', ← integral_const_mul]
    exact setIntegral_mono_on haI (hbI.const_mul c₂) hT fun y hy => (hpt y hy).2

/-- **`normVol` in a chart.** -/
theorem normVol_chart (D : G2Datum) (α : D.M) :
    ∃ ρ : E7 → ℝ, ContinuousOn ρ (extChartAt 𝓘₇ α).target ∧
      (∀ y ∈ (extChartAt 𝓘₇ α).target, 0 < ρ y) ∧
      ∀ h : D.M → ℝ, ContinuousOn h (extChartAt 𝓘₇ α).source →
        (∀ z ∉ (extChartAt 𝓘₇ α).source, h z = 0) →
        ∫ z, h z.ofWithMetric ∂Models.normVol D =
          ∫ y in (extChartAt 𝓘₇ α).target, ρ y • h ((extChartAt 𝓘₇ α).symm y) ∂volume := by
  let M' := TauCeti.WithMetric (Assembly.formMetric D)
  let z₀ : M' := TauCeti.WithMetric.toWithMetric (Assembly.formMetric D) α
  have hpd := TauCeti.isPositiveDensityMeasure_riemannianVolume (I := 𝓘₇) (M := M')
  obtain ⟨w, hwc, hw0, hw⟩ := hpd.exists_density z₀ volume
  have : Nonempty M' := ⟨z₀⟩
  have hopen : (TauCeti.riemannianVolume 𝓘₇ M').IsOpenPosMeasure :=
    TauCeti.isOpenPosMeasure_riemannianVolume (I := 𝓘₇) (M := M')
  have hpos : TauCeti.riemannianVolume 𝓘₇ M' Set.univ ≠ 0 :=
    (isOpen_univ.measure_pos _ Set.univ_nonempty).ne'
  have hfin : TauCeti.riemannianVolume 𝓘₇ M' Set.univ ≠ (⊤ : ℝ≥0∞) :=
    (isCompact_univ.measure_lt_top).ne
  set κ : ℝ≥0∞ := (TauCeti.riemannianVolume 𝓘₇ M' Set.univ)⁻¹ with hκ
  have hκpos : 0 < κ.toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hfin) (ENNReal.inv_ne_top.2 hpos)
  refine ⟨fun y => κ.toReal * w y, continuousOn_const.mul hwc,
    fun y hy => mul_pos hκpos (hw0 y hy), fun h hc h0 => ?_⟩
  have hF : ContinuousOn (fun z : M' => h z.ofWithMetric) (extChartAt 𝓘₇ z₀).source :=
    hc.comp (TauCeti.WithMetric.homeomorph (Assembly.formMetric D)).continuous.continuousOn
      (fun z hz => hz)
  have hF0 : ∀ z ∉ (extChartAt 𝓘₇ z₀).source, (fun z : M' => h z.ofWithMetric) z = 0 :=
    fun z hz => h0 _ hz
  have key := TauCeti.integral_eq_setIntegral_smul_extChartAt_symm (μ := TauCeti.riemannianVolume 𝓘₇ M')
    (x := z₀) (ν := volume) hwc (fun y hy => (hw0 y hy).le) hw hF hF0
  unfold Models.normVol
  rw [integral_smul_measure, key, ← hκ, ← integral_smul]
  refine setIntegral_congr_fun (isOpen_extChartAt_target α).measurableSet fun y _ => ?_
  simp only [smul_eq_mul]
  rw [mul_assoc]
  rfl

end L2FormsAux
end Existence
end EinsteinSmallDiameter
