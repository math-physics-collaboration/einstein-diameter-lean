import EinsteinSmallDiameter.AHL2.CutoffLeaves
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Proofs of lemmas AN5, AN7, AN9, AN10 of `AnalysisLeaves.lean`
-/

open scoped ContDiff Manifold Topology
open Bundle MeasureTheory

namespace EinsteinSmallDiameter.AHL2.AnalysisAN5Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

theorem lieForm_val (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) :
    (lieForm G j β).val = TauCeti.mlieDerivForm (gen G j) β.val := by
  unfold lieForm
  rw [dif_pos (TauCeti.SmoothForm.mlieDerivForm_mem_smoothBundleForms β (GeomLeaves.gen_smooth G j))]

theorem interiorForm_val (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ (k + 1)) :
    (interiorForm G j β).val = TauCeti.RoughForm.interior (gen G j) β.val := by
  unfold interiorForm
  rw [dif_pos ((β.isSmoothForm.interior (GeomLeaves.gen_smooth G j)).mem_smoothBundleForms)]

/-- AN5. -/
theorem an5 (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hd : TauCeti.mextDerivₗ 𝓘₄ 2 β = 0) :
    lieForm G j β = TauCeti.mextDerivₗ 𝓘₄ 1 (interiorForm G j β) := by
  apply Subtype.ext
  rw [lieForm_val, TauCeti.mextDerivₗ_apply, interiorForm_val]
  have hcl : β.IsClosed := by
    rw [TauCeti.SmoothForm.isClosed_def]
    have := congrArg Subtype.val hd
    simpa using this
  exact TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior
    ((GeomLeaves.gen_smooth G j).mdifferentiable (by simp)) hcl

/-- AN7. -/
theorem an7 (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2)
    (hβ : Integrable (nsq β) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β) y
      ∂(TauCeti.riemannianVolume 𝓘₄ G.Y)) Filter.atTop (𝓝 0) := by
  have h0 : (0 : ℝ) = ∫ _y, (0 : ℝ) ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖nsq β y‖) ?_ ?_ hβ.norm ?_
  · exact Filter.Eventually.of_forall fun R ↦
      hβ.aestronglyMeasurable.indicator (measurableSet_le measurable_const G.r_continuous.measurable)
  · exact Filter.Eventually.of_forall fun R ↦ Filter.Eventually.of_forall fun y ↦ by
      by_cases h : R ≤ G.r y
      · simp [Set.indicator_of_mem (show y ∈ {y | R ≤ G.r y} from h)]
      · simp [Set.indicator_of_notMem (show y ∉ {y | R ≤ G.r y} from h)]
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (G.r y)] with R hR
    simp [Set.indicator_of_notMem (show y ∉ {y | R ≤ G.r y} from not_le.mpr hR)]

theorem nsq_continuous (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) : Continuous (nsq γ.val) :=
  (γ.isSmoothForm.contMDiff_alternatingFormInner γ.isSmoothForm).continuous

theorem integrand_cont {R : ℝ} (hR : 4 ≤ R) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) :
    Continuous (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) :=
  ((CutoffLeaves.cutoff_smooth G hR).continuous.pow 2).mul (nsq_continuous G γ)

theorem integrand_cs {R : ℝ} (hR : 4 ≤ R) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) :
    HasCompactSupport (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) := by
  have h := (CutoffLeaves.cutoff_props G hR).2.2.2
  have : (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) =
      (cutoff G R) * (fun y ↦ cutoff G R y * nsq γ.val y) := by
    funext y; simp [pow_two, mul_assoc]
  rw [this]
  exact h.mul_right

theorem integrand_nonneg (R : ℝ) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    0 ≤ cutoff G R y ^ 2 * nsq γ.val y :=
  mul_nonneg (sq_nonneg _) (TauCeti.alternatingFormInner_self_nonneg _)

theorem integrand_integrable {R : ℝ} (hR : 4 ≤ R) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) :
    Integrable (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) (TauCeti.riemannianVolume 𝓘₄ G.Y) :=
  (integrand_cont G hR γ).integrable_of_hasCompactSupport (integrand_cs G hR γ)

/-- AN9. -/
theorem an9 (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (h : ∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq γ.val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) = 0) : γ = 0 := by
  apply Subtype.ext
  funext y
  set R : ℝ := max 4 (G.r y) with hRdef
  have hR : 4 ≤ R := le_max_left _ _
  have hae := (integral_eq_zero_iff_of_nonneg (integrand_nonneg G R γ)
    (integrand_integrable G hR γ)).mp (h R hR)
  have hz : (fun y ↦ cutoff G R y ^ 2 * nsq γ.val y) = fun _ ↦ 0 :=
    (integrand_cont G hR γ).ae_eq_iff_eq (TauCeti.riemannianVolume 𝓘₄ G.Y) continuous_const |>.mp hae
  have h1 := congrFun hz y
  have hc : cutoff G R y = 1 := (CutoffLeaves.cutoff_props G hR).2.1 y (le_max_right _ _)
  simp only [hc, one_pow, one_mul] at h1
  exact TauCeti.alternatingFormInner_self_eq_zero.mp h1

/-- AN10. -/
theorem an10
    (htail : ∀ (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2), Integrable (nsq β) (TauCeti.riemannianVolume 𝓘₄ G.Y) →
      Filter.Tendsto (fun R : ℝ ↦ ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β) y
        ∂(TauCeti.riemannianVolume 𝓘₄ G.Y)) Filter.atTop (𝓝 0))
    (hen : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2), TauCeti.mextDerivₗ 𝓘₄ 2 β = 0 →
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
      Integrable (nsq β.val) (TauCeti.riemannianVolume 𝓘₄ G.Y) →
      ∃ K : ℝ, ∀ R : ℝ, 4 ≤ R →
        ∫ y, cutoff G R y ^ 2 * nsq (lieForm G j β).val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) ≤
          K * ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β.val) y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y))
    (hzero : ∀ γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2, (∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq γ.val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) = 0) → γ = 0)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (hd : TauCeti.mextDerivₗ 𝓘₄ 2 β = 0)
    (hδ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0)
    (hL2 : Integrable (nsq β.val) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    TauCeti.mlieDerivForm (gen G j) β.val = 0 := by
  set γ := lieForm G j β with hγ
  obtain ⟨K, hK⟩ := hen j β hd hδ hL2
  have hT := htail β.val hL2
  have hlim := hT.const_mul K
  rw [mul_zero] at hlim
  have hF : ∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq γ.val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) = 0 := by
    intro R hR
    apply le_antisymm _ (integral_nonneg (integrand_nonneg G R γ))
    refine ge_of_tendsto hlim ?_
    filter_upwards [Filter.eventually_ge_atTop R] with R' hR'
    refine le_trans (integral_mono (integrand_integrable G hR γ) (integrand_integrable G (hR.trans hR') γ) ?_)
      (hK R' (hR.trans hR'))
    intro y
    have h0 := (CutoffLeaves.cutoff_props G hR).1 y
    have h1 := CutoffLeaves.cutoff_mono G hR hR' y
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.1 h1 2)
      (TauCeti.alternatingFormInner_self_nonneg _)
  have h0 : γ = 0 := hzero γ hF
  have := lieForm_val G j β
  rw [← this, ← hγ, h0]
  rfl

end EinsteinSmallDiameter.AHL2.AnalysisAN5Aux1
