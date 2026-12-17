import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC4
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAux1
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmoothAux1
import EinsteinSmallDiameter.Approx.AtlasPartsAux3

/-!
# Reading lemmas, L7 part 1: translation and chart-package lemmas

* `hiC_holder1c`, `hiC_holder_shift`, `hiC_holder_shift_zero`: Hölder norms on `B(v, r)` of a translate from `C²` (resp. `C¹`)
  sup bounds on `B(0, r)`.
* `hiC_reading_shift`: `chartReading (Φ(· − v)) u p = chartReading Φ u (p − v)`.
* `hiC_chart_pkg`: flow domain on `[0,1]`, smoothness, base identity and `rmin` lower bound of the chart `bulkChartUp c_v s` on
  `B(0, r)` from a margin `c ≤ s·dist(v + t y, L_all)`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `C^{1,1/2}` norm of `f` on a ball of radius `≤ 1` around any centre from sup bounds of `f, Df, D²f`. -/
theorem hiC_holder1c {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {c : E7} {r : ℝ} (hr : r ≤ 1)
    (hf : ContDiffOn ℝ 2 f (ball c r)) {b0 b1 b2 : ℝ}
    (h0 : ∀ x ∈ ball c r, ‖f x‖ ≤ b0) (h1 : ∀ x ∈ ball c r, ‖fderiv ℝ f x‖ ≤ b1)
    (h2 : ∀ x ∈ ball c r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ b2) :
    holderENormOn 1 α₀ (ball c r) f ≤ ENNReal.ofReal b0 + ENNReal.ofReal b1 + ENNReal.ofReal (2 * b2) := by
  have hdiff1 : ∀ x ∈ ball c r, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine holderENormOn_one_le_of_bounds (a := b0) (b := b1) (L := 2 * b2) h0 h1 ?_
  by_cases hne : (ball c r).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hb2 : 0 ≤ b2 := (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (h2 x hx)
    refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hmv := (convex_ball c r).norm_image_sub_le_of_norm_fderiv_le hdiff1 h2 hq hp
    rw [dist_eq_norm, dist_eq_norm]
    have hpq : ‖p - q‖ ≤ 2 := by
      have h1' := mem_ball_iff_norm.1 hp
      have h2' := mem_ball_iff_norm.1 hq
      calc ‖p - q‖ = ‖(p - c) - (q - c)‖ := by congr 1; abel
        _ ≤ ‖p - c‖ + ‖q - c‖ := norm_sub_le _ _
        _ ≤ 2 := by linarith
    have hα : ‖p - q‖ ≤ 2 * ‖p - q‖ ^ ((α₀ : ℝ≥0) : ℝ) := by
      have hα0 : ((α₀ : ℝ≥0) : ℝ) = 1 / 2 := by
        unfold α₀; norm_num
      rw [hα0]
      have hn := norm_nonneg (p - q)
      have hsq : ‖p - q‖ ^ ((1 : ℝ) / 2) = Real.sqrt ‖p - q‖ := (Real.sqrt_eq_rpow _).symm
      rw [hsq]
      have hs := Real.sq_sqrt hn
      have hs0 := Real.sqrt_nonneg ‖p - q‖
      have hs2 : Real.sqrt ‖p - q‖ ≤ 2 := by
        nlinarith [Real.sqrt_nonneg ‖p - q‖]
      nlinarith
    calc ‖fderiv ℝ f p - fderiv ℝ f q‖ ≤ b2 * ‖p - q‖ := hmv
      _ ≤ b2 * (2 * ‖p - q‖ ^ ((α₀ : ℝ≥0) : ℝ)) := mul_le_mul_of_nonneg_left hα hb2
      _ = 2 * b2 * ‖p - q‖ ^ ((α₀ : ℝ≥0) : ℝ) := by ring
  · rw [not_nonempty_iff_eq_empty.1 hne]
    exact holderOnWith_empty _ _ _

/-- Jets of a translate. -/
theorem hiC_shift_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E7 → F) (v p : E7) :
    ‖fderiv ℝ (fun q => f (q - v)) p‖ = ‖fderiv ℝ f (p - v)‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), iteratedFDeriv_comp_sub, norm_iteratedFDeriv_one]

theorem hiC_shift_fderiv2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E7 → F) (v p : E7) :
    ‖fderiv ℝ (fderiv ℝ (fun q => f (q - v))) p‖ = ‖fderiv ℝ (fderiv ℝ f) (p - v)‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv, iteratedFDeriv_comp_sub,
    ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

/-- **Translation of the `C^{1,1/2}` bound.** -/
theorem hiC_holder_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {v : E7} {r : ℝ}
    (hr : r ≤ 1) (hf : ContDiffOn ℝ 2 f (ball 0 r)) {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ x ∈ ball (0 : E7) r, ‖f x‖ ≤ b) (h1 : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ f x‖ ≤ b)
    (h2 : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ b) :
    holderENormOn 1 α₀ (ball v r) (fun p => f (p - v)) ≤ ENNReal.ofReal (4 * b) := by
  have hmem : ∀ p ∈ ball v r, p - v ∈ ball (0 : E7) r := fun p hp => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hp
  have hcd : ContDiffOn ℝ 2 (fun p => f (p - v)) (ball v r) :=
    hf.comp (contDiffOn_id.sub contDiffOn_const) (fun p hp => hmem p hp)
  have key := hiC_holder1c (c := v) hr hcd (b0 := b) (b1 := b) (b2 := b)
    (fun p hp => h0 _ (hmem p hp))
    (fun p hp => by rw [hiC_shift_fderiv]; exact h1 _ (hmem p hp))
    (fun p hp => by rw [hiC_shift_fderiv2]; exact h2 _ (hmem p hp))
  refine key.trans ?_
  rw [← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Translation of the `C^{1,0}` bound.** -/
theorem hiC_holder_shift_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {v : E7} {r : ℝ}
    {b : ℝ} (hb : 0 ≤ b) (h0 : ∀ x ∈ ball (0 : E7) r, ‖f x‖ ≤ b) (h1 : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ f x‖ ≤ b) :
    holderENormOn 1 0 (ball v r) (fun p => f (p - v)) ≤ ENNReal.ofReal (4 * b) := by
  have hmem : ∀ p ∈ ball v r, p - v ∈ ball (0 : E7) r := fun p hp => by
    rw [mem_ball_zero_iff, ← dist_eq_norm]; exact mem_ball.1 hp
  have key := hiC_holder1_zero (f := fun p => f (p - v)) (s := ball v r) (b0 := b) (b1 := b)
    (fun p hp => h0 _ (hmem p hp)) (fun p hp => by rw [hiC_shift_fderiv]; exact h1 _ (hmem p hp))
  refine key.trans ?_
  rw [← ENNReal.ofReal_add hb hb, ← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Reading through a translated chart. -/
theorem hiC_reading_shift {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ} (Φ : E7 → M)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ k) (v p : E7) (hΦ : MDifferentiableAt 𝓘₇ 𝓘₇ Φ (p - v)) :
    chartReading (fun q => Φ (q - v)) u p = chartReading Φ u (p - v) := by
  unfold chartReading
  have hsub : MDifferentiableAt 𝓘₇ 𝓘₇ (fun q : E7 => q - v) p :=
    mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.sub_const v)
  have h1 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) p hΦ hsub
  have h2 : mfderiv 𝓘₇ 𝓘₇ (fun q : E7 => q - v) p = ContinuousLinearMap.id ℝ E7 := by
    rw [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_id']
    rfl
  have h3 : mfderiv 𝓘₇ 𝓘₇ (fun q => Φ (q - v)) p = mfderiv 𝓘₇ 𝓘₇ Φ (p - v) := by
    have : (fun q => Φ (q - v)) = Φ ∘ (fun q : E7 => q - v) := rfl
    rw [this, h1, h2]; rfl
  rw [h3]

/-- **The chart package.** For the chart `bulkChartUp I c_v s` on `B(0, r)`: if `c > R_P` and
`c ≤ s · dist(v + t y, L_all)` for `‖y‖ < r`, `t ∈ [0,1]`, then the flow exists on `[0,1]`, the chart is smooth, the base is `abxBase`
and `s · dist(v + q, L_all) ≤ rmin` of the base point. -/
theorem hiC_chart_pkg (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (hs : 0 < s) (v : E7) {r c : ℝ}
    (hcR : I.P.R < c)
    (hmar : ∀ y : E7, ‖y‖ < r → ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ s * infDist (v + t • y) (whL I.P (bulkProj I.D p₀) s)) :
    (∀ y ∈ ball (0 : E7) r, ∀ τ ∈ Icc (0 : ℝ) 1,
      (τ, mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y))) ∧
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ (bulkChartUp I (mdlCentre I p₀ s v) s) (ball 0 r) ∧
    (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s p)) =
      abxBase I.P s (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) p) ∧
    (∀ q ∈ ball (0 : E7) r, s * infDist (v + q) (whL I.P (bulkProj I.D p₀) s) ≤
      rmin I.P.L2 I.P.L3 I.P.LT (toE6.symm (abxBase I.P s (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) q))) := by
  have hall : ∀ y ∈ ball (0 : E7) r,
      ((1 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y)) ∧
      WhBase I.P (bulkProj I.D p₀) (bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s y)) s (v + y) := by
    intro y hy
    have hy' : ‖y‖ < r := mem_ball_zero_iff.1 hy
    have h := whx_chart_base I p₀ s hs v (v + y) c hcR (fun t ht => by
      rw [add_sub_cancel_left]; exact hmar y hy' t ht)
    rw [add_sub_cancel_left] at h
    exact h
  have hdom : ∀ y ∈ ball (0 : E7) r, ∀ τ ∈ Icc (0 : ℝ) 1,
      (τ, mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y)) := by
    intro y hy τ hτ
    have hv1 := abx_hVec_smooth1 I (s • v16 y)
    have hJc := TauCeti.ordConnected_setOf_mem_flowDomain (hVec I (s • v16 y)) (mdlCentre I p₀ s v)
    have h0 : ((0 : ℝ), mdlCentre I p₀ s v) ∈ TauCeti.flowDomain (hVec I (s • v16 y)) :=
      TauCeti.mem_flowDomain_zero hv1 _
    exact hJc.out h0 (hall y hy).1 hτ
  refine ⟨hdom, ?_, ?_, ?_⟩
  · intro p hp
    have := abx_chart_smoothAt I (mdlCentre I p₀ s v) s (w := fun x => x) contDiff_id (v₀ := p) (hall p hp).1
    exact this.contMDiffWithinAt
  · intro p hp
    exact abx_chartUp_base I _ s p (hall p hp).1
  · intro q hq
    have hb := abx_chartUp_base I (mdlCentre I p₀ s v) s q (hall q hq).1
    have e : toE6.symm (abxBase I.P s (toE6 (bulkProj I.D (mdlCentre I p₀ s v))) q) =
        bulkProj I.D (bulkChartUp I (mdlCentre I p₀ s v) s q) := by
      rw [← hb, Equiv.symm_apply_apply]
    rw [e]
    exact whx_lower I.P _ _ s hs _ (hall q hq).2

end Approx
end EinsteinSmallDiameter
