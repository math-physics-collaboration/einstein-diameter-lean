import EinsteinSmallDiameter.Existence.ChartSystem

/-!
# Helpers for `BlowupCoreSplit5` (3): finiteness of the `C^{2,α}` norm of a smooth function on a small
ball and local uniform equivalence of the metric of a positive 3-form (for `bcs5_admissible`).
Naming `bcs5a_*`.
-/
open scoped ContDiff Manifold NNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem bcs5a_le_mul_rpow {α : ℝ≥0} (hα : α ≤ 1) {d r : ℝ} (h0 : 0 ≤ d) (h2 : d ≤ 2 * r) :
    d ≤ max 1 (2 * r) * d ^ (α : ℝ) := by
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  rcases h0.eq_or_lt with rfl | hd
  · simpa using Real.rpow_nonneg le_rfl (α : ℝ)
  by_cases h1 : d ≤ 1
  · have : d ^ (1 : ℝ) ≤ d ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd h1 hα'
    rw [Real.rpow_one] at this
    calc d ≤ d ^ (α : ℝ) := this
      _ = 1 * d ^ (α : ℝ) := (one_mul _).symm
      _ ≤ max 1 (2 * r) * d ^ (α : ℝ) := by gcongr; exact le_max_left _ _
  · rw [not_le] at h1
    have h3 : 1 ≤ d ^ (α : ℝ) := Real.one_le_rpow h1.le (by positivity)
    calc d ≤ max 1 (2 * r) := h2.trans (le_max_right _ _)
      _ = max 1 (2 * r) * 1 := (mul_one _).symm
      _ ≤ max 1 (2 * r) * d ^ (α : ℝ) := by gcongr

theorem bcs5a_holder_le {α : ℝ≥0} (hα : α ≤ 1) {r m : ℝ} {f : E7 → F}
    (hf : DifferentiableOn ℝ f (ball 0 r)) (hm : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ f x‖ ≤ m) :
    eHolderNorm α ((ball (0 : E7) r).domRestrict f) ≤ ENNReal.ofReal (max 1 (2 * r) * m) := by
  have hdiff : ∀ x ∈ ball (0 : E7) r, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  refine holder_domRestrict_le fun x hx y hy => ?_
  have hmv := (convex_ball (0 : E7) r).norm_image_sub_le_of_norm_fderiv_le hdiff hm hy hx
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm x hx)
  have hd0 : 0 ≤ ‖x - y‖ := norm_nonneg _
  have hd2 : ‖x - y‖ ≤ 2 * r := by
    have := dist_triangle_right x y 0
    rw [dist_eq_norm] at this
    have h1 := mem_ball_zero_iff.1 hx; have h2 := mem_ball_zero_iff.1 hy
    simp only [dist_zero_right] at this
    linarith
  have key : ‖f x - f y‖ ≤ max 1 (2 * r) * m * ‖x - y‖ ^ (α : ℝ) := by
    calc ‖f x - f y‖ ≤ m * ‖x - y‖ := hmv
      _ ≤ m * (max 1 (2 * r) * ‖x - y‖ ^ (α : ℝ)) := by gcongr; exact bcs5a_le_mul_rpow hα hd0 hd2
      _ = _ := by ring
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
  rw [ENNReal.ofReal_rpow_of_nonneg hd0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal key

/-- The `C^{2,α}` norm of a function smooth on `B(0, r)` is finite on `B(0, c₀)`, `c₀ < r`. -/
theorem bcs5a_holder2_ne_top {α : ℝ≥0} (hα : α ≤ 1) {r c₀ : ℝ} (hc₀ : 0 < c₀) (hcr : c₀ < r)
    {f : E7 → F} (hf : ContDiffOn ℝ ∞ f (ball 0 r)) :
    holderENormOn 2 α (ball 0 c₀) f ≠ ⊤ := by
  have hK : closedBall (0 : E7) c₀ ⊆ ball 0 r := closedBall_subset_ball hcr
  have hbd : ∀ i : ℕ, ∃ B : ℝ, ∀ x ∈ closedBall (0 : E7) c₀, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
    intro i
    have hc : ContinuousOn (iteratedFDeriv ℝ i f) (ball 0 r) := by
      have := hf.continuousOn_iteratedFDerivWithin (m := i) (by exact_mod_cast le_top)
        isOpen_ball.uniqueDiffOn
      exact this.congr (fun x hx => (iteratedFDerivWithin_of_isOpen i isOpen_ball hx).symm)
    exact (isCompact_closedBall (0 : E7) c₀).exists_bound_of_continuousOn (hc.mono hK)
  obtain ⟨B0, h0⟩ := hbd 0
  obtain ⟨B1, h1⟩ := hbd 1
  obtain ⟨B2, h2⟩ := hbd 2
  obtain ⟨B3, h3⟩ := hbd 3
  set B : ℝ := max (max B0 B1) (max B2 B3) with hB
  have hB0 : 0 ≤ B := by
    refine le_trans (norm_nonneg _) (le_trans (h0 0 (mem_closedBall_self hc₀.le)) ?_)
    exact (le_max_left _ _).trans (le_max_left _ _)
  have hbound : ∀ i ≤ 3, ∀ x ∈ closedBall (0 : E7) c₀, ‖iteratedFDeriv ℝ i f x‖ ≤ B := by
    intro i hi x hx
    interval_cases i
    · exact (h0 x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
    · exact (h1 x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (h2 x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (h3 x hx).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hball : ball (0 : E7) c₀ ⊆ closedBall 0 c₀ := ball_subset_closedBall
  unfold holderENormOn
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · refine ne_top_of_le_ne_top (b := ∑ i ∈ Finset.range 3, ENNReal.ofReal B) ?_ ?_
    · exact ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.ofReal_ne_top)
    · refine Finset.sum_le_sum fun i hi => iSup₂_le fun x hx => ?_
      have hi' : i ≤ 3 := by have := Finset.mem_range.1 hi; omega
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hbound i hi' x (hball hx))
  · have hdiff0 : DifferentiableOn ℝ (iteratedFDerivWithin ℝ 2 f (ball 0 r)) (ball 0 r) :=
      hf.differentiableOn_iteratedFDerivWithin (m := 2) (by norm_cast) isOpen_ball.uniqueDiffOn
    have hdiff1 : DifferentiableOn ℝ (iteratedFDeriv ℝ 2 f) (ball 0 r) :=
      hdiff0.congr (fun x hx => (iteratedFDerivWithin_of_isOpen 2 isOpen_ball hx).symm)
    have hdiff : DifferentiableOn ℝ (iteratedFDeriv ℝ 2 f) (ball 0 c₀) :=
      hdiff1.mono (ball_subset_ball hcr.le)
    have hm : ∀ x ∈ ball (0 : E7) c₀, ‖fderiv ℝ (iteratedFDeriv ℝ 2 f) x‖ ≤ B := by
      intro x hx
      rw [norm_fderiv_iteratedFDeriv]
      exact hbound 3 le_rfl x (hball hx)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bcs5a_holder_le hα hdiff hm)
end

/-- Near a point where `f` is continuous with positive value, `f` stays positive with metric
uniformly equivalent to the Euclidean one (local frame + openness of invertibility). -/
theorem bcs5a_metric_local {f : E7 → Alt 3} (hcont : ContinuousAt f 0) (hpos0 : IsPositive (f 0)) :
    ∃ δ > 0, ∃ M : ℝ, 0 < M ∧ ∀ p ∈ ball (0 : E7) δ, IsPositive (f p) ∧ ∀ v : E7,
      M⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (f p) v‖ ^ 2 ∧ ‖frame (f p) v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
  obtain ⟨U, hU, F, hFc, hF⟩ := exists_local_frame hpos0
  have hfU : ∀ᶠ p in 𝓝 (0 : E7), f p ∈ U := hcont.preimage_mem_nhds hU
  have hFcont : ContinuousAt (fun p => F (f p)) 0 :=
    (hFc.continuousOn.continuousAt hU).comp hcont
  obtain ⟨A₀, hA₀, -⟩ := hF (f 0) (mem_of_mem_nhds hU)
  set c' : ℝ := ‖((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ + 1 with hc'
  have hc'1 : 1 ≤ c' := by have := norm_nonneg ((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7); linarith
  have hc'0 : 0 < c' := by linarith
  have hlow : ∀ v, ‖v‖ ≤ c' * ‖A₀ v‖ := by
    intro v
    have h1 : ‖A₀.symm (A₀ v)‖ ≤ ‖((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ * ‖A₀ v‖ :=
      ((A₀.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).le_opNorm _
    rw [ContinuousLinearEquiv.symm_apply_apply] at h1
    nlinarith [norm_nonneg (A₀ v)]
  have hev : ∀ᶠ p in 𝓝 (0 : E7), F (f p) ∈ ball (F (f 0)) (1 / (2 * c')) :=
    hFcont.eventually (ball_mem_nhds _ (div_pos one_pos (mul_pos two_pos hc'0)))
  obtain ⟨δ, hδ, hδb⟩ := Metric.eventually_nhds_iff_ball.1 (hfU.and hev)
  refine ⟨δ, hδ, max (4 * c' ^ 2) ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2), lt_max_of_lt_left (mul_pos (by norm_num) (pow_pos hc'0 2)), ?_⟩
  intro p hp
  obtain ⟨hpU, hpb⟩ := hδb p hp
  obtain ⟨A, hA, hAw⟩ := hF (f p) hpU
  refine ⟨⟨A, hAw⟩, fun v => ?_⟩
  have hfr : ‖frame (f p) v‖ = ‖A v‖ := by rw [hAw]; exact norm_frame_apply_eq A v
  rw [hfr]
  have hdist : ‖F (f p) - F (f 0)‖ < 1 / (2 * c') := by
    rw [← dist_eq_norm]; exact hpb
  have hAv : A v = F (f p) v := by rw [← hA]; rfl
  have hdv : ‖F (f p) v - A₀ v‖ ≤ 1 / (2 * c') * ‖v‖ := by
    have : (F (f p) - F (f 0)) v = F (f p) v - A₀ v := by rw [← hA₀]; rfl
    rw [← this]
    exact ((F (f p) - F (f 0)).le_opNorm v).trans (by gcongr)
  have hAv0 : ‖A₀ v‖ ≤ ‖A v‖ + ‖F (f p) v - A₀ v‖ := by
    rw [hAv]
    calc ‖A₀ v‖ = ‖F (f p) v - (F (f p) v - A₀ v)‖ := by congr 1; abel
      _ ≤ ‖F (f p) v‖ + ‖F (f p) v - A₀ v‖ := norm_sub_le _ _
  have hAv1 : ‖A v‖ ≤ ‖A₀ v‖ + ‖F (f p) v - A₀ v‖ := by
    rw [hAv]
    calc ‖F (f p) v‖ = ‖A₀ v + (F (f p) v - A₀ v)‖ := by congr 1; abel
      _ ≤ ‖A₀ v‖ + ‖F (f p) v - A₀ v‖ := norm_add_le _ _
  have hd2 : c' * ‖F (f p) v - A₀ v‖ ≤ ‖v‖ / 2 := by
    calc c' * ‖F (f p) v - A₀ v‖ ≤ c' * (1 / (2 * c') * ‖v‖) := by gcongr
      _ = ‖v‖ / 2 := by field_simp
  have hlo : ‖v‖ / (2 * c') ≤ ‖A v‖ := by
    rw [div_le_iff₀ (mul_pos two_pos hc'0)]
    have := hlow v
    nlinarith [norm_nonneg v, norm_nonneg (A v), norm_nonneg (F (f p) v - A₀ v)]
  have hup : ‖A v‖ ≤ (‖(A₀ : E7 →L[ℝ] E7)‖ + 1) * ‖v‖ := by
    have h1 : ‖A₀ v‖ ≤ ‖(A₀ : E7 →L[ℝ] E7)‖ * ‖v‖ := (A₀ : E7 →L[ℝ] E7).le_opNorm v
    have h2 : 1 / (2 * c') ≤ 1 := by
      rw [div_le_one (mul_pos two_pos hc'0)]; linarith
    have h3 : 1 / (2 * c') * ‖v‖ ≤ ‖v‖ := by
      calc 1 / (2 * c') * ‖v‖ ≤ 1 * ‖v‖ := by gcongr
        _ = ‖v‖ := one_mul _
    nlinarith
  have hM1 : (4 * c' ^ 2) ≤ max (4 * c' ^ 2) ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2) := le_max_left _ _
  have hM2 : ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2) ≤ max (4 * c' ^ 2) ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2) :=
    le_max_right _ _
  have hMpos : 0 < max (4 * c' ^ 2) ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2) :=
    lt_max_of_lt_left (mul_pos (by norm_num) (pow_pos hc'0 2))
  constructor
  · calc (max (4 * c' ^ 2) ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2))⁻¹ * ‖v‖ ^ 2
        ≤ (4 * c' ^ 2)⁻¹ * ‖v‖ ^ 2 := by
          gcongr
      _ = (‖v‖ / (2 * c')) ^ 2 := by field_simp; ring
      _ ≤ ‖A v‖ ^ 2 := by gcongr
  · calc ‖A v‖ ^ 2 ≤ ((‖(A₀ : E7 →L[ℝ] E7)‖ + 1) * ‖v‖) ^ 2 := by gcongr
      _ = (‖(A₀ : E7 →L[ℝ] E7)‖ + 1) ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ _ := by gcongr

end Existence
end EinsteinSmallDiameter
