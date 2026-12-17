import EinsteinSmallDiameter.Approx.AtlasBulkCoverTail

/-!
# Reading lemmas, L6 part 1: smallness composition, orders `≤ 2`

* `hiC_holder1`: `C^{1,α₀}` norm on a ball of radius `≤ 1` from sup bounds of `f, Df, D²f`.
* `hiC_comp_small`: if `a − a₀` is small in `C²` (value, `Da`, `D²a ≤ η ≤ 1`) with values in a ball of radius `1` around `a₀`,
  then `g ∘ a − g a₀` is `≤ C η` in `C²` (`C` depends on `g`, `a₀` only).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

set_option synthInstance.maxHeartbeats 400000
set_option maxSynthPendingDepth 3

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- `C^{1,1/2}` norm of a ball of radius `≤ 1` from sup bounds of `f`, `Df`, `D²f` (mean value inequality). -/
theorem hiC_holder1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E7 → F} {r : ℝ} (hr : r ≤ 1)
    (hf : ContDiffOn ℝ 2 f (ball 0 r)) {b0 b1 b2 : ℝ}
    (h0 : ∀ x ∈ ball (0 : E7) r, ‖f x‖ ≤ b0) (h1 : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ f x‖ ≤ b1)
    (h2 : ∀ x ∈ ball (0 : E7) r, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ b2) :
    holderENormOn 1 α₀ (ball 0 r) f ≤ ENNReal.ofReal b0 + ENNReal.ofReal b1 + ENNReal.ofReal (2 * b2) := by
  have hb2 : 0 ≤ b2 ∨ ball (0 : E7) r = ∅ := by
    by_cases hne : (ball (0 : E7) r).Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact Or.inl ((norm_nonneg (fderiv ℝ (fderiv ℝ f) x)).trans (h2 x hx))
    · right; exact not_nonempty_iff_eq_empty.1 hne
  have hdiff1 : ∀ x ∈ ball (0 : E7) r, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  refine holderENormOn_one_le_of_bounds (a := b0) (b := b1) (L := 2 * b2) h0 h1 ?_
  rcases hb2 with hb2 | hemp
  · refine holderOnWith_of_dist_le' fun p hp q hq => ?_
    rw [Real.coe_toNNReal _ (by positivity)]
    have hmv := (convex_ball (0 : E7) r).norm_image_sub_le_of_norm_fderiv_le hdiff1 h2 hq hp
    rw [dist_eq_norm, dist_eq_norm]
    have hpq : ‖p - q‖ ≤ 2 := by
      have := dist_triangle_right p q 0
      have h1' := mem_ball_zero_iff.1 hp
      have h2' := mem_ball_zero_iff.1 hq
      rw [dist_eq_norm] at this
      calc ‖p - q‖ ≤ ‖p‖ + ‖q‖ := norm_sub_le _ _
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
  · rw [hemp]
    exact holderOnWith_empty _ _ _


theorem hiC_nc1 {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] W) (D : E7 →L[ℝ] (E7 →L[ℝ] X)) :
    ‖(ContinuousLinearMap.compL ℝ E7 X W T).comp D‖ ≤ ‖T‖ * ‖D‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have := ContinuousLinearMap.norm_compL_le (𝕜 := ℝ) (E := E7) (Fₗ := X) (Gₗ := W)
  calc ‖ContinuousLinearMap.compL ℝ E7 X W‖ * ‖T‖ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = ‖T‖ := one_mul _

theorem hiC_nc2 {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (S : E7 →L[ℝ] X) (C : E7 →L[ℝ] (X →L[ℝ] W)) :
    ‖((ContinuousLinearMap.compL ℝ E7 X W).flip S).comp C‖ ≤ ‖S‖ * ‖C‖ := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  have h1 := ContinuousLinearMap.norm_compL_le (𝕜 := ℝ) (E := E7) (Fₗ := X) (Gₗ := W)
  have h2 : ‖(ContinuousLinearMap.compL ℝ E7 X W).flip‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_flip]; exact h1
  calc ‖(ContinuousLinearMap.compL ℝ E7 X W).flip‖ * ‖S‖ ≤ 1 * ‖S‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    _ = ‖S‖ := one_mul _

/-- **Smallness composition, orders `≤ 2`.** For `g` smooth on a finite-dimensional space and `a₀`, there is `C ≥ 0` such that
for `a` on an open set `U` with `‖a − a₀‖, ‖Da‖, ‖D²a‖ ≤ η ≤ 1`: `‖g∘a − g a₀‖, ‖D(g∘a)‖, ‖D²(g∘a)‖ ≤ C η`. -/
theorem hiC_comp_small {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : X → W} (hg : ContDiff ℝ ∞ g) (a₀ : X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {U : Set E7}, IsOpen U → ∀ {a : E7 → X}, ContDiffOn ℝ 2 a U → ∀ {η : ℝ}, 0 ≤ η → η ≤ 1 →
      (∀ x ∈ U, ‖a x - a₀‖ ≤ η) → (∀ x ∈ U, ‖fderiv ℝ a x‖ ≤ η) → (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ a) x‖ ≤ η) →
      ContDiffOn ℝ 2 (fun x => g (a x) - g a₀) U ∧
      (∀ x ∈ U, ‖g (a x) - g a₀‖ ≤ C * η) ∧ (∀ x ∈ U, ‖fderiv ℝ (fun x => g (a x) - g a₀) x‖ ≤ C * η) ∧
      (∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ (fun x => g (a x) - g a₀)) x‖ ≤ C * η) := by
  have hK : IsCompact (closedBall a₀ 1) := isCompact_closedBall _ _
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ z ∈ closedBall a₀ 1, ‖iteratedFDeriv ℝ i g z‖ ≤ C := fun i => by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hg.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).continuousOn
    exact ⟨C, hC⟩
  obtain ⟨C1, hC1i⟩ := hb 1
  obtain ⟨C2, hC2i⟩ := hb 2
  have hC1 : ∀ z ∈ closedBall a₀ 1, ‖fderiv ℝ g z‖ ≤ C1 := fun z hz => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]; exact hC1i z hz
  have hC2 : ∀ z ∈ closedBall a₀ 1, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C2 := fun z hz => by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]; exact hC2i z hz
  obtain ⟨C1, hC1, hC1'⟩ : ∃ C : ℝ, (∀ z ∈ closedBall a₀ 1, ‖fderiv ℝ g z‖ ≤ C) ∧ 0 ≤ C :=
    ⟨max C1 0, fun z hz => (hC1 z hz).trans (le_max_left _ _), le_max_right _ _⟩
  obtain ⟨C2, hC2, hC2'⟩ : ∃ C : ℝ, (∀ z ∈ closedBall a₀ 1, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C) ∧ 0 ≤ C :=
    ⟨max C2 0, fun z hz => (hC2 z hz).trans (le_max_left _ _), le_max_right _ _⟩
  refine ⟨C1 + C2, by positivity, fun {U} hU {a} ha {η} hη0 hη1 h0 h1 h2 => ?_⟩
  have hgd : ∀ z, DifferentiableAt ℝ g z := fun z => (hg.differentiable (by simp)) z
  have haD : ∀ x ∈ U, DifferentiableAt ℝ a x := fun x hx =>
    (ha.contDiffAt (hU.mem_nhds hx)).differentiableAt (by norm_num)
  have haD1 : ∀ x ∈ U, DifferentiableAt ℝ (fderiv ℝ a) x := fun x hx =>
    ((ha.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hin : ∀ x ∈ U, a x ∈ closedBall a₀ 1 := fun x hx => by
    rw [mem_closedBall_iff_norm]; exact (h0 x hx).trans hη1
  have hcd : ContDiffOn ℝ 2 (fun x => g (a x) - g a₀) U :=
    ((hg.contDiffOn.of_le (by norm_cast)).comp ha (fun x _ => mem_univ _)).sub contDiffOn_const
  refine ⟨hcd, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- value: mean value inequality on the ball
    have hmv := (convex_closedBall a₀ 1).norm_image_sub_le_of_norm_fderiv_le (f := g) (C := C1)
      (fun z _ => hgd z) (fun z hz => hC1 z hz) (mem_closedBall_self zero_le_one) (hin x hx)
    calc ‖g (a x) - g a₀‖ ≤ C1 * ‖a x - a₀‖ := hmv
      _ ≤ C1 * η := mul_le_mul_of_nonneg_left (h0 x hx) hC1'
      _ ≤ (C1 + C2) * η := by nlinarith
  · -- first derivative
    have hd : ∀ y ∈ U, fderiv ℝ (fun x => g (a x) - g a₀) y = (fderiv ℝ g (a y)).comp (fderiv ℝ a y) := by
      intro y hy
      have : HasFDerivAt (fun x => g (a x) - g a₀) ((fderiv ℝ g (a y)).comp (fderiv ℝ a y)) y :=
        ((hgd (a y)).hasFDerivAt.comp y (haD y hy).hasFDerivAt).sub_const _
      exact this.fderiv
    rw [hd x hx]
    calc ‖(fderiv ℝ g (a x)).comp (fderiv ℝ a x)‖ ≤ ‖fderiv ℝ g (a x)‖ * ‖fderiv ℝ a x‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C1 * η := mul_le_mul (hC1 _ (hin x hx)) (h1 x hx) (norm_nonneg _) hC1'
      _ ≤ (C1 + C2) * η := by nlinarith
  · -- second derivative
    have hd : ∀ y ∈ U, fderiv ℝ (fun x => g (a x) - g a₀) y = (fderiv ℝ g (a y)).comp (fderiv ℝ a y) := by
      intro y hy
      have : HasFDerivAt (fun x => g (a x) - g a₀) ((fderiv ℝ g (a y)).comp (fderiv ℝ a y)) y :=
        ((hgd (a y)).hasFDerivAt.comp y (haD y hy).hasFDerivAt).sub_const _
      exact this.fderiv
    have hev : fderiv ℝ (fun x => g (a x) - g a₀) =ᶠ[nhds x] fun y => (fderiv ℝ g (a y)).comp (fderiv ℝ a y) := by
      filter_upwards [hU.mem_nhds hx] with y hy using hd y hy
    rw [hev.fderiv_eq]
    have hgg : DifferentiableAt ℝ (fderiv ℝ g) (a x) :=
      ((hg.fderiv_right (m := 1) (by simp)).differentiable (by simp)) _
    have hc : HasFDerivAt (fun y => fderiv ℝ g (a y)) ((fderiv ℝ (fderiv ℝ g) (a x)).comp (fderiv ℝ a x)) x :=
      hgg.hasFDerivAt.comp x (haD x hx).hasFDerivAt
    have hdd : HasFDerivAt (fun y => fderiv ℝ a y) (fderiv ℝ (fderiv ℝ a) x) x := (haD1 x hx).hasFDerivAt
    have hfin := (hc.clm_comp hdd).fderiv
    rw [hfin]
    have hc' : ‖(fderiv ℝ (fderiv ℝ g) (a x)).comp (fderiv ℝ a x)‖ ≤ C2 * η :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hC2 _ (hin x hx)) (h1 x hx) (norm_nonneg _) hC2')
    calc _ ≤ ‖(ContinuousLinearMap.compL ℝ E7 X W (fderiv ℝ g (a x))).comp (fderiv ℝ (fderiv ℝ a) x)‖ +
          ‖((ContinuousLinearMap.compL ℝ E7 X W).flip (fderiv ℝ a x)).comp
            ((fderiv ℝ (fderiv ℝ g) (a x)).comp (fderiv ℝ a x))‖ := norm_add_le _ _
      _ ≤ C1 * η + η * (C2 * η) := by
        refine add_le_add ((hiC_nc1 _ _).trans ?_) ((hiC_nc2 _ _).trans ?_)
        · exact mul_le_mul (hC1 _ (hin x hx)) (h2 x hx) (norm_nonneg _) hC1'
        · exact mul_le_mul (h1 x hx) hc' (norm_nonneg _) hη0
      _ ≤ (C1 + C2) * η := by nlinarith [mul_nonneg hC2' hη0]

end Approx
end EinsteinSmallDiameter
