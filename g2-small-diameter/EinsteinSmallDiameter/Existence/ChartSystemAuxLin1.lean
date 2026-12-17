import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Generic Hölder/Lipschitz bookkeeping for `model_linear_system` (helper of `ChartSystem.lean`)
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

/-- Lipschitz on a ball gives Hölder on the ball with the constant multiplied by `max 1 (2c₀)`. -/
theorem cslin_lip_holder {Y : Type*} [NormedAddCommGroup Y] {α : ℝ≥0} (hα : α ≤ 1) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {f : E7 → Y} {K : ℝ≥0} (hf : LipschitzOnWith K f (ball 0 c₀)) :
    HolderOnWith (K * (max 1 (2 * c₀)).toNNReal) α f (ball 0 c₀) := by
  intro x hx y hy
  have hxy : dist x y ≤ 2 * c₀ := by
    have h1 := dist_triangle_right x y 0
    have h2 := mem_ball_zero_iff.1 hx
    have h3 := mem_ball_zero_iff.1 hy
    rw [dist_eq_norm, dist_eq_norm] at *
    linarith [norm_sub_le x y, norm_nonneg y]
  have hd0 : 0 ≤ dist x y := dist_nonneg
  have hα' : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  have key : dist x y ≤ max 1 (2 * c₀) * dist x y ^ (α : ℝ) := by
    rcases hd0.eq_or_lt with h0 | hd
    · rw [← h0]; exact mul_nonneg (le_max_of_le_left zero_le_one) (Real.rpow_nonneg le_rfl _)
    have : dist x y ^ (1 - (α : ℝ)) ≤ max 1 (2 * c₀) := by
      by_cases h1 : dist x y ≤ 1
      · exact (Real.rpow_le_one hd0 h1 (by linarith)).trans (le_max_left _ _)
      · replace h1 := not_le.mp h1
        calc dist x y ^ (1 - (α : ℝ)) ≤ dist x y ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
          _ = dist x y := by simp
          _ ≤ _ := hxy.trans (le_max_right _ _)
    calc dist x y = dist x y ^ (α : ℝ) * dist x y ^ (1 - (α : ℝ)) := by
          rw [← Real.rpow_add hd]; simp
      _ ≤ dist x y ^ (α : ℝ) * max 1 (2 * c₀) := by gcongr
      _ = _ := by ring
  have h1 : edist (f x) (f y) ≤ K * edist x y := hf hx hy
  rw [edist_dist, edist_dist] at *
  calc _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (dist x y) := h1
    _ ≤ (K : ℝ≥0∞) * ENNReal.ofReal (max 1 (2 * c₀) * dist x y ^ (α : ℝ)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal key)
    _ = ((K * (max 1 (2 * c₀)).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (α : ℝ) := by
        rw [ENNReal.ofReal_mul (le_max_of_le_left zero_le_one),
          ENNReal.ofReal_rpow_of_nonneg hd0 (by positivity)]
        push_cast
        rw [mul_assoc]
        rfl

/-- A `C¹` map on an open set is bounded and Lipschitz on a compact subset. -/
theorem cslin_boundK {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Set X} (hP : IsOpen P) {F : X → Y}
    (hF : ContDiffOn ℝ 1 F P) {K : Set X} (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ M Lc : ℝ, 0 ≤ M ∧ 0 ≤ Lc ∧ (∀ a ∈ K, ‖F a‖ ≤ M) ∧ ∀ a ∈ K, ∀ b ∈ K, ‖F a - F b‖ ≤ Lc * ‖a - b‖ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono hKP)
  have hloc : LocallyLipschitzOn K F := by
    intro x hx
    obtain ⟨L, t, ht, hl⟩ := (hF.contDiffAt (hP.mem_nhds (hKP hx))).exists_lipschitzOnWith
    exact ⟨L, t, nhdsWithin_le_nhds ht, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨max M 0, L, le_max_right _ _, L.2, fun a ha => (hM a ha).trans (le_max_left _ _), fun a ha b hb => ?_⟩
  have := hL.dist_le_mul a ha b hb
  rwa [dist_eq_norm, dist_eq_norm] at this

/-- Lipschitz bounds of `f` and `Df` on a ball from bounds on `Df`, `D²f`. -/
theorem cslin_ball_lip {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {c₀ c : ℝ} {f : E7 → X}
    (hf : ContDiffOn ℝ 2 f (ball 0 c₀))
    (hD1 : ∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ f p‖ ≤ c)
    (hD2 : ∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ c) :
    (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖f x - f y‖ ≤ c * ‖x - y‖) ∧
    ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖ := by
  have hd : ∀ x ∈ ball (0 : E7) c₀, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hf1 : ContDiffOn ℝ 1 (fderiv ℝ f) (ball 0 c₀) := hf.fderiv_of_isOpen isOpen_ball (by norm_num)
  have hd1 : ∀ x ∈ ball (0 : E7) c₀, DifferentiableAt ℝ (fderiv ℝ f) x := fun x hx =>
    (hf1.differentiableOn (by norm_num) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · exact (convex_ball (0 : E7) c₀).norm_image_sub_le_of_norm_fderiv_le hd hD1 hy hx |>.trans_eq
      (by rw [norm_sub_rev])
  · exact (convex_ball (0 : E7) c₀).norm_image_sub_le_of_norm_fderiv_le hd1 hD2 hy hx |>.trans_eq
      (by rw [norm_sub_rev])

/-- `C^{1,1}` bounds of `G ∘ f` on a ball, `G` a `C²` map on an open set, `f` with values in a compact
subset and bounded `Df`, `D²f`. -/
theorem cslin_comp2 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Set X} (hP : IsOpen P) {G : X → Y}
    (hG : ContDiffOn ℝ 2 G P) {K : Set X} (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ M0 M1 Lc : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ Lc ∧
      ∀ (c₀ c : ℝ) (f : E7 → X), 0 ≤ c → DifferentiableOn ℝ f (ball 0 c₀) →
        (∀ p ∈ ball (0 : E7) c₀, f p ∈ K) →
        (∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ f p‖ ≤ c) →
        (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖f x - f y‖ ≤ c * ‖x - y‖) →
        (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ c * ‖x - y‖) →
        (∀ p ∈ ball (0 : E7) c₀, ‖G (f p)‖ ≤ M0 ∧ ‖fderiv ℝ (fun q => G (f q)) p‖ ≤ M1 * c) ∧
        ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
          ‖fderiv ℝ (fun q => G (f q)) x - fderiv ℝ (fun q => G (f q)) y‖ ≤
            (Lc * c * c + M1 * c) * ‖x - y‖ := by
  have hDG : ContDiffOn ℝ 1 (fderiv ℝ G) P := hG.fderiv_of_isOpen hP (by norm_num)
  obtain ⟨M0, -, hM0, -, hb0, -⟩ := cslin_boundK hP (hG.of_le (by norm_num)) hK hKP
  obtain ⟨M1, Lc, hM1, hLc, hb1, hl1⟩ := cslin_boundK hP hDG hK hKP
  refine ⟨M0, M1, Lc, hM0, hM1, hLc, fun c₀ c f hc hf hfK hD1 hlf hlDf => ?_⟩
  have hfd : ∀ x ∈ ball (0 : E7) c₀, DifferentiableAt ℝ f x := fun x hx =>
    (hf x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hGd : ∀ x ∈ ball (0 : E7) c₀, DifferentiableAt ℝ G (f x) := fun x hx =>
    (hG.differentiableOn (by norm_num) _ (hKP (hfK x hx))).differentiableAt
      (hP.mem_nhds (hKP (hfK x hx)))
  have hcomp : ∀ x ∈ ball (0 : E7) c₀, fderiv ℝ (fun q => G (f q)) x =
      (fderiv ℝ G (f x)).comp (fderiv ℝ f x) :=
    fun x hx => fderiv_comp x (hGd x hx) (hfd x hx)
  refine ⟨fun p hp => ⟨hb0 _ (hfK p hp), ?_⟩, fun x hx y hy => ?_⟩
  · rw [hcomp p hp]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hb1 _ (hfK p hp)) (hD1 p hp) (norm_nonneg _) hM1)
  · rw [hcomp x hx, hcomp y hy]
    have hdecomp : (fderiv ℝ G (f x)).comp (fderiv ℝ f x) - (fderiv ℝ G (f y)).comp (fderiv ℝ f y)
        = (fderiv ℝ G (f x) - fderiv ℝ G (f y)).comp (fderiv ℝ f x) +
          (fderiv ℝ G (f y)).comp (fderiv ℝ f x - fderiv ℝ f y) := by
      ext v; simp
    rw [hdecomp]
    have e1 : ‖fderiv ℝ G (f x) - fderiv ℝ G (f y)‖ ≤ Lc * (c * ‖x - y‖) :=
      (hl1 _ (hfK x hx) _ (hfK y hy)).trans (mul_le_mul_of_nonneg_left (hlf x hx y hy) hLc)
    have e2 : ‖(fderiv ℝ G (f x) - fderiv ℝ G (f y)).comp (fderiv ℝ f x)‖ ≤ Lc * (c * ‖x - y‖) * c :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul e1 (hD1 x hx) (norm_nonneg _) (by
        have := norm_nonneg (x - y); positivity))
    have e3 : ‖(fderiv ℝ G (f y)).comp (fderiv ℝ f x - fderiv ℝ f y)‖ ≤ M1 * (c * ‖x - y‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hb1 _ (hfK y hy)) (hlDf x hx y hy) (norm_nonneg _) hM1)
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Lc * (c * ‖x - y‖) * c + M1 * (c * ‖x - y‖) := add_le_add e2 e3
      _ = _ := by ring

/-- `C^{0,1}` bounds of `H ∘ f` on a ball. -/
theorem cslin_comp1 {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P : Set X} (hP : IsOpen P) {H : X → Y}
    (hH : ContDiffOn ℝ 1 H P) {K : Set X} (hK : IsCompact K) (hKP : K ⊆ P) :
    ∃ M0 Lc : ℝ, 0 ≤ M0 ∧ 0 ≤ Lc ∧
      ∀ (c₀ c : ℝ) (f : E7 → X), 0 ≤ c → (∀ p ∈ ball (0 : E7) c₀, f p ∈ K) →
        (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖f x - f y‖ ≤ c * ‖x - y‖) →
        (∀ p ∈ ball (0 : E7) c₀, ‖H (f p)‖ ≤ M0) ∧
        ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀, ‖H (f x) - H (f y)‖ ≤ (Lc * c) * ‖x - y‖ := by
  obtain ⟨M0, Lc, hM0, hLc, hb, hl⟩ := cslin_boundK hP hH hK hKP
  refine ⟨M0, Lc, hM0, hLc, fun c₀ c f hc hfK hlf => ⟨fun p hp => hb _ (hfK p hp), fun x hx y hy => ?_⟩⟩
  calc _ ≤ Lc * ‖f x - f y‖ := hl _ (hfK x hx) _ (hfK y hy)
    _ ≤ Lc * (c * ‖x - y‖) := mul_le_mul_of_nonneg_left (hlf x hx y hy) hLc
    _ = _ := by ring

end Existence
end EinsteinSmallDiameter
