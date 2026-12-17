import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ5

/-!
# Helpers of `PackageSplit2.lean`: the chart estimate for `Q_{bg}(e) - Q_{bg}(e')` and its derivative

`hq_chart1`: for an admissible background `bg` and `C¹` maps `e, e'` with `‖e‖_{1,α}, ‖e'‖_{1,α} ≤ r₂`:
`bg + e`, `bg + e'` positive and, with `Qd p = Q_{bg p}(e p) - Q_{bg p}(e' p)`,
`‖Qd‖_{0,α}, ‖D Qd‖_{0,α} ≤ K (‖e‖_{1,α} + ‖e'‖_{1,α}) ‖e - e'‖_{1,α}`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hq_smulRight_sub {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (c : E →L[ℝ] ℝ) (a b : F) : c.smulRight (a - b) = c.smulRight a - c.smulRight b := by
  ext x; simp [smul_sub]

/-- pointwise decomposition of `D Qd`. -/
theorem hq_decomp {w e e' : E7 → Alt 3} {p : E7} (hw : DifferentiableAt ℝ w p)
    (he : DifferentiableAt ℝ e p) (he' : DifferentiableAt ℝ e' p) (hwp : IsPositive (w p))
    (hwe : IsPositive (w p + e p)) (hwe' : IsPositive (w p + e' p)) :
    fderiv ℝ (fun q => thetaRem (w q) (e q) - thetaRem (w q) (e' q)) p =
      (fderiv ℝ Theta (w p + e' p) - fderiv ℝ Theta (w p)).comp (fderiv ℝ e p - fderiv ℝ e' p) +
      (fderiv ℝ Theta (w p + e p) - fderiv ℝ Theta (w p + e' p)).comp (fderiv ℝ e p) +
      ∑ i, ((hqCf i).comp (fderiv ℝ w p)).smulRight (hqRem i (w p) (e p) - hqRem i (w p) (e' p)) := by
  have h1 := hq_hasFDerivAt hw he hwp hwe
  have h2 := hq_hasFDerivAt hw he' hwp hwe'
  refine ((h1.sub h2).fderiv).trans ?_
  have hS : ∑ i, ((hqCf i).comp (fderiv ℝ w p)).smulRight (hqRem i (w p) (e p) - hqRem i (w p) (e' p)) =
      ∑ i, ((hqCf i).comp (fderiv ℝ w p)).smulRight (hqRem i (w p) (e p)) -
        ∑ i, ((hqCf i).comp (fderiv ℝ w p)).smulRight (hqRem i (w p) (e' p)) := by
    ext x
    simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smulRight_apply, smul_sub, Finset.sum_sub_distrib]
  rw [hS]
  simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]
  abel

theorem hq_coef_le (M0 L Ma : ℝ) (hM0 : 0 ≤ M0) (hL : 0 ≤ L) (hMa : 0 ≤ Ma) (X : ℝ≥0∞)
    (hX : X ≤ ENNReal.ofReal 2) :
    ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma + X) ≤
      ENNReal.ofReal (M0 + L * (2 * Ma + 2)) := by
  calc _ ≤ ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma + ENNReal.ofReal 2) := by gcongr
    _ = ENNReal.ofReal (M0 + L * (2 * Ma + 2)) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul hL,
          ← ENNReal.ofReal_add hM0 (by positivity)]

theorem hq_chart1 {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (e e' : E7 → Alt 3),
      AdmissibleBg c₀ C₀ α bg → ContDiffOn ℝ 1 e (ball 0 c₀) → ContDiffOn ℝ 1 e' (ball 0 c₀) →
      holderENormOn 1 α (ball 0 c₀) e ≤ ENNReal.ofReal r₂ →
      holderENormOn 1 α (ball 0 c₀) e' ≤ ENNReal.ofReal r₂ →
      (∀ p ∈ ball (0 : E7) c₀, IsPositive (atPoint (k := 3) bg p + e p)) ∧
      (∀ p ∈ ball (0 : E7) c₀, IsPositive (atPoint (k := 3) bg p + e' p)) ∧
      holderENormOn 0 α (ball 0 c₀) (fun p => thetaRem (atPoint (k := 3) bg p) (e p) -
          thetaRem (atPoint (k := 3) bg p) (e' p)) ≤
        ENNReal.ofReal K * (holderENormOn 1 α (ball 0 c₀) e + holderENormOn 1 α (ball 0 c₀) e') *
          holderENormOn 1 α (ball 0 c₀) (fun p => e p - e' p) ∧
      holderENormOn 0 α (ball 0 c₀) (fderiv ℝ (fun p => thetaRem (atPoint (k := 3) bg p) (e p) -
          thetaRem (atPoint (k := 3) bg p) (e' p))) ≤
        ENNReal.ofReal K * (holderENormOn 1 α (ball 0 c₀) e + holderENormOn 1 α (ball 0 c₀) e') *
          holderENormOn 1 α (ball 0 c₀) (fun p => e p - e' p) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hΘ2 : ContDiffOn ℝ 2 (fderiv ℝ Theta) {w : Alt 3 | IsPositive w} :=
    contDiffOn_Theta.fderiv_of_isOpen hP (m := 2) (by simp)
  have hK := isCompact_admissible C₀
  obtain ⟨r₀, hr₀, hr₀1, K0, hK00, hch0⟩ := hq_chart0 (c₀ := c₀) (C₀ := C₀) hc₀ hα1
  obtain ⟨ρ, hρ, hKρ⟩ := hK.exists_cthickening_subset_open hP (fun w hw => hw.1)
  have hK1 : IsCompact (Metric.cthickening ρ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2}) := hK.cthickening
  obtain ⟨r₁, hr₁, M0, L, hM0, hL, hdiff⟩ := HolderDiff.hd_diff (G := fderiv ℝ Theta) hP hΘ2 hK1 hKρ α
  obtain ⟨r₃, hr₃, K3, hK30, hT3⟩ := hq_T3_bound (c₀ := c₀) (C₀ := C₀) hc₀ hα1
  set r₂ : ℝ := min (min (min (r₀ / 2) (ρ / 4)) (min (r₁ / 4) (r₃ / 2))) (1 / 2) with hr₂
  have hr₂0 : 0 < r₂ := lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (by norm_num)
  have hr₂a : r₂ ≤ r₀ / 2 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr₂b : r₂ ≤ ρ / 4 := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr₂c : r₂ ≤ r₁ / 4 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr₂d : r₂ ≤ r₃ / 2 := ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hr₂e : r₂ ≤ 1 / 2 := min_le_right _ _
  set Ma : ℝ := max C₀ 0 + 2 * max C₀ 0 with hMa
  have hMa0 : 0 ≤ Ma := by have := le_max_right C₀ 0; positivity
  set cR : ℝ := M0 + L * (2 * Ma + 2) with hcR
  have hcR0 : 0 ≤ cR := by positivity
  refine ⟨r₂, hr₂0, by linarith, 4 * K0 + 2 * cR + 2 * cR + 4 * K3, by positivity, ?_⟩
  intro bg e e' hbg he1 he1' hN hN'
  set s : Set E7 := ball 0 c₀ with hs
  set e1 := holderENormOn 1 α s e with he1def
  set e1' := holderENormOn 1 α s e' with he1'def
  set d1 := holderENormOn 1 α s (fun p => e p - e' p) with hd1def
  have hed : ContDiffOn ℝ 1 (fun p => e p - e' p) s := he1.sub he1'
  have hr2le : ENNReal.ofReal r₂ ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  -- C^{0,α} norms
  have h0e : holderENormOn 0 α s e ≤ 2 * e1 := gh_h0_le_h1 hα1 hc₀ (he1.differentiableOn one_ne_zero)
  have h0e' : holderENormOn 0 α s e' ≤ 2 * e1' := gh_h0_le_h1 hα1 hc₀ (he1'.differentiableOn one_ne_zero)
  have h0d : holderENormOn 0 α s (fun p => e p - e' p) ≤ 2 * d1 :=
    gh_h0_le_h1 hα1 hc₀ (hed.differentiableOn one_ne_zero)
  have h2r : (2 : ℝ≥0∞) * ENNReal.ofReal r₂ = ENNReal.ofReal (2 * r₂) := by
    rw [ENNReal.ofReal_mul (by norm_num)]; simp
  have h0e2 : holderENormOn 0 α s e ≤ ENNReal.ofReal (2 * r₂) :=
    h0e.trans ((mul_le_mul' le_rfl hN).trans h2r.le)
  have h0e2' : holderENormOn 0 α s e' ≤ ENNReal.ofReal (2 * r₂) :=
    h0e'.trans ((mul_le_mul' le_rfl hN').trans h2r.le)
  have hse := hq_sup_le (by positivity) h0e2
  have hse' := hq_sup_le (by positivity) h0e2'
  -- positivity and the C^{0,α} part
  have h0e_r₀ : holderENormOn 0 α s e ≤ ENNReal.ofReal r₀ :=
    h0e2.trans (ENNReal.ofReal_le_ofReal (by linarith))
  have h0e'_r₀ : holderENormOn 0 α s e' ≤ ENNReal.ofReal r₀ :=
    h0e2'.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨hpos, hQ0⟩ := hch0 bg e e' hbg h0e_r₀ h0e'_r₀
  obtain ⟨hpos', -⟩ := hch0 bg e' e hbg h0e'_r₀ h0e_r₀
  refine ⟨hpos, hpos', ?_, ?_⟩
  · refine hQ0.trans ?_
    calc ENNReal.ofReal K0 * (holderENormOn 0 α s e + holderENormOn 0 α s e') *
          holderENormOn 0 α s (fun p => e p - e' p)
        ≤ ENNReal.ofReal K0 * (2 * e1 + 2 * e1') * (2 * d1) := by gcongr
      _ = ENNReal.ofReal (4 * K0) * (e1 + e1') * d1 := by
          rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by simp]; ring
      _ ≤ _ := by
          gcongr
          rw [show 4 * K0 + 2 * cR + 2 * cR + 4 * K3 = 4 * K0 + (2 * cR + 2 * cR + 4 * K3) by ring]
          exact le_add_of_nonneg_right (by positivity)
  · have hw2 : DifferentiableOn ℝ (fun p => atPoint (k := 3) bg p) s := hbg.smooth.differentiableOn (by simp)
    have hdw : ∀ p ∈ s, DifferentiableAt ℝ (fun p => atPoint (k := 3) bg p) p := fun p hp =>
      (hw2 p hp).differentiableAt (isOpen_ball.mem_nhds hp)
    have hde : ∀ p ∈ s, DifferentiableAt ℝ e p := fun p hp =>
      ((he1.differentiableOn one_ne_zero) p hp).differentiableAt (isOpen_ball.mem_nhds hp)
    have hde' : ∀ p ∈ s, DifferentiableAt ℝ e' p := fun p hp =>
      ((he1'.differentiableOn one_ne_zero) p hp).differentiableAt (isOpen_ball.mem_nhds hp)
    have hgK : ∀ x ∈ s, atPoint (k := 3) bg x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
        C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
      fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
    have hdec : ∀ p ∈ s, fderiv ℝ (fun q => thetaRem (atPoint (k := 3) bg q) (e q) -
        thetaRem (atPoint (k := 3) bg q) (e' q)) p =
        (fderiv ℝ Theta (atPoint (k := 3) bg p + e' p) - fderiv ℝ Theta (atPoint (k := 3) bg p)).comp
          (fderiv ℝ e p - fderiv ℝ e' p) +
        (fderiv ℝ Theta (atPoint (k := 3) bg p + e p) - fderiv ℝ Theta (atPoint (k := 3) bg p + e' p)).comp
          (fderiv ℝ e p) +
        ∑ i, ((hqCf i).comp (fderiv ℝ (fun q => atPoint (k := 3) bg q) p)).smulRight
          (hqRem i (atPoint (k := 3) bg p) (e p) - hqRem i (atPoint (k := 3) bg p) (e' p)) :=
      fun p hp => hq_decomp (hdw p hp) (hde p hp) (hde' p hp) (hbg.pos p hp) (hpos p hp) (hpos' p hp)
    rw [gh_h0_congr α s hdec]
    refine (hq_h0_add_le α s _ _).trans ?_
    refine (add_le_add (hq_h0_add_le α s _ _) le_rfl).trans ?_
    have hNw := hq_adm_h0 hc₀ hα1 hbg
    have hDe0 : holderENormOn 0 α s (fderiv ℝ e) ≤ e1 := gh_h0_fderiv_le_h1 α s e
    have hdiffD : ∀ p ∈ s, fderiv ℝ e p - fderiv ℝ e' p = fderiv ℝ (fun p => e p - e' p) p :=
      fun p hp => (fderiv_sub (hde p hp) (hde' p hp)).symm
    have hDd0 : holderENormOn 0 α s (fun p => fderiv ℝ e p - fderiv ℝ e' p) ≤ d1 := by
      rw [gh_h0_congr α s hdiffD]; exact gh_h0_fderiv_le_h1 α s _
    have hmem : ∀ x ∈ s, ∀ y : Alt 3, ‖y‖ ≤ ρ → atPoint (k := 3) bg x + y ∈ cthickening ρ
        {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
          C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} := by
      intro x hx y hy
      refine mem_cthickening_of_dist_le _ (atPoint (k := 3) bg x) ρ _ (hgK x hx) ?_
      rw [dist_eq_norm, add_sub_cancel_left]; exact hy
    have hX2 : ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal (2 * r₂) → x ≤ ENNReal.ofReal 2 := fun x hx =>
      hx.trans (ENNReal.ofReal_le_ofReal (by linarith))
    -- T1
    have hT1 : holderENormOn 0 α s (fun p => (fderiv ℝ Theta (atPoint (k := 3) bg p + e' p) -
        fderiv ℝ Theta (atPoint (k := 3) bg p)).comp (fderiv ℝ e p - fderiv ℝ e' p)) ≤
        ENNReal.ofReal cR * (2 * e1') * d1 := by
      have hR := hdiff s (fun p => atPoint (k := 3) bg p + e' p) (fun p => atPoint (k := 3) bg p)
        (fun x hx => hmem x hx _ ((hse' x hx).trans (by linarith)))
        (fun x hx => by
          rw [sub_add_cancel_left, norm_neg]; exact (hse' x hx).trans (by linarith))
      have hA : holderENormOn 0 α s (fun p => atPoint (k := 3) bg p + e' p) ≤
          ENNReal.ofReal Ma + holderENormOn 0 α s e' := (hq_h0_add_le α s _ _).trans (add_le_add hNw le_rfl)
      have hAB : holderENormOn 0 α s (fun x => atPoint (k := 3) bg x + e' x - atPoint (k := 3) bg x) =
          holderENormOn 0 α s e' := gh_h0_congr α s (fun x _ => add_sub_cancel_left _ _)
      rw [hAB] at hR
      have hcoef : ENNReal.ofReal M0 + ENNReal.ofReal L * (holderENormOn 0 α s
          (fun p => atPoint (k := 3) bg p + e' p) + holderENormOn 0 α s (fun p => atPoint (k := 3) bg p)) ≤
          ENNReal.ofReal cR := by
        calc _ ≤ ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma + holderENormOn 0 α s e') := by
              refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
              calc _ ≤ (ENNReal.ofReal Ma + holderENormOn 0 α s e') + ENNReal.ofReal Ma := add_le_add hA hNw
                _ = _ := by ring
          _ ≤ _ := hq_coef_le M0 L Ma hM0 hL hMa0 _ (hX2 _ h0e2')
      have hR2 := hR.trans (mul_le_mul' hcoef h0e')
      have hb := hq_h0_comp_bil α s
        (fun p => fderiv ℝ Theta (atPoint (k := 3) bg p + e' p) - fderiv ℝ Theta (atPoint (k := 3) bg p))
        (fun p => fderiv ℝ e p - fderiv ℝ e' p)
      exact hb.trans (mul_le_mul' hR2 hDd0)
    -- T2
    have hT2 : holderENormOn 0 α s (fun p => (fderiv ℝ Theta (atPoint (k := 3) bg p + e p) -
        fderiv ℝ Theta (atPoint (k := 3) bg p + e' p)).comp (fderiv ℝ e p)) ≤
        ENNReal.ofReal cR * (2 * d1) * e1 := by
      have hR := hdiff s (fun p => atPoint (k := 3) bg p + e p) (fun p => atPoint (k := 3) bg p + e' p)
        (fun x hx => hmem x hx _ ((hse x hx).trans (by linarith)))
        (fun x hx => by
          have : atPoint (k := 3) bg x + e' x - (atPoint (k := 3) bg x + e x) = e' x - e x := by abel
          rw [this]; exact (norm_sub_le _ _).trans (by linarith [hse x hx, hse' x hx]))
      have hA : holderENormOn 0 α s (fun p => atPoint (k := 3) bg p + e p) ≤
          ENNReal.ofReal Ma + holderENormOn 0 α s e := (hq_h0_add_le α s _ _).trans (add_le_add hNw le_rfl)
      have hA' : holderENormOn 0 α s (fun p => atPoint (k := 3) bg p + e' p) ≤
          ENNReal.ofReal Ma + holderENormOn 0 α s e' := (hq_h0_add_le α s _ _).trans (add_le_add hNw le_rfl)
      have hAB : holderENormOn 0 α s (fun x => atPoint (k := 3) bg x + e x - (atPoint (k := 3) bg x + e' x)) =
          holderENormOn 0 α s (fun p => e p - e' p) := gh_h0_congr α s (fun x _ => add_sub_add_left_eq_sub _ _ _)
      rw [hAB] at hR
      have hXs : holderENormOn 0 α s e + holderENormOn 0 α s e' ≤ ENNReal.ofReal 2 := by
        calc _ ≤ ENNReal.ofReal (2 * r₂) + ENNReal.ofReal (2 * r₂) := add_le_add h0e2 h0e2'
          _ = ENNReal.ofReal (4 * r₂) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
          _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
      have hcoef : ENNReal.ofReal M0 + ENNReal.ofReal L * (holderENormOn 0 α s
          (fun p => atPoint (k := 3) bg p + e p) + holderENormOn 0 α s (fun p => atPoint (k := 3) bg p + e' p)) ≤
          ENNReal.ofReal cR := by
        calc _ ≤ ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma +
              (holderENormOn 0 α s e + holderENormOn 0 α s e')) := by
              refine add_le_add le_rfl (mul_le_mul' le_rfl ?_)
              calc _ ≤ (ENNReal.ofReal Ma + holderENormOn 0 α s e) + (ENNReal.ofReal Ma + holderENormOn 0 α s e') :=
                    add_le_add hA hA'
                _ = _ := by ring
          _ ≤ _ := hq_coef_le M0 L Ma hM0 hL hMa0 _ hXs
      have hR2 := hR.trans (mul_le_mul' hcoef h0d)
      have hb := hq_h0_comp_bil α s
        (fun p => fderiv ℝ Theta (atPoint (k := 3) bg p + e p) - fderiv ℝ Theta (atPoint (k := 3) bg p + e' p))
        (fun p => fderiv ℝ e p)
      exact hb.trans (mul_le_mul' hR2 hDe0)
    -- T3
    have hT3' := hT3 bg e e' hbg (fun x hx => (hse x hx).trans (by linarith))
      (fun x hx => (hse' x hx).trans (by linarith))
      (h0e2.trans (ENNReal.ofReal_le_ofReal (by linarith) |>.trans ENNReal.ofReal_one.le))
      (h0e2'.trans (ENNReal.ofReal_le_ofReal (by linarith) |>.trans ENNReal.ofReal_one.le))
    have hT3'' : holderENormOn 0 α s (fun p => ∑ i, ((hqCf i).comp
        (fderiv ℝ (fun q => atPoint (k := 3) bg q) p)).smulRight
        (hqRem i (atPoint (k := 3) bg p) (e p) - hqRem i (atPoint (k := 3) bg p) (e' p))) ≤
        ENNReal.ofReal (4 * K3) * (e1 + e1') * d1 := by
      refine hT3'.trans ?_
      calc ENNReal.ofReal K3 * (holderENormOn 0 α s e + holderENormOn 0 α s e') *
            holderENormOn 0 α s (fun p => e p - e' p) ≤
            ENNReal.ofReal K3 * (2 * e1 + 2 * e1') * (2 * d1) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 4 = 4 by simp]; ring
    have h2cR : ENNReal.ofReal (2 * cR) = 2 * ENNReal.ofReal cR := by
      rw [ENNReal.ofReal_mul (by norm_num)]; simp
    have hA1 : ENNReal.ofReal cR * (2 * e1') * d1 ≤ ENNReal.ofReal (2 * cR) * (e1 + e1') * d1 := by
      rw [h2cR]
      calc ENNReal.ofReal cR * (2 * e1') * d1 = 2 * ENNReal.ofReal cR * e1' * d1 := by ring
        _ ≤ 2 * ENNReal.ofReal cR * (e1 + e1') * d1 :=
            mul_le_mul' (mul_le_mul' le_rfl le_add_self) le_rfl
    have hA2 : ENNReal.ofReal cR * (2 * d1) * e1 ≤ ENNReal.ofReal (2 * cR) * (e1 + e1') * d1 := by
      rw [h2cR]
      calc ENNReal.ofReal cR * (2 * d1) * e1 = 2 * ENNReal.ofReal cR * e1 * d1 := by ring
        _ ≤ 2 * ENNReal.ofReal cR * (e1 + e1') * d1 :=
            mul_le_mul' (mul_le_mul' le_rfl le_self_add) le_rfl
    calc _ ≤ ENNReal.ofReal cR * (2 * e1') * d1 + ENNReal.ofReal cR * (2 * d1) * e1 +
          ENNReal.ofReal (4 * K3) * (e1 + e1') * d1 := add_le_add (add_le_add hT1 hT2) hT3''
      _ ≤ ENNReal.ofReal (2 * cR) * (e1 + e1') * d1 + ENNReal.ofReal (2 * cR) * (e1 + e1') * d1 +
          ENNReal.ofReal (4 * K3) * (e1 + e1') * d1 := add_le_add (add_le_add hA1 hA2) le_rfl
      _ = ENNReal.ofReal (2 * cR + 2 * cR + 4 * K3) * (e1 + e1') * d1 := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity)]
          ring
      _ ≤ ENNReal.ofReal (4 * K0 + 2 * cR + 2 * cR + 4 * K3) * (e1 + e1') * d1 :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (by linarith)) le_rfl) le_rfl

end Existence
end EinsteinSmallDiameter
