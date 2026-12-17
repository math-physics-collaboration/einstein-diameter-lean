import EinsteinSmallDiameter.Existence.PackageSplit2AuxQ2
import EinsteinSmallDiameter.Existence.PackageSplit2AuxD4

/-!
# Helpers of `PackageSplit2.lean`: the `C^{0,α}` chart estimate for `Q_{bg}(e) - Q_{bg}(e')`

`hq_adm_h0`, `hq_adm_dh0`: `C^{0,α}` bounds of an admissible background and of its derivative.
`hq_sup_le`: sup bound from a `C^{0,α}` bound. `hq_chart0`: the quadratic difference estimate.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem hq_adm_h0 {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1)
    {bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} (hbg : AdmissibleBg c₀ C₀ α bg) :
    holderENormOn 0 α (ball 0 c₀) (fun p => atPoint (k := 3) bg p) ≤ ENNReal.ofReal (max C₀ 0 + 2 * max C₀ 0) := by
  have hit := csnl_adm_iter hbg
  have hgd : DifferentiableOn ℝ (fun p => atPoint (k := 3) bg p) (ball 0 c₀) :=
    hbg.smooth.differentiableOn (by simp)
  refine HolderComp.hc_h0_of_bounds hα1 hc₀ hgd (le_max_right _ _) (le_max_right _ _)
    (fun x hx => ?_) (fun x hx => ?_)
  · have := hit 0 (by simp) x hx
    rwa [norm_iteratedFDeriv_zero] at this
  · have := hit 1 (by simp) x hx
    rwa [norm_iteratedFDeriv_one] at this

theorem hq_adm_dh0 {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1)
    {bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3} (hbg : AdmissibleBg c₀ C₀ α bg) :
    holderENormOn 0 α (ball 0 c₀) (fderiv ℝ (fun p => atPoint (k := 3) bg p)) ≤
      ENNReal.ofReal (max C₀ 0 + 2 * max C₀ 0) := by
  have hit := csnl_adm_iter hbg
  have hg2 : ContDiffOn ℝ 2 (fun p => atPoint (k := 3) bg p) (ball 0 c₀) := hbg.smooth.of_le (by simp)
  have hgd : DifferentiableOn ℝ (fderiv ℝ (fun p => atPoint (k := 3) bg p)) (ball 0 c₀) := by
    have := hg2.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
    exact this.differentiableOn one_ne_zero
  refine HolderComp.hc_h0_of_bounds hα1 hc₀ hgd (le_max_right _ _) (le_max_right _ _)
    (fun x hx => ?_) (fun x hx => ?_)
  · have := hit 1 (by simp) x hx
    rwa [norm_iteratedFDeriv_one] at this
  · have := hit 2 (by simp) x hx
    rwa [AtlasPartsAux4.apa4_it2] at this

theorem hq_sup_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α : ℝ≥0} {s : Set E7}
    {f : E7 → F} {r : ℝ} (hr : 0 ≤ r) (h : holderENormOn 0 α s f ≤ ENNReal.ofReal r) :
    ∀ x ∈ s, ‖f x‖ ≤ r := by
  intro x hx
  have h1 : ‖f x‖ₑ ≤ holderENormOn 0 α s f := by
    rw [holderENormOn_zero_eq]
    exact le_trans (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f x‖ₑ) x hx) le_self_add
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hr).1 (h1.trans h)

theorem hq_h0_comp_bil {U V W : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (α : ℝ≥0) (s : Set E7)
    (f : E7 → (V →L[ℝ] W)) (g : E7 → (U →L[ℝ] V)) :
    holderENormOn 0 α s (fun p => (f p).comp (g p)) ≤ holderENormOn 0 α s f * holderENormOn 0 α s g := by
  have hdec : ∀ (a a' : V →L[ℝ] W) (b b' : U →L[ℝ] V),
      a.comp b - a'.comp b' = (a - a').comp b + a'.comp (b - b') := by
    intro a a' b b'
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, map_sub]
    abel
  have hn : ∀ (a : V →L[ℝ] W) (b : U →L[ℝ] V), ‖a.comp b‖ₑ ≤ 1 * ‖a‖ₑ * ‖b‖ₑ := by
    intro a b
    rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le a b)
  have h := HolderComp.hc_h0_bilF α s (fun (a : V →L[ℝ] W) (b : U →L[ℝ] V) => a.comp b) (m := 1) hdec hn f g
  simpa using h

theorem hq_h0_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (α : ℝ≥0) (s : Set E7)
    (c : E7 → (E7 →L[ℝ] ℝ)) (r : E7 → F) :
    holderENormOn 0 α s (fun p => (c p).smulRight (r p)) ≤ holderENormOn 0 α s c * holderENormOn 0 α s r := by
  have hdec : ∀ (a a' : E7 →L[ℝ] ℝ) (b b' : F),
      a.smulRight b - a'.smulRight b' = (a - a').smulRight b + a'.smulRight (b - b') := by
    intro a a' b b'
    ext x
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply,
      sub_smul, smul_sub]
    abel
  have hn : ∀ (a : E7 →L[ℝ] ℝ) (b : F), ‖a.smulRight b‖ₑ ≤ 1 * ‖a‖ₑ * ‖b‖ₑ := by
    intro a b
    rw [one_mul, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
      ContinuousLinearMap.norm_smulRight_apply]
  have h := HolderComp.hc_h0_bilF α s (fun (a : E7 →L[ℝ] ℝ) (b : F) => a.smulRight b) (m := 1) hdec hn c r
  simpa using h

theorem hq_chart0 {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : c₀ ≤ 1) (hα1 : α ≤ 1) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ 1 ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) (e e' : E7 → Alt 3),
      AdmissibleBg c₀ C₀ α bg → holderENormOn 0 α (ball 0 c₀) e ≤ ENNReal.ofReal r₂ →
      holderENormOn 0 α (ball 0 c₀) e' ≤ ENNReal.ofReal r₂ →
      (∀ p ∈ ball (0 : E7) c₀, IsPositive (atPoint (k := 3) bg p + e p)) ∧
      holderENormOn 0 α (ball 0 c₀) (fun p => thetaRem (atPoint (k := 3) bg p) (e p) -
          thetaRem (atPoint (k := 3) bg p) (e' p)) ≤
        ENNReal.ofReal K * (holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e') *
          holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hK := isCompact_admissible C₀
  obtain ⟨r, hr, M0, L, hM0, hL, hrem⟩ := hq_rem_diff (G := Theta) hP
    (contDiffOn_Theta.of_le (by simp)) hK (fun w hw => hw.1) α
  obtain ⟨r₃, hr₃, hnear⟩ := HolderDiff.hd_near hP hK (fun w hw => hw.1)
  set r₂ : ℝ := min (min r r₃) 1 with hr₂
  have hr₂0 : 0 < r₂ := lt_min (lt_min hr hr₃) one_pos
  set Ma : ℝ := max C₀ 0 + 2 * max C₀ 0 with hMa
  have hMa0 : 0 ≤ Ma := by have := le_max_right C₀ 0; positivity
  refine ⟨r₂, hr₂0, min_le_right _ _, 2 * (M0 + L * (2 * Ma + 2)), by positivity, ?_⟩
  intro bg e e' hbg he he'
  have hgK : ∀ x ∈ ball (0 : E7) c₀, atPoint (k := 3) bg x ∈ {w : Alt 3 | IsPositive w ∧ ∀ v : E7,
      C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2} :=
    fun x hx => ⟨hbg.pos x hx, hbg.metric x hx⟩
  have hs := hq_sup_le hr₂0.le he
  have hs' := hq_sup_le hr₂0.le he'
  have hr3 : r₂ ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hr1 : r₂ ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  refine ⟨fun p hp => hnear _ (hgK p hp) _ (by
    rw [add_sub_cancel_left]; exact (hs p hp).trans hr3), ?_⟩
  have h := hrem (ball (0 : E7) c₀) (fun p => atPoint (k := 3) bg p) e e'
    (ENNReal.ofReal Ma) (holderENormOn 0 α (ball 0 c₀) e) (holderENormOn 0 α (ball 0 c₀) e')
    hgK (fun x hx => (hs x hx).trans hr1) (fun x hx => (hs' x hx).trans hr1)
    (hq_adm_h0 hc₀ hα1 hbg) le_rfl le_rfl
  refine h.trans ?_
  have h1 : (ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma +
      holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e')) ≤
      ENNReal.ofReal (M0 + L * (2 * Ma + 2)) := by
    have h2 : holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e' ≤ ENNReal.ofReal 2 := by
      calc _ ≤ ENNReal.ofReal r₂ + ENNReal.ofReal r₂ := add_le_add he he'
        _ ≤ ENNReal.ofReal 1 + ENNReal.ofReal 1 :=
            add_le_add (ENNReal.ofReal_le_ofReal (min_le_right _ _)) (ENNReal.ofReal_le_ofReal (min_le_right _ _))
        _ = ENNReal.ofReal 2 := by rw [← ENNReal.ofReal_add zero_le_one zero_le_one]; norm_num
    calc _ = ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma +
          (holderENormOn 0 α (ball 0 c₀) e + holderENormOn 0 α (ball 0 c₀) e')) := by ring
      _ ≤ ENNReal.ofReal M0 + ENNReal.ofReal L * (2 * ENNReal.ofReal Ma + ENNReal.ofReal 2) := by
          gcongr
      _ = ENNReal.ofReal (M0 + L * (2 * Ma + 2)) := by
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul hL,
            ← ENNReal.ofReal_add hM0 (by positivity)]
  calc _ ≤ 2 * ((ENNReal.ofReal (M0 + L * (2 * Ma + 2))) * (holderENormOn 0 α (ball 0 c₀) e +
        holderENormOn 0 α (ball 0 c₀) e')) * holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
        gcongr
    _ = ENNReal.ofReal (2 * (M0 + L * (2 * Ma + 2))) * (holderENormOn 0 α (ball 0 c₀) e +
        holderENormOn 0 α (ball 0 c₀) e') * holderENormOn 0 α (ball 0 c₀) (fun p => e p - e' p) := by
        rw [ENNReal.ofReal_mul (by norm_num), show ENNReal.ofReal 2 = 2 by simp]
        ring

end Existence
end EinsteinSmallDiameter
