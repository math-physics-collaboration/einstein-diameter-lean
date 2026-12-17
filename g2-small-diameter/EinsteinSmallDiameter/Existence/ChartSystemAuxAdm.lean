import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.ThetaSmooth
import EinsteinSmallDiameter.Existence.ChartSystemAuxLin1

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff

/-!
# `AdmissibleBg` and its pointwise/Lipschitz bounds (helper of `ChartSystem.lean`)

The structure `AdmissibleBg` is defined here.
-/

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Admissible background on the chart ball: `bg` is `C^∞` and positive on `B(0,c₀)`, with
`‖bg‖_{C^{2,α}(B)} ≤ C₀` and metric between `C₀⁻¹` and `C₀` (the properties of
`φ̃ = ρ(x)⁻³Φ_x^*φ` given by `ScaleAtlas`). -/
structure AdmissibleBg (c₀ C₀ : ℝ) (α : ℝ≥0) (bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3) : Prop where
  smooth : ContDiffOn ℝ ∞ (fun p : E7 => atPoint (k := 3) bg p) (ball 0 c₀)
  pos : ∀ p ∈ ball (0 : E7) c₀, IsPositive (atPoint (k := 3) bg p)
  bound : holderENormOn 2 α (ball 0 c₀) (fun p : E7 => atPoint (k := 3) bg p) ≤ ENNReal.ofReal C₀
  metric : ∀ p ∈ ball (0 : E7) c₀, ∀ v : E7,
    C₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (atPoint (k := 3) bg p) v‖ ^ 2 ∧
      ‖frame (atPoint (k := 3) bg p) v‖ ^ 2 ≤ C₀ * ‖v‖ ^ 2

/-- Bounds on `iteratedFDeriv` of order `≤ 2` of an admissible background. -/
theorem csnl_adm_iter {c₀ C₀ : ℝ} {α : ℝ≥0} {bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (h : AdmissibleBg c₀ C₀ α bg) :
    ∀ j ∈ Finset.range 3, ∀ x ∈ ball (0 : E7) c₀,
      ‖iteratedFDeriv ℝ j (fun q : E7 => atPoint (k := 3) bg q) x‖ ≤ max C₀ 0 := by
  have hb := h.bound
  unfold holderENormOn at hb
  have hsum := le_trans le_self_add hb
  intro j hj x hx
  have h1 : ‖iteratedFDeriv ℝ j (fun q : E7 => atPoint (k := 3) bg q) x‖ₑ ≤ ENNReal.ofReal C₀ :=
    (le_iSup₂ (f := fun x (_ : x ∈ ball (0 : E7) c₀) =>
      ‖iteratedFDeriv ℝ j (fun q : E7 => atPoint (k := 3) bg q) x‖ₑ) x hx).trans
      ((Finset.single_le_sum (f := fun j => ⨆ x ∈ ball (0 : E7) c₀,
        ‖iteratedFDeriv ℝ j (fun q : E7 => atPoint (k := 3) bg q) x‖ₑ) (fun _ _ => bot_le) hj).trans hsum)
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (le_max_right _ _)).1
    (h1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))

/-- Lipschitz bounds of `bg` and `Dbg` on the ball for an admissible background (the second one via
the coordinates `cf`, to avoid iterated operator spaces over `Alt 3`). -/
theorem csnl_adm_lip {c₀ C₀ : ℝ} {α : ℝ≥0} {bg : TauCeti.RoughForm 𝓘₇ E7 ℝ 3}
    (cf : Alt 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 35)) (h : AdmissibleBg c₀ C₀ α bg) :
    (∀ p ∈ ball (0 : E7) c₀, ‖atPoint (k := 3) bg p‖ ≤ max C₀ 0 ∧
      ‖fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p‖ ≤ max C₀ 0) ∧
    (∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖atPoint (k := 3) bg x - atPoint (k := 3) bg y‖ ≤ max C₀ 0 * ‖x - y‖) ∧
    ∀ x ∈ ball (0 : E7) c₀, ∀ y ∈ ball (0 : E7) c₀,
      ‖fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) x - fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) y‖ ≤
        ‖(cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3)‖ * (‖(cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35))‖ * max C₀ 0) *
          ‖x - y‖ := by
  have hit := csnl_adm_iter h
  set c := max C₀ 0 with hc
  have hsm := h.smooth
  have hd : ∀ x ∈ ball (0 : E7) c₀, DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) bg q) x := fun x hx =>
    (hsm.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have hD1 : ∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p‖ ≤ c := by
    intro p hp
    have := hit 1 (by simp) p hp
    rwa [norm_iteratedFDeriv_one] at this
  refine ⟨fun p hp => ⟨?_, hD1 p hp⟩, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
  · have := hit 0 (by simp) p hp
    rwa [norm_iteratedFDeriv_zero] at this
  · exact ((convex_ball (0 : E7) c₀).norm_image_sub_le_of_norm_fderiv_le hd hD1 hy hx).trans_eq
      (by rw [norm_sub_rev])
  · set f3 : E7 → EuclideanSpace ℝ (Fin 35) := fun q => cf (atPoint (k := 3) bg q) with hf3
    have hf3s : ContDiffOn ℝ 2 f3 (ball 0 c₀) :=
      ((cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35)).contDiff.comp_contDiffOn (hsm.of_le (by simp)))
    have hfd3 : ∀ p, DifferentiableAt ℝ (fun q : E7 => atPoint (k := 3) bg q) p →
        fderiv ℝ f3 p = (cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35)).comp
          (fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p) := by
      intro p _
      exact ContinuousLinearEquiv.comp_fderiv (𝕜 := ℝ) (iso := cf) (f := fun q : E7 => atPoint (k := 3) bg q) (x := p)
    have hD13 : ∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ f3 p‖ ≤ ‖(cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35))‖ * c := by
      intro p hp
      rw [hfd3 p (hd p hp)]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hD1 p hp) (norm_nonneg _))
    have hD23 : ∀ p ∈ ball (0 : E7) c₀, ‖fderiv ℝ (fderiv ℝ f3) p‖ ≤
        ‖(cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35))‖ * c := by
      intro p hp
      have h1 : ‖fderiv ℝ (fderiv ℝ f3) p‖ = ‖iteratedFDeriv ℝ 2 f3 p‖ := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      rw [h1]
      have := (cf : Alt 3 →L[ℝ] EuclideanSpace ℝ (Fin 35)).norm_iteratedFDeriv_comp_left
        (f := fun q : E7 => atPoint (k := 3) bg q) (x := p) (N := ∞) (n := 2)
        (hsm.contDiffAt (isOpen_ball.mem_nhds hp)) (by simp)
      exact this.trans (mul_le_mul_of_nonneg_left (hit 2 (by simp) p hp) (norm_nonneg _))
    obtain ⟨-, hlip⟩ := cslin_ball_lip hf3s hD13 hD23
    have hback : ∀ p ∈ ball (0 : E7) c₀, fderiv ℝ (fun q : E7 => atPoint (k := 3) bg q) p =
        (cf.symm : EuclideanSpace ℝ (Fin 35) →L[ℝ] Alt 3).comp (fderiv ℝ f3 p) := by
      intro p hp
      rw [hfd3 p (hd p hp), ← ContinuousLinearMap.comp_assoc]
      ext1 v; simp
    rw [hback x hx, hback y hy, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlip x hx y hy) (norm_nonneg _))

end Existence
end EinsteinSmallDiameter
