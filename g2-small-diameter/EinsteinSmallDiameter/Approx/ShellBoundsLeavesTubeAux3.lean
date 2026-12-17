import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux0
import EinsteinSmallDiameter.Approx.PointRef

/-!
# Aux3 of `ShellBoundsLeavesTube`: readings through charts smooth on the unit ball; pointwise `PointRef`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The reading of a smooth form through a chart that is smooth on the unit ball is smooth there. -/
theorem sbluB_reading_contDiffOn {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X]
    {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ X ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) (Ψ : E7 → X)
    (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1)) : ContDiffOn ℝ ∞ (chartReading Ψ u) (ball 0 1) := by
  intro z hz
  refine ContDiffAt.contDiffWithinAt ?_
  have hΨz : ContMDiffAt 𝓘₇ 𝓘₇ ∞ Ψ z := hΨ.contMDiffAt (isOpen_ball.mem_nhds hz)
  have hsec := (TauCeti.isSmoothForm_def ∞ u).mp hu (Ψ z)
  have hpull := ContMDiffAt.mpullback_form hsec hΨz (by simp)
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Ψ u = chartReading Ψ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  rw [hmp] at hpull
  have h := TauCeti.RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt (I := 𝓘₇) (M := E7)
    (φ := (chartReading Ψ u : TauCeti.RoughForm 𝓘₇ E7 ℝ k)) hpull
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := k)
      (chartReading Ψ u) z = chartReading Ψ u := by
    funext w; exact model_inChartAt_k (chartReading Ψ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h

/-- Pointwise version of `pointRef_of_chart`: the `PointRef` datum at one point `p`. -/
theorem sbluB_pointRef_pt {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X] {k : ℕ}
    (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3)
    (om : TauCeti.RoughForm 𝓘₇ X ℝ k) (Φ : E7 → X) (s A₀ e : ℝ) (j : ℕ)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (p : E7) (hp : p ∈ ball (0 : E7) 1) (Ψ : E7 → X)
    (hΨ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1)) (hΨ0 : Ψ 0 = Φ p)
    (hinv : (mfderiv 𝓘₇ 𝓘₇ Ψ 0).IsInvertible) (hR : RefReading φr om Ψ s A₀ e j) :
    ∃ (U : Set E7) (τ : E7 → E7) (ω₂ : E7 → Alt 3) (ωo : E7 → Alt k),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ Set.MapsTo τ U (ball 0 1) ∧
    ContDiffOn ℝ 3 ω₂ (ball 0 1) ∧ ContDiffOn ℝ j ωo (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A₀ ∧
    (∀ y ∈ ball (0 : E7) 1, IsPositive (ω₂ y) ∧ ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ y) v‖ ^ 2) ∧
    holderENormOn j 0 (ball 0 1) ωo ≤ ENNReal.ofReal e ∧
    (∀ y ∈ U, s⁻¹ ^ 3 • chartReading Φ φr y = pullAlt (fderiv ℝ τ y) (ω₂ (τ y))) ∧
    (∀ y ∈ U, s⁻¹ ^ k • chartReading Φ om y = pullAlt (fderiv ℝ τ y) (ωo (τ y))) := by
  obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := hR
  have h0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  have hld : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ Ψ 0 := by
    obtain ⟨eL, heL⟩ := hinv
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := ball (0 : E7) 1) hΨ isOpen_ball h0
      BoundarylessManifold.isInteriorPoint (by simp) (e := eL) heL
  set L := hld.localInverse with hL
  set τ : E7 → E7 := fun y ↦ L (Φ y) with hτdef
  have hmemS : Φ p ∈ L.source := by
    have := hld.localInverse_mem_source
    rwa [hΨ0] at this
  have hτp : τ p = 0 := by
    have := hld.localInverse_left_inv (x' := 0) hld.localInverse_mem_target
    simpa [hτdef, ← hΨ0] using this
  have hLc : ContinuousOn L L.source := hld.contMDiffOn_localInverse.continuousOn
  have hV : IsOpen (Φ ⁻¹' L.source) := hL ▸ L.open_source.preimage hΦ.continuous
  have hτc : ContinuousOn τ (Φ ⁻¹' L.source) := hLc.comp hΦ.continuous.continuousOn (fun y hy ↦ hy)
  set U : Set E7 := Φ ⁻¹' L.source ∩ τ ⁻¹' ball 0 1 with hU
  have hUo : IsOpen U := hτc.isOpen_inter_preimage hV isOpen_ball
  have hpU : p ∈ U := ⟨hmemS, by rw [mem_preimage, hτp]; exact h0⟩
  have hτsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ τ U :=
    ContMDiffOn.comp (hld.contMDiffOn_localInverse) hΦ.contMDiffOn (fun y hy ↦ hy.1)
  have hΨτ : ∀ y ∈ U, Ψ (τ y) = Φ y := fun y hy ↦ hld.localInverse_right_inv hy.1
  have key : ∀ {m : ℕ} (u : TauCeti.RoughForm 𝓘₇ X ℝ m) (y : E7), y ∈ U →
      chartReading Φ u y = pullAlt (fderiv ℝ τ y) (chartReading Ψ u (τ y)) := by
    intro m u y hy
    have hyo : U ∈ nhds y := hUo.mem_nhds hy
    refine chartReading_chain u y ?_ ?_ ?_
    · filter_upwards [hyo] with z hz
      exact (hΨτ z hz).symm
    · exact (hΨ.contMDiffAt (isOpen_ball.mem_nhds hy.2)).mdifferentiableAt (by simp)
    · exact mdifferentiableAt_iff_differentiableAt.1 ((hτsm.contMDiffAt hyo).mdifferentiableAt (by simp))
  have hsm : ∀ {m : ℕ} (c : ℝ) (D : E7 →L[ℝ] E7) (w : Alt m), pullAlt D (c • w) = c • pullAlt D w := by
    intro m c D w; ext v; rfl
  refine ⟨U, τ, fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φr y, fun y ↦ s⁻¹ ^ k • chartReading Ψ om y,
    hUo, hpU, ?_, fun y hy ↦ hy.2, hR1, hR2, hR3, hR4, hR5, ?_, ?_⟩
  · exact contMDiffOn_iff_contDiffOn.1 hτsm
  · intro y hy
    rw [key φr y hy, hsm]
  · intro y hy
    rw [key om y hy, hsm]


end Approx
end EinsteinSmallDiameter
