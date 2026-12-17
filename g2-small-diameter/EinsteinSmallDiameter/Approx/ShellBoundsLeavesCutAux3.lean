import EinsteinSmallDiameter.Approx.PointRef
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs

/-!
# `PointRef` for charts smooth only on the unit ball

`PointRef` of `ShellReduce` is proved from reference charts for `Φ` smooth on all of `ℝ⁷`
(`pointRef_of_chart_ext`); `CoreAdmB` charts are smooth on the unit ball only. Same proof with `U` shrunk to the ball.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem pointRef_of_chart_ball {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘₇ ∞ X] {k : ℕ}
    (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3)
    (om : TauCeti.RoughForm 𝓘₇ X ℝ k) (Φ : E7 → X) (s A₀ e : ℝ) (j : ℕ)
    (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 1))
    (href : ∀ p ∈ ball (0 : E7) 1, ∃ Ψ : E7 → X, ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1) ∧ Ψ 0 = Φ p ∧
      (mfderiv 𝓘₇ 𝓘₇ Ψ 0).IsInvertible ∧ RefReading φr om Ψ s A₀ e j) :
    PointRef φr om Φ s A₀ e j := by
  intro p hp
  obtain ⟨Ψ, hΨ, hΨ0, hinv, hR1, hR2, hR3, hR4, hR5⟩ := href p hp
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
  have hΦc : ContinuousOn Φ (ball 0 1) := hΦ.continuousOn
  set U1 : Set E7 := ball 0 1 ∩ Φ ⁻¹' L.source with hU1
  have hU1o : IsOpen U1 := hΦc.isOpen_inter_preimage isOpen_ball L.open_source
  have hτc : ContinuousOn τ U1 := hLc.comp (hΦc.mono inter_subset_left) (fun y hy ↦ hy.2)
  set U : Set E7 := U1 ∩ τ ⁻¹' ball 0 1 with hU
  have hUo : IsOpen U := hτc.isOpen_inter_preimage hU1o isOpen_ball
  have hpU : p ∈ U := ⟨⟨hp, hmemS⟩, by rw [mem_preimage, hτp]; exact h0⟩
  have hUb : U ⊆ ball 0 1 := fun y hy ↦ hy.1.1
  have hτsm : ContMDiffOn 𝓘₇ 𝓘₇ ∞ τ U :=
    ContMDiffOn.comp (hld.contMDiffOn_localInverse) (hΦ.mono hUb) (fun y hy ↦ hy.1.2)
  have hΨτ : ∀ y ∈ U, Ψ (τ y) = Φ y := fun y hy ↦ hld.localInverse_right_inv hy.1.2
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

theorem chartReading_val_at {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ k) (Φ : E7 → U₀) (y : E7)
    (h2 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y) :
    chartReading (Subtype.val ∘ Φ) φh y = chartReading Φ (fun q : U₀ ↦ φh q.1) y := by
  unfold chartReading
  have h1 : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : U₀ → Z) (Φ y) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘₇ 𝓘₇ (Subtype.val ∘ Φ) y = mfderiv 𝓘₇ 𝓘₇ Φ y := by
    rw [mfderiv_comp y h1 h2]
    ext v
    exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (Φ y) _
  rw [h3]
  rfl

/-- `pointRef_of_chart_ext` for charts smooth on the unit ball only. -/
theorem pointRef_of_chart_ext_ball {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ 3)
    (omh : TauCeti.RoughForm 𝓘₇ Z ℝ k) (φr : TauCeti.RoughForm 𝓘₇ U₀ ℝ 3)
    (om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k) (hφ : ∀ q : U₀, φr q = φh q.1) (ho : ∀ q : U₀, om q = omh q.1)
    (Φ : E7 → U₀) (s A₀ e : ℝ) (j : ℕ) (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 1))
    (href : ∀ p ∈ ball (0 : E7) 1, ∃ Ψ : E7 → Z, ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1) ∧
      Ψ 0 = (Φ p : Z) ∧ (mfderiv 𝓘₇ 𝓘₇ Ψ 0).IsInvertible ∧ RefReading φh omh Ψ s A₀ e j) :
    PointRef φr om Φ s A₀ e j := by
  have hΦ' : ContMDiffOn 𝓘₇ 𝓘₇ ∞ (Subtype.val ∘ Φ) (ball 0 1) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).comp_contMDiffOn hΦ
  have h := pointRef_of_chart_ball φh omh (Subtype.val ∘ Φ) s A₀ e j hΦ' href
  obtain rfl : φr = fun q : U₀ ↦ φh q.1 := funext hφ
  obtain rfl : om = fun q : U₀ ↦ omh q.1 := funext ho
  intro p hp
  obtain ⟨U, τ, ω₂, ωo, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h p hp
  have hsm : ∀ y ∈ ball (0 : E7) 1, MDifferentiableAt 𝓘₇ 𝓘₇ Φ y := fun y hy ↦
    (hΦ.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  refine ⟨U ∩ ball 0 1, τ, ω₂, ωo, h1.inter isOpen_ball, ⟨h2, hp⟩, h3.mono inter_subset_left,
    h4.mono_left inter_subset_left, h5, h6, h7, h8, h9, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← chartReading_val_at U₀ _ Φ y (hsm y hy.2)]; exact h10 y hy.1
  · rw [← chartReading_val_at U₀ _ Φ y (hsm y hy.2)]; exact h11 y hy.1

end SblcAux
end Approx
end EinsteinSmallDiameter
