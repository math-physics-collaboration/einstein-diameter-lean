import EinsteinSmallDiameter.Approx.ShellReduceDefs

/-!
# Piece (A) of the three `*_pointRef` lemmas: from a reference chart to `PointRef`

`PointRef φr om Φ s A₀ e j` (`ShellReduce.lean`) asks, around each point `p` of the unit ball, for a smooth `τ`
with `s⁻³Φ^*φr = τ^*ω₂`, `s⁻ᵏΦ^*om = τ^*ωo` and bounds on `ω₂, ωo`. Only `Φ(p)` and `s` matter: if there is a
smooth chart `Ψ` with `Ψ 0 = Φ p`, `DΨ(0)` invertible, whose reading of `φr` is positive/`C³`-bounded/with metric
`≥ A₀⁻¹` and whose reading of `om` is `C^j`-bounded by `e` (`RefReading`), then `τ := Ψ⁻¹ ∘ Φ` near `p`
(local inverse, Mathlib `IsLocalDiffeomorphAt.localInverse`) and `ω₂ := s⁻³ chartReading Ψ φr` etc. (chain rule
`chartReading_chain`).

* `RefReading φr om Ψ s A₀ e j`: the bounds on the readings in `Ψ` over the unit ball.
* `pointRef_of_chart`: the generic reduction (`X` any `E7`-manifold).
* `pointRef_of_chart_ext`: the version for an open subset `U₀ ⊆ Z` (here `CoreCover ⊆ ℝ³ × Y`), where the
  reference chart and the reference forms live on the bigger manifold `Z` (reference charts near the cut-off
  `g_s r_Y = r₁` leave `CoreCover`, so the reading bounds must be taken for the forms extended to `Z`).
-/
open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)

section PRef

variable {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]

/-- **Reference reading bounds** of the pair `(φr, om)` in the chart `Ψ` at scale `s`: on the unit ball the scaled
reading `s⁻³Ψ^*φr` is `C³`, positive, with `C³` norm `≤ A₀` and metric `≥ A₀⁻¹`, and `s⁻ᵏΨ^*om` is `C^j` with norm
`≤ e`. -/
def RefReading {k : ℕ} (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3) (om : TauCeti.RoughForm 𝓘₇ X ℝ k)
    (Ψ : E7 → X) (s A₀ e : ℝ) (j : ℕ) : Prop :=
  ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φr y) (ball 0 1) ∧
  ContDiffOn ℝ j (fun y ↦ s⁻¹ ^ k • chartReading Ψ om y) (ball 0 1) ∧
  holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φr y) ≤ ENNReal.ofReal A₀ ∧
  (∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Ψ φr y) ∧
      ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Ψ φr y) v‖ ^ 2) ∧
  holderENormOn j 0 (ball 0 1) (fun y ↦ s⁻¹ ^ k • chartReading Ψ om y) ≤ ENNReal.ofReal e

/-- Chain rule: if `Φ = Ψ ∘ τ'` near `y`, then `Φ^*u = (Dτ')^*(Ψ^*u)∘τ'` at `y`. -/
theorem chartReading_chain [IsManifold 𝓘₇ ∞ X] {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ X ℝ k)
    {Φ Ψ : E7 → X} {τ' : E7 → E7} (y : E7) (hy : Φ =ᶠ[nhds y] Ψ ∘ τ')
    (hΨ : MDifferentiableAt 𝓘₇ 𝓘₇ Ψ (τ' y)) (hτ : DifferentiableAt ℝ τ' y) :
    chartReading Φ om y = pullAlt (fderiv ℝ τ' y) (chartReading Ψ om (τ' y)) := by
  unfold chartReading pullAlt
  have h1 : Φ y = Ψ (τ' y) := hy.self_of_nhds
  have h2 : mfderiv 𝓘₇ 𝓘₇ Φ y = (mfderiv 𝓘₇ 𝓘₇ Ψ (τ' y)).comp (fderiv ℝ τ' y) := by
    rw [hy.mfderiv_eq]
    have := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₇) y hΨ hτ.mdifferentiableAt
    rw [Function.comp_def] at this ⊢
    rw [this, mfderiv_eq_fderiv]
    rfl
  rw [h1, h2]
  ext v
  rfl


/-- **(A) Interface lemma.** If every point `p` of the unit ball has a chart `Ψ` smooth on the ball, centred at `Φ p`,
with invertible differential at `0` and `RefReading` bounds, then `PointRef`. -/
theorem pointRef_of_chart [IsManifold 𝓘₇ ∞ X] {k : ℕ} (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3)
    (om : TauCeti.RoughForm 𝓘₇ X ℝ k) (Φ : E7 → X) (s A₀ e : ℝ) (j : ℕ)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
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

/-- Reading through `val ∘ Φ` of an extended form equals the reading through `Φ` of its restriction. -/
theorem chartReading_val {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ k) (Φ : E7 → U₀)
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) (y : E7) :
    chartReading (Subtype.val ∘ Φ) φh y = chartReading Φ (fun q : U₀ ↦ φh q.1) y := by
  unfold chartReading
  have h1 : MDifferentiableAt 𝓘₇ 𝓘₇ (Subtype.val : U₀ → Z) (Φ y) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘₇ 𝓘₇ Φ y := hΦ.mdifferentiableAt (by simp)
  have h3 : mfderiv 𝓘₇ 𝓘₇ (Subtype.val ∘ Φ) y = mfderiv 𝓘₇ 𝓘₇ Φ y := by
    rw [mfderiv_comp y h1 h2]
    ext v
    exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) (Φ y) _
  rw [h3]
  rfl

/-- **(A), extended version.** Same as `pointRef_of_chart` for `Φ : ℝ⁷ → U₀`, `U₀ ⊆ Z` open, `φr = φh|U₀`,
`om = omh|U₀`, with the reference chart `Ψ : ℝ⁷ → Z` and the `RefReading` bounds for the extended forms. -/
theorem pointRef_of_chart_ext {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (φh : TauCeti.RoughForm 𝓘₇ Z ℝ 3)
    (omh : TauCeti.RoughForm 𝓘₇ Z ℝ k) (φr : TauCeti.RoughForm 𝓘₇ U₀ ℝ 3)
    (om : TauCeti.RoughForm 𝓘₇ U₀ ℝ k) (hφ : ∀ q : U₀, φr q = φh q.1) (ho : ∀ q : U₀, om q = omh q.1)
    (Φ : E7 → U₀) (s A₀ e : ℝ) (j : ℕ) (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ)
    (href : ∀ p ∈ ball (0 : E7) 1, ∃ Ψ : E7 → Z, ContMDiffOn 𝓘₇ 𝓘₇ ∞ Ψ (ball 0 1) ∧
      Ψ 0 = (Φ p : Z) ∧ (mfderiv 𝓘₇ 𝓘₇ Ψ 0).IsInvertible ∧ RefReading φh omh Ψ s A₀ e j) :
    PointRef φr om Φ s A₀ e j := by
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ (Subtype.val ∘ Φ) :=
    (contMDiff_subtypeVal (I := 𝓘₇) (n := ∞) (U := U₀)).comp hΦ
  have h := pointRef_of_chart φh omh (Subtype.val ∘ Φ) s A₀ e j hΦ' href
  obtain rfl : φr = fun q : U₀ ↦ φh q.1 := funext hφ
  obtain rfl : om = fun q : U₀ ↦ omh q.1 := funext ho
  intro p hp
  obtain ⟨U, τ, ω₂, ωo, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h p hp
  refine ⟨U, τ, ω₂, ωo, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
  · rw [← chartReading_val U₀ _ Φ hΦ]; exact h10 y hy
  · rw [← chartReading_val U₀ _ Φ hΦ]; exact h11 y hy

end PRef
end Approx
end EinsteinSmallDiameter
