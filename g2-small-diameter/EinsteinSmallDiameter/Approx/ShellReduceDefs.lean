import EinsteinSmallDiameter.Approx.ShellSplit

/-!
# Definitions `PointRef`, `CoreAdm`

`PointRef.lean`, `PointRefLeaves.lean` (which prove the three
`*_pointRef` lemmas of `ShellReduce.lean`) need them, and `ShellReduce.lean` imports those files, so the two
definitions live here. See `ShellReduce.lean` for the discussion.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

section Flat

variable {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]

/-- **Pointwise reference readings** of a chart `Φ` (scale `s`): near every point `p` of the unit ball the scaled
readings of the reference 3-form `φr` and of the `k`-form `om` are pull-backs, by one smooth map `τ` of a
neighbourhood `U ∋ p` into the unit ball, of reference readings `ω₂` (positive, `C³`-bounded by `A₀`, metric
`≥ A₀⁻¹`) and `ωo` (`C^j`-bounded by `e`). -/
def PointRef {k : ℕ} (φr : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ 3) (om : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k)
    (Φ : E7 → X) (s A₀ e : ℝ) (j : ℕ) : Prop :=
  ∀ p ∈ ball (0 : E7) 1, ∃ (U : Set E7) (τ : E7 → E7) (ω₂ : E7 → Alt 3) (ωo : E7 → Alt k),
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ Set.MapsTo τ U (ball 0 1) ∧
    ContDiffOn ℝ 3 ω₂ (ball 0 1) ∧ ContDiffOn ℝ j ωo (ball 0 1) ∧
    holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A₀ ∧
    (∀ y ∈ ball (0 : E7) 1, IsPositive (ω₂ y) ∧ ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ y) v‖ ^ 2) ∧
    holderENormOn j 0 (ball 0 1) ωo ≤ ENNReal.ofReal e ∧
    (∀ y ∈ U, s⁻¹ ^ 3 • chartReading Φ φr y = pullAlt (fderiv ℝ τ y) (ω₂ (τ y))) ∧
    (∀ y ∈ U, s⁻¹ ^ k • chartReading Φ om y = pullAlt (fderiv ℝ τ y) (ωo (τ y)))

end Flat

/-- The hypotheses of `CoreChartSmall` on a chart `Φ` (scale `s`, constant `A`, region `[lo, hi]`). -/
def CoreAdm (I : ConstructionInput) (lo hi : ℝ) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ) : Prop :=
  0 < s ∧ ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧
    (∀ p ∈ ball (0 : E7) 1, lo ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧ I.P.gs * I.AH.r (Φ p).1.2 ≤ hi ∧
      s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) ∧
    holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A ∧
    (∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) ∧
    (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p))

end Approx
end EinsteinSmallDiameter
