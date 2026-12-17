import EinsteinSmallDiameter.Approx.Solution
import EinsteinSmallDiameter.Approx.BulkTorsionDefs

/-!
# Band data definitions for `ShellBounds` (`BulkChartSmall`, `TubeData`, `TubeBounds`)

Moved out of `ShellBounds.lean` so that the proof file `ShellBoundsAux*.lean` can use them.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion


/-- Chart-universal smallness on the bulk cover in `{lo ≤ r}` (reference structure `φ_add`; scale `s ≤ r`). -/
def BulkChartSmall (I : ConstructionInput) (K : ℝ → ℝ) (lo : ℝ) {k : ℕ}
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ k) (j : ℕ) (e : ℝ) : Prop :=
  ∀ (Φ : E7 → BulkCover I.D) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
    (∀ p ∈ ball (0 : E7) 1, lo ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p)) ∧
      s ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p))) →
    holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) ≤ ENNReal.ofReal A →
    (∀ p ∈ ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) v‖ ^ 2) →
    (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p)) →
    holderENormOn j 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (K A * e)

/-- **Band data** of a 3-form `φB` on the bulk cover (error `err`): on `{r ≥ r_c}`, `φB = φ_add − dG − E` with
`‖G‖ ≲ r_c·err` and `‖E‖ ≲ |τ₀|r_c·err` (three scaled derivatives, chart-universally). Scale check: `G = (1−χ_c)Γ` is a
2-form, `|Γ|_g ≲ r·err`; `E = (1−χ_c)D`, `|D| ≲ |τ₀|r_c err`; `dE = −d((1−χ_c)D)` is `≲ |τ₀|err` since
`|dχ_c| ≲ 1/r_c`. -/
def TubeData (I : ConstructionInput) (φB : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) (err : ℝ)
    (Kt : ℝ → ℝ) : Prop :=
  ∃ (G : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 2) (E : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3),
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ G ∧ TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ E ∧
    (∀ p : BulkCover I.D, Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
      atPoint φB p = atPoint (phiAdd I) p - atPoint (k := 3) (TauCeti.mextDeriv G) p - atPoint E p) ∧
    BulkChartSmall I Kt (Scales.rc I.P) G 3 (Scales.rc I.P * err) ∧
    BulkChartSmall I Kt (Scales.rc I.P) E 3 (|Scales.τ₀ I.P| * Scales.rc I.P * err)

/-- The band data of an approximate solution (read on the bulk cover). -/
def TubeBounds {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (Kt : ℝ → ℝ) : Prop :=
  TubeData I (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ) S.err Kt

end Approx
end EinsteinSmallDiameter
