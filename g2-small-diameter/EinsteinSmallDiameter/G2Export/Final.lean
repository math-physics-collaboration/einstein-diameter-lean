import EinsteinSmallDiameter.G2Export.Chain
import EinsteinSmallDiameter.G2Export.Sanity
import EinsteinSmallDiameter.AHBuild.Final

/-!
# L8: the unconditional theorem with its nearly parallel G₂-structure

`targetG2 : TargetG2` (`MainStatementG2.lean`): for every `ε > 0` a closed connected Riemannian
7-manifold of diameter `< ε` with a nearly parallel G₂-structure `dφ = 4 ⋆φ` for its metric (and
`Ric = 6 g`). No hypothesis; proved by `targetG2_of_geometry` applied to the constructed
Atiyah–Hitchin geometry `AHBuild.ahGeometry`. `target_of_targetG2` shows that `TargetG2` implies the
original `Target` (projection to the parent structure).

Audit: `audit/G2Axioms.lean`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace G2Export

/-- **The main theorem with the G₂-structure, unconditional.** -/
theorem targetG2 : TargetG2 := targetG2_of_geometry AHBuild.ahGeometry

/-- `TargetG2` implies `Target` (`MainStatement.lean`): forget the G₂-structure. -/
theorem target_of_targetG2 (h : TargetG2) : Target := fun ε hε ↦
  let ⟨X, hX⟩ := h ε hε
  ⟨X.toClosedEinsteinSevenManifold, hX⟩

/-- Sanity: the field `ricci_eq` of a `ClosedNearlyParallelG2Manifold` is redundant; `Ric = 6 g`
follows from the G₂-structure and `τ₀ = 4` by L1 (`NearlyParallel.ricci_eq_six_of_nearlyParallel`).
So the package is not weaker than intended. -/
theorem ricci_eq_of_g2 (X : ClosedNearlyParallelG2Manifold) (x : X.M) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) X.M).ricciTensor x =
      (6 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, E7) x) :=
  NearlyParallel.ricci_eq_six_of_nearlyParallel X.g2 (Or.inl X.tau_eq) x

/-- Sanity: the metric of `X` is the metric `g_φ` of the 3-form of its G₂-structure (`φ_x` is
positive and `⟪u, v⟫ = formInner (φ_x) u v`, `G2Export/Sanity.lean`). -/
theorem inner_eq_formInner_g2 (X : ClosedNearlyParallelG2Manifold) (x : X.M)
    (u v : TangentSpace 𝓘(ℝ, E7) x) :
    Existence.IsPositive (Existence.atPoint (k := 3) X.g2.φ.val x) ∧
      inner ℝ u v = Assembly.formInner (Existence.atPoint (k := 3) X.g2.φ.val x) u v :=
  ⟨isPositive_of_nearlyParallel X.g2 x, inner_eq_formInner_of_nearlyParallel X.g2 x u v⟩

end G2Export
end EinsteinSmallDiameter
