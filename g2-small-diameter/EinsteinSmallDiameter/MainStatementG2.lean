import EinsteinSmallDiameter.MainStatement
import EinsteinSmallDiameter.NearlyParallel.Defs

/-!
# The target statement with its nearly parallel G₂-structure

For every `ε > 0` there is a closed connected Riemannian 7-manifold of diameter `< ε` carrying a
nearly parallel G₂-structure `dφ = 4 ⋆φ` whose metric is the metric of the manifold.

`ClosedNearlyParallelG2Manifold` extends `ClosedEinsteinSevenManifold` (`MainStatement.lean`), so it
keeps the field `ricci_eq : Ric = 6 g`, and `TargetG2 → Target` is the projection to the parent.
(`Ric = 6 g` also follows from the two new fields by `NearlyParallel.ricci_eq_six_of_nearlyParallel`.)

The new field `g2` is a `NearlyParallel.NearlyParallelG2 M` (`NearlyParallel/Defs.lean`) for the
instances of the parent: the manifold structure, the `RiemannianBundle` (the metric `g` of `M`) and
its distance. Its field `frame` says that at every point some `g`-orthonormal basis is a G₂ frame of
`φ` (coefficients `G2.phiC` of the standard form `φ₀`, orientation `vol = -e⁰¹²³⁴⁵⁶`), so `g` is the metric
of `φ`; its field `eqn` is `dφ = τ₀ ⋆φ` with Tau Ceti's exterior derivative and Hodge star.

Sign of `τ₀`: `τ₀ = 4` is a normalisation, not a restriction. If `(φ, o, τ₀)` is nearly parallel, so is
`(-φ, -o, -τ₀)`, with the same metric: for a G₂ frame `b` of `φ`, `-b` is a G₂ frame of `-φ` with the
opposite orientation, and reversing the orientation changes the sign of `⋆`. (The rescaling step of the
proof, `G2Export/Scale.lean`, allows both signs of the scaling factor.)

This file contains the statement only.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter

/-- A closed connected Riemannian 7-manifold with `Ric = 6 g` together with a nearly parallel
G₂-structure `dφ = 4 ⋆φ` whose metric is the Riemannian metric of the manifold. -/
structure ClosedNearlyParallelG2Manifold extends ClosedEinsteinSevenManifold where
  /-- The nearly parallel G₂-structure (orientation `o`, 3-form `φ`, constant `τ₀`), for the
  metric of `M`. -/
  g2 : NearlyParallel.NearlyParallelG2 M
  /-- The normalisation `dφ = 4 ⋆φ`. -/
  tau_eq : g2.τ₀ = 4

/-- **TargetG2.** For every `ε > 0` there is a closed connected Riemannian 7-manifold of diameter
`< ε` with a nearly parallel G₂-structure `dφ = 4 ⋆φ` for its metric (and `Ric = 6 g`). -/
def TargetG2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ClosedNearlyParallelG2Manifold, Metric.diam (Set.univ : Set X.M) < ε

end EinsteinSmallDiameter
