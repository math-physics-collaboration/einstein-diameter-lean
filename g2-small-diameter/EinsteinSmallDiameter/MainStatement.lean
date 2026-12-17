import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Einstein
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The target statement

For every `ε > 0` there is a closed connected Riemannian 7-manifold with `Ric = 6 g`
and diameter less than `ε`.

Only definitions of Mathlib and Tau Ceti occur in the statement:
* `ChartedSpace`, `IsManifold` : smooth manifold modelled on `ℝ⁷`;
* `Bundle.RiemannianBundle`, `IsContMDiffRiemannianBundle` : smooth Riemannian metric;
* `IsRiemannianManifold` : the distance of the metric space `M` is the Riemannian distance;
* `CovariantDerivative.leviCivitaConnection`, `CovariantDerivative.ricciTensor`;
* `Metric.diam`.

This file contains the statement only: it is the one thing a reader has to check by hand.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter

/-- The model space `ℝ⁷` with its Euclidean inner product. It is a definition, not an
abbreviation, only to keep typeclass search fast; its structure is that of
`EuclideanSpace ℝ (Fin 7)`, by the three instances below. -/
def E7 : Type := EuclideanSpace ℝ (Fin 7)

noncomputable instance : NormedAddCommGroup E7 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 7)))

noncomputable instance : InnerProductSpace ℝ E7 :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 7)))

instance : FiniteDimensional ℝ E7 :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 7)))

/-- A closed connected Riemannian 7-manifold with `Ric = 6 g`. -/
structure ClosedEinsteinSevenManifold where
  /-- The underlying set. -/
  M : Type
  [metricSpace : MetricSpace M]
  [chartedSpace : ChartedSpace E7 M]
  [isManifold : IsManifold 𝓘(ℝ, E7) ∞ M]
  [riemannianBundle : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]
  [isContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E7) ∞ E7 (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]
  /-- The distance of `M` is the Riemannian distance. -/
  [isRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, E7) M]
  [compactSpace : CompactSpace M]
  [connectedSpace : ConnectedSpace M]
  /-- The Einstein equation `Ric = 6 g`. -/
  ricci_eq : ∀ x : M, (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
    (6 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, E7) x)

attribute [instance] ClosedEinsteinSevenManifold.metricSpace
  ClosedEinsteinSevenManifold.chartedSpace ClosedEinsteinSevenManifold.isManifold
  ClosedEinsteinSevenManifold.riemannianBundle
  ClosedEinsteinSevenManifold.isContMDiffRiemannianBundle
  ClosedEinsteinSevenManifold.isRiemannianManifold ClosedEinsteinSevenManifold.compactSpace
  ClosedEinsteinSevenManifold.connectedSpace

/-- **Target.** For every `ε > 0` there is a closed connected Riemannian 7-manifold with
`Ric = 6 g` and diameter `< ε`. -/
def Target : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X : ClosedEinsteinSevenManifold, Metric.diam (Set.univ : Set X.M) < ε

end EinsteinSmallDiameter
