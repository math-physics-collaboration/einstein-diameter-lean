import EinsteinSmallDiameter.Assembly.MetricRescale
import EinsteinSmallDiameter.Existence.Data

/-!
# From a smooth Einstein metric to `ClosedEinsteinSevenManifold`


Given a closed connected smooth 7-manifold (`Existence.SevenManifold`) and a smooth Riemannian
metric `g` on it with `Ric(g) = 6 g`, the structure `ClosedEinsteinSevenManifold` of
`MainStatement.lean` is obtained by installing `g` as the `RiemannianBundle` instance and the
Riemannian distance as the `MetricSpace` instance (`TauCeti.MetricSpace.ofRiemannianMetric`,
whose topology is the manifold topology by definition). Its diameter is bounded by any bound on
the Riemannian distances of `g`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Bundle Manifold

namespace EinsteinSmallDiameter
namespace Assembly

open Existence

/-- **Node A7 (construction).** A closed connected smooth 7-manifold with a smooth metric `g`
satisfying `Ric(g) = 6 g` is a `ClosedEinsteinSevenManifold` (the underlying type is `S.M`, the
metric space structure is the Riemannian distance of `g`). -/
noncomputable def closedEinsteinOfMetric (S : SevenManifold) (g : Metric7 S.M)
    (hRic : ∀ x : S.M, (letI : RiemannianBundle (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
        ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) S.M).ricciTensor x =
        (6 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, E7) x))) :
    ClosedEinsteinSevenManifold :=
  letI : RiemannianBundle (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, E7) ∞ E7 (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  letI : IsContinuousRiemannianBundle E7 (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, E7)) (n := ∞) (F := E7) (V := fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x)
  letI : MetricSpace S.M := TauCeti.MetricSpace.ofRiemannianMetric 𝓘(ℝ, E7) S.M
  { M := S.M
    metricSpace := inferInstance
    chartedSpace := S.charted
    isManifold := S.isManifold
    riemannianBundle := inferInstance
    isContMDiffRiemannianBundle := inferInstance
    isRiemannianManifold := inferInstance
    compactSpace := S.compact
    connectedSpace := S.connected
    ricci_eq := hRic }

/-- The Riemannian distance of `g` computed with `g` installed as the ambient instance equals the
one computed on the copy `WithMetric g`.

Proof: `TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul` with `C = 1`, since the ambient
norm is `‖v‖² = g(v,v)`. -/
theorem riemannianEDist_eq_withMetric (S : SevenManifold) (g : Metric7 S.M) (x y : S.M) :
    (letI : RiemannianBundle (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) := ⟨g.toRiemannianMetric⟩;
      riemannianEDist 𝓘(ℝ, E7) x y) =
      riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric g x)
        (TauCeti.WithMetric.toWithMetric g y) := by
  let _ : RiemannianBundle (fun x : S.M ↦ TangentSpace 𝓘(ℝ, E7) x) := ⟨g.toRiemannianMetric⟩
  have h := TauCeti.WithMetric.riemannianEDist_toWithMetric_eq_mul (g := g) (C := 1) one_ne_zero
    (fun z v ↦ by
      rw [NNReal.coe_one, one_pow, one_mul, ← real_inner_self_eq_norm_sq]
      rfl) x y
  rw [h, ENNReal.coe_one, one_mul]

/-- **Node A7 (diameter).** If all Riemannian distances of `g` are at most `D ≥ 0`, the diameter of
`closedEinsteinOfMetric S g hRic` is at most `D`.

Proof: `Metric.diam_le_of_forall_dist_le`; `dist = (riemannianEDist).toReal`
(`TauCeti.IsRiemannianManifold.dist_eq_toReal_riemannianEDist`, here by definition of
`MetricSpace.ofRiemannianMetric`) and `riemannianEDist_eq_withMetric`. -/
theorem diam_closedEinsteinOfMetric_le (S : SevenManifold) (g : Metric7 S.M) (hRic) {D : ℝ}
    (hD : 0 ≤ D)
    (h : ∀ x y : S.M, riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric g x)
        (TauCeti.WithMetric.toWithMetric g y) ≤ ENNReal.ofReal D) :
    Metric.diam (Set.univ : Set (closedEinsteinOfMetric S g hRic).M) ≤ D := by
  refine Metric.diam_le_of_forall_dist_le hD fun x _ y _ ↦ ?_
  have hxy := (riemannianEDist_eq_withMetric S g x y).trans_le (h x y)
  exact ENNReal.toReal_le_of_le_ofReal hD hxy

end Assembly
end EinsteinSmallDiameter
