import EinsteinSmallDiameter.MainStatement
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Distance

/-!
# Constant rescaling of a metric and comparison of distances


The final normalisation (scale to `|τ₀| = 4`) is done here on the
*metric*, not on the 3-form: if `Ric(g) = (3/8) τ₀² g` then `c g` with `c = τ₀²/16` satisfies
`Ric(c g) = 6 (c g)`, because the Ricci tensor of a constant multiple of a metric is unchanged.
Distances of `c g` are `√c = |τ₀|/4` times those of `g`.

All statements are in the bundled style of Tau Ceti: metrics are terms of
`Bundle.ContMDiffRiemannianMetric`, installed locally with `letI` or compared through
`TauCeti.WithMetric`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Bundle Manifold

namespace EinsteinSmallDiameter
namespace Assembly

/-- Smooth Riemannian metrics on a manifold modelled on `E7`. -/
abbrev Metric7 (M : Type) [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M] :
    Type :=
  ContMDiffRiemannianMetric 𝓘(ℝ, E7) ∞ E7 (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]

/-- The metric `c • g` for a constant `c > 0`. -/
noncomputable def constRescale (g : Metric7 M) (c : ℝ) (hc : 0 < c) : Metric7 M :=
  g.rescale (fun _ ↦ c) contMDiff_const fun _ ↦ hc

/-- **Node A5 (normalisation `|τ₀| = 4`).** If `Ric(g) = k g` and `c · 6 = k`
with `c > 0`, then `Ric(c g) = 6 (c g)`.

Proof: Tau Ceti's
`Bundle.ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_rescale_const_eq_smul_inner_iff`
(`c g` is Einstein with constant `k'` iff `g` is Einstein with constant `c k'`), with `k' = 6`. -/
theorem ricci_rescale_eq_six [T2Space M] (g : Metric7 M) {c k : ℝ}
    (hc : 0 < c) (hk : c * 6 = k)
    (hRic : ∀ x : M, (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
        ⟨g.toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
        k • innerₗ (TangentSpace 𝓘(ℝ, E7) x)))
    (x : M) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x) :=
        ⟨(constRescale g c hc).toRiemannianMetric⟩;
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
        (6 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, E7) x)) := by
  rw [constRescale,
    Bundle.ContMDiffRiemannianMetric.ricciTensor_leviCivitaConnection_rescale_const_eq_smul_inner_iff
      g hc x 6, hk]
  exact hRic x

/-- **Node A6, comparison.** If `g'(v,v) ≤ K² g(v,v)` for all tangent vectors, then
`d_{g'} ≤ K d_g` (Riemannian extended distances, on the copies `WithMetric g'`, `WithMetric g`).

Proof: `TauCeti.WithMetric.riemannianEDist_toWithMetric_le_mul_toWithMetric`. -/
theorem riemannianEDist_withMetric_le (g g' : Metric7 M) {K : ℝ≥0}
    (hK : K ≠ 0) (h : ∀ x (v : TangentSpace 𝓘(ℝ, E7) x), g'.inner x v v ≤ (K : ℝ) ^ 2 * g.inner x v v)
    (x y : M) :
    riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric g' x) (TauCeti.WithMetric.toWithMetric g' y) ≤
      K * riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric g x) (TauCeti.WithMetric.toWithMetric g y) :=
  TauCeti.WithMetric.riemannianEDist_toWithMetric_le_mul_toWithMetric hK h x y

/-- **Node A6, rescaling.** Distances of `c g` are at most `√c` times those of `g` (in fact equal;
only the upper bound is used).

Proof: the comparison above with `K = √c`: `(c g)(v,v) = c · g(v,v) = (√c)² g(v,v)`
(`Bundle.ContMDiffRiemannianMetric.rescale_inner`, `Real.sq_sqrt`). -/
theorem riemannianEDist_rescale_le (g : Metric7 M) {c : ℝ} (hc : 0 < c)
    (x y : M) :
    riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric (constRescale g c hc) x)
        (TauCeti.WithMetric.toWithMetric (constRescale g c hc) y) ≤
      ENNReal.ofReal (Real.sqrt c) *
        riemannianEDist 𝓘(ℝ, E7) (TauCeti.WithMetric.toWithMetric g x) (TauCeti.WithMetric.toWithMetric g y) := by
  have hK : (⟨Real.sqrt c, Real.sqrt_nonneg c⟩ : ℝ≥0) ≠ 0 := by
    intro h
    have : Real.sqrt c = 0 := congrArg Subtype.val h
    exact (Real.sqrt_pos.2 hc).ne' this
  have := riemannianEDist_withMetric_le g (constRescale g c hc) hK (fun z v ↦ by
    rw [constRescale, Bundle.ContMDiffRiemannianMetric.rescale_inner]
    change c * g.inner z v v ≤ Real.sqrt c ^ 2 * g.inner z v v
    rw [Real.sq_sqrt hc.le]) x y
  convert this using 2
  rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (Real.sqrt_nonneg c)]
  rfl

end Assembly
end EinsteinSmallDiameter
