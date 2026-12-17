import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Lemma S2, part 1: a Riemannian manifold with a proper Lipschitz function is complete

Abstract lemmas, no reference to the Atiyah–Hitchin construction.

* `properSpace_of_lipschitzWith_tendsto`: a pseudometric space carrying a Lipschitz function
  `f : M → ℝ` with `f → +∞` along the cocompact filter is proper (closed balls lie in sublevel sets of
  `f`, which lie in compact sets);
* `properSpace_of_norm_mfderiv_le`: the same for a Riemannian manifold whose distance is the
  Riemannian one (`IsRiemannianManifold`) and a `C¹` function `f` with `‖df‖ ≤ C` (Lipschitz by
  `TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le`); hence complete.
-/

open Filter Bornology Manifold Bundle
open scoped NNReal Topology Manifold

namespace EinsteinSmallDiameter.AHBuild.SpaceS2Aux1

/-- A pseudometric space with a Lipschitz function `f : M → ℝ` tending to `+∞` along the cocompact
filter is proper: the closed ball `B(x, R)` lies in `{f ≤ f x + L R}`, which lies in a compact set. -/
theorem properSpace_of_lipschitzWith_tendsto {M : Type*} [PseudoMetricSpace M] {f : M → ℝ}
    {L : ℝ≥0} (hf : LipschitzWith L f) (hp : Tendsto f (cocompact M) atTop) : ProperSpace M := by
  refine ⟨fun x R => ?_⟩
  have hev := hp.eventually (eventually_gt_atTop (f x + L * R))
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 hev
  refine hK.of_isClosed_subset Metric.isClosed_closedBall fun y hy => ?_
  by_contra hyK
  have h1 : f x + L * R < f y := hKs hyK
  have h2 : dist (f y) (f x) ≤ L * dist y x := hf.dist_le_mul y x
  have h3 : dist y x ≤ R := hy
  have h4 : L * dist y x ≤ L * R := mul_le_mul_of_nonneg_left h3 L.coe_nonneg
  have h5 : f y - f x ≤ dist (f y) (f x) := by
    rw [Real.dist_eq]; exact le_abs_self _
  linarith

/-- **A Riemannian manifold with a proper `C¹` function of bounded differential is proper (hence
complete).** `M` carries a pseudometric whose distance is the Riemannian one; `f : M → ℝ` is `C¹`,
`‖df_x(v)‖ ≤ C ‖v‖` for all tangent vectors, and `f → +∞` along the cocompact filter. -/
theorem properSpace_of_norm_mfderiv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {C : ℝ≥0} (hC0 : C ≠ 0)
    (hC : ∀ x (v : TangentSpace I x), ‖mfderiv I 𝓘(ℝ, ℝ) f x v‖ ≤ C * ‖v‖)
    (hp : Tendsto f (cocompact M) atTop) : ProperSpace M :=
  properSpace_of_lipschitzWith_tendsto
    (TauCeti.IsRiemannianManifold.lipschitzWith_of_norm_mfderiv_le hf hC0 hC) hp

/-- The same with a bound stated with the norm of `ℝ` (the tangent spaces of `ℝ` are `ℝ`). -/
theorem properSpace_of_abs_mfderiv_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M]
    [Bundle.RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsRiemannianManifold I M]
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) 1 f) {C : ℝ≥0} (hC0 : C ≠ 0)
    (hC : ∀ x (v : TangentSpace I x), |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) f x v)| ≤ C * ‖v‖)
    (hp : Tendsto f (cocompact M) atTop) : ProperSpace M := by
  refine properSpace_of_norm_mfderiv_le hf hC0 (fun x v => ?_) hp
  rw [norm_tangentSpace_vectorSpace]
  exact hC x v

end EinsteinSmallDiameter.AHBuild.SpaceS2Aux1
