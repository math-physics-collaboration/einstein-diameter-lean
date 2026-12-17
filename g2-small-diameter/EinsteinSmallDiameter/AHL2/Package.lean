import EinsteinSmallDiameter.AHClassical.Package

/-!
# The Atiyah–Hitchin geometry package (without the `L²` clause)

**Hypothesis package.** The structure `AtiyahHitchinGeometry` lists the properties of the
Atiyah–Hitchin manifold `M₂⁰` (unit scale) that the conditional theorem `AHL2.target_of_geometry` uses;
`AHBuild.ahGeometry` constructs an instance, so the main theorem assumes none of them. It is the classical
package `AHClassical.AtiyahHitchinClassical` (file `AHClassical/Package.lean`) with three fields removed:

* `noL2Harmonic` (clause AH5: no non-zero `L²` harmonic two-form) is a theorem,
  `AHL2.noL2Harmonic` (file `AHL2/NoL2Harmonic.lean`), proved from the remaining clauses;
* `measurableSpace`, `borelSpace` existed only to state AH5; the construction uses the Borel σ-algebra
  `borel G.Y` (`AHL2/Defs.lean`), which is the only σ-algebra satisfying `BorelSpace`.

Every remaining field is copied verbatim, with its docstring, from `AHClassical/Package.lean`.

## What a reader has to read

This file and the definitions it uses, all in two files:
* `AHClassical/Package.lean`: the module docstring (coordinates, the one-forms) and the definitions
  `dtF`, `sigma1`, `sigma2`, `sigma3`, `aSq`, `bSq`, `cSq`, `classicalMetric` (reused here by import,
  not copied);
* `Construction/AtiyahHitchin.lean`: `E4`, `SO3`, `C2`, `sqNorm`, `xh`, `basis`, `Jq`, `Q8Rel`, `rotAxis`,
  `rotSO3`, `pullMetric`;
* `AHClassical/EllipticDefs.lean`: `ellipticK`, `ellipticE` (the complete elliptic integrals).

The only Tau Ceti notion in the fields is `TauCeti.Manifold.Orientation`; the remaining notions are
Mathlib's (`IsManifold`, `RiemannianBundle`, `IsRiemannianManifold`, `ContMDiff`, `IsLocalDiffeomorphOn`).
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

/-- **The Atiyah–Hitchin geometry package** (unit scale). Clauses:
* AH1 (fields `Y` … `secondCountable`), the same fields as in `AHClassical.AtiyahHitchinClassical`
  except the Borel structure;
* `orientation`: `Y` is oriented (nothing is said about how the orientation relates to anything else);
* (Q1): the action of `SO(3)` (`rot` … `rot_gen_smooth`);
* the radial function `r` (continuous, proper, invariant; (C4));
* (Q2): the principal orbits `{r > π}` (fields `param` … `param_rot`), their density
  (`principal_dense`) and the metric on them (`metric_eq`).
There is no `L²` clause: AH5 is proved (`AHL2.noL2Harmonic`). -/
structure AtiyahHitchinGeometry where
  /-- AH1: the underlying set. -/
  Y : Type
  [metricSpace : MetricSpace Y]
  [chartedSpace : ChartedSpace E4 Y]
  [isManifold : IsManifold 𝓘(ℝ, E4) ∞ Y]
  [riemannianBundle : RiemannianBundle (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y)]
  [isContMDiffRiemannianBundle :
    IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y)]
  /-- AH1: the distance of `Y` is the Riemannian distance. -/
  [isRiemannianManifold : IsRiemannianManifold 𝓘(ℝ, E4) Y]
  /-- AH1: completeness ((Q1): "a complete smooth Riemannian metric"). -/
  [completeSpace : CompleteSpace Y]
  /-- (Q1): `Y` is connected. -/
  [connectedSpace : ConnectedSpace Y]
  [secondCountable : SecondCountableTopology Y]
  /-- `Y` is oriented (`M₂⁰` is orientable: (C3) and the Atiyah–Hitchin extension lemma, (a)). Nothing
  is assumed about which of the two orientations this is: the construction uses it or its negative. -/
  orientation : TauCeti.Manifold.Orientation 𝓘(ℝ, E4) Y (Fin 4)
  /-- (Q1): the action of `SO(3)`. -/
  rot : SO3 → Y → Y
  rot_one : ∀ y, rot 1 y = y
  rot_mul : ∀ A B y, rot (A * B) y = rot A (rot B y)
  /-- (Q1): joint continuity. -/
  rot_continuous : Continuous fun p : SO3 × Y ↦ rot p.1 p.2
  /-- (Q1): each rotation is an isometry. -/
  rot_isometry : ∀ A, Isometry (rot A)
  /-- (Q1): each rotation is smooth. -/
  rot_smooth : ∀ A, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (rot A)
  /-- (Q1), "a smooth action": the rotations about each coordinate axis act smoothly, jointly in the
  angle and the point (so that their generators are smooth vector fields). -/
  rot_gen_smooth : ∀ j : Fin 3,
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4) ∞ (fun p : ℝ × Y ↦ rot (rotSO3 j p.1) p.2)
  /-- The radial function ((C4)). It is `t` on the principal orbits (`r_param` below). On the
  real manifold it equals `π` on the bolt; that is not assumed. -/
  r : Y → ℝ
  r_continuous : Continuous r
  r_nonneg : ∀ y, 0 ≤ r y
  /-- `r` is proper ((C4)). -/
  r_tendsto : Filter.Tendsto r (Filter.cocompact Y) Filter.atTop
  /-- `r` is `SO(3)`-invariant (it is a function of the orbit). -/
  r_rot : ∀ A y, r (rot A y) = r y
  /-- (Q2): the parametrization of the principal orbits `Y° = {r > π}` by the eight-fold cover
  `{z ∈ ℂ² | |z|² > π}` of `(π, ∞) × SO(3)/D₂`, `z ↦ (|z|², R(z) D₂)`. -/
  param : C2 → Y
  /-- (Q2): `param` is smooth on `{|z|² > π}`. -/
  param_smooth : ContMDiffOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ param {z | Real.pi < sqNorm z}
  /-- (Q2): `param` is a local diffeomorphism on `{|z|² > π}`. -/
  param_localDiffeo : IsLocalDiffeomorphOn 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ param {z | Real.pi < sqNorm z}
  /-- (Q2): `t = |z|²` is the radial function. -/
  r_param : ∀ z, Real.pi < sqNorm z → r (param z) = sqNorm z
  /-- (Q2): `param` covers the principal orbits `{r > π}`. -/
  param_surj : ∀ y, Real.pi < r y → ∃ z, Real.pi < sqNorm z ∧ param z = y
  /-- (Q2): the fibres of `param` are the `Q₈`-orbits (so `{r > π} ≅ (π, ∞) × SO(3)/D₂`). -/
  param_eq_iff : ∀ z z', Real.pi < sqNorm z → Real.pi < sqNorm z' → (param z = param z' ↔ Q8Rel z z')
  /-- (Q2): `SO(3)`-equivariance: for `L ∈ SU(2)` (a real-linear isometry of `ℂ²` commuting with `i`
  and `J`) inducing the rotation `A` on `xh`, `param (L z) = rot A (param z)`. -/
  param_rot : ∀ (L : C2 →L[ℝ] C2) (A : SO3), (∀ z, sqNorm (L z) = sqNorm z) →
    (∀ z, L (Complex.I • z) = Complex.I • L z) → (∀ z, L (Jq z) = Jq (L z)) →
    (∀ z, xh (L z) = Matrix.mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (xh z)) →
    ∀ z, Real.pi < sqNorm z → param (L z) = rot A (param z)
  /-- The principal orbits are dense (by (Q1) the only other orbit is the bolt `ℝP²`, of codimension 2). -/
  principal_dense : Dense {y | Real.pi < r y}
  /-- **(Q2), the metric.** At `z` with `|z|² = t = 2K(k)`, `0 < k < 1`, the metric pulled back by `param`,
  in the real basis of `ℂ²`, is `(b²/t²) dt² + a²σ₁² + b²σ₂² + c²σ₃²` with `E = E(k)`, `q = 1 − k²`.
  (Every `t > π` is `2K(k)` for exactly one `k ∈ (0, 1)`; that is proved, not assumed.) -/
  metric_eq : ∀ k : ℝ, 0 < k → k < 1 → ∀ z : C2, sqNorm z = 2 * ellipticK k → ∀ a b : Fin 4,
    pullMetric param z a b = classicalMetric (ellipticE k) (1 - k ^ 2) z (basis a) (basis b)

attribute [instance] AtiyahHitchinGeometry.metricSpace AtiyahHitchinGeometry.chartedSpace
  AtiyahHitchinGeometry.isManifold AtiyahHitchinGeometry.riemannianBundle
  AtiyahHitchinGeometry.isContMDiffRiemannianBundle AtiyahHitchinGeometry.isRiemannianManifold
  AtiyahHitchinGeometry.completeSpace AtiyahHitchinGeometry.connectedSpace
  AtiyahHitchinGeometry.secondCountable

end EinsteinSmallDiameter.AHL2
