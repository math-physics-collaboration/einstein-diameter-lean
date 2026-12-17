import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.AHClassical.EllipticDefs

/-!
# The classical Atiyah–Hitchin package

**Hypothesis package** (of the conditional theorem `AHClassical.target_of_classical`; the main theorem
assumes none of it, see `AHBuild/`). The structure `AtiyahHitchinClassical` lists what is assumed about the
Atiyah–Hitchin manifold `M₂⁰` (unit scale: the asymptotic circles have length `2π`). The clauses are
statements quoted from the literature
(statements (Q1), (Q2), and the explicit coefficient functions, taken from
Ghezelbash–Mann, equations (3.3), (3.7)–(3.10)), the
statement that there is no `L²` harmonic two-form, and three clauses that follow
from (Q1), (Q2): `orientation`, `r_tendsto` (properness of
the radial function: (C4)) and `principal_dense` (the only orbit that is
not principal is a surface).
Everything else used about `M₂⁰` (the hyperkähler triple, its handedness, the rotation law, the
asymptotics of the end) is derived in Lean from this package (`AHClassical/ToData.lean`).

## Coordinates

The principal orbits are described on the eight-fold cover `ℂ² ∖ 0` of `(0, ∞) × SO(3)/D₂`:
a point `z = (z₁, z₂) = (u₀ + iu₁, u₂ + iu₃)` gives `t = |z|²` and the rotation `R(z) = Ad(U_z)`,
`U_z = [[z₁, −z̄₂], [z₂, z̄₁]]/|z| ∈ SU(2)`. Left multiplication by `SU(2)` on `z` is left multiplication
on `R`; the quaternion group `Q₈ = ⟨i, J⟩` acts on the right and its image in `SO(3)` is `D₂`.
The third column of `t R(z)` is the vector `xh z` of `Construction/AtiyahHitchin.lean`.

For a tangent vector `w = (w₁, w₂) ∈ ℂ²` at `z`, with real coordinates `w = (x₀ + ix₁, x₂ + ix₃)` in the
matrix below, the four one-forms used are (with `t = |z|²`)
* `dt(w)  = 2 Re(z̄₁w₁ + z̄₂w₂)`,
* `σ₁(w)  = −2 Im(z₁w₂ − z₂w₁) / t`,
* `σ₂(w)  =  2 Re(z₁w₂ − z₂w₁) / t`,
* `σ₃(w)  = −2 Im(z̄₁w₁ + z̄₂w₂) / t`.

In real coordinates, `(dt/2, tσ₁/2, tσ₂/2, tσ₃/2)` applied to `w` is `M (x₀, x₁, x₂, x₃)ᵀ` with

    M = [[ u₀,  u₁,  u₂,  u₃],
         [ u₃,  u₂, −u₁, −u₀],
         [−u₂,  u₃,  u₀, −u₁],
         [ u₁, −u₀,  u₃, −u₂]],

a matrix with orthogonal rows of length `|z|` (so the four forms are a coframe on `ℂ² ∖ 0`).
The `σ_l` are the left-invariant forms of convention (C1): `R⁻¹dR = [σ]_×`, hence
`dσ₁ = −σ₂∧σ₃` and cyclically; and `σ₃ = −θ/2` for the model connection `theta` of
`Construction/AtiyahHitchin.lean` (`θ_Y = −2σ₃`).
Only the squares `σ_l ⊗ σ_l` enter the metric, so the sign convention for the `σ_l` does not matter
for the package; it matters only for the derived triple.
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHClassical

open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel

/-- `dt(z)(w) = 2 Re(z̄₁w₁ + z̄₂w₂)`, the differential of `t = |z|²`. -/
noncomputable def dtF (z w : C2) : ℝ := 2 * (conj z.1 * w.1 + conj z.2 * w.2).re

/-- `σ₁(z)(w) = −2 Im(z₁w₂ − z₂w₁)/|z|²` (real coordinates: `2(u₃x₀ + u₂x₁ − u₁x₂ − u₀x₃)/t`). -/
noncomputable def sigma1 (z w : C2) : ℝ := -2 * (z.1 * w.2 - z.2 * w.1).im / sqNorm z

/-- `σ₂(z)(w) = 2 Re(z₁w₂ − z₂w₁)/|z|²` (real coordinates: `2(−u₂x₀ + u₃x₁ + u₀x₂ − u₁x₃)/t`). -/
noncomputable def sigma2 (z w : C2) : ℝ := 2 * (z.1 * w.2 - z.2 * w.1).re / sqNorm z

/-- `σ₃(z)(w) = −2 Im(z̄₁w₁ + z̄₂w₂)/|z|²` (real coordinates: `2(u₁x₀ − u₀x₁ + u₃x₂ − u₂x₃)/t`);
`σ₃ = −θ/2` with `θ = theta` of `Construction/AtiyahHitchin.lean`. -/
noncomputable def sigma3 (z w : C2) : ℝ := -2 * (conj z.1 * w.1 + conj z.2 * w.2).im / sqNorm z

/-- `a² = t (t − 2E)(2E − qt)/(2E)` (Ghezelbash–Mann (3.8)
with `n = 1`, `k = sin(γ/2)`, `q = cos²(γ/2)`, `t = r = 2K(k)`). Here `t = 2K(k)`, `E = E(k)`, `q = 1 − k²`. -/
noncomputable def aSq (t E q : ℝ) : ℝ := t * (t - 2 * E) * (2 * E - q * t) / (2 * E)

/-- `b² = 2E t (t − 2E)/(2E − qt)` (same source). -/
noncomputable def bSq (t E q : ℝ) : ℝ := 2 * E * t * (t - 2 * E) / (2 * E - q * t)

/-- `c² = 2E t (2E − qt)/(t − 2E)` (same source). -/
noncomputable def cSq (t E q : ℝ) : ℝ := 2 * E * t * (2 * E - q * t) / (t - 2 * E)

/-- **The classical metric** at `z ∈ ℂ²`, given the values `E`, `q` at `t = |z|²`:
`g = (b²/t²) dt⊗dt + a² σ₁⊗σ₁ + b² σ₂⊗σ₂ + c² σ₃⊗σ₃`, evaluated on two vectors `v, w`.
This is (Q2), `g_Y = (b/t)² dt² + a²σ₁² + b²σ₂² + c²σ₃²` (Ghezelbash–Mann (3.3): `f² dr² + …`, `f = −b/r`). -/
noncomputable def classicalMetric (E q : ℝ) (z v w : C2) : ℝ :=
  let t := sqNorm z
  bSq t E q / t ^ 2 * (dtF z v * dtF z w) + aSq t E q * (sigma1 z v * sigma1 z w) +
    bSq t E q * (sigma2 z v * sigma2 z w) + cSq t E q * (sigma3 z v * sigma3 z w)

/-- **The classical Atiyah–Hitchin package** (unit scale). Clauses:
* AH1 (fields `Y` … `borelSpace`), the same fields as in `Construction.AtiyahHitchinData`;
* `orientation`: `Y` is oriented (nothing is said about how the orientation relates to anything else);
* (Q1): the action of `SO(3)` (`rot` … `rot_gen_smooth`);
* the radial function `r` (continuous, proper, invariant; (C4));
* (Q2): the principal orbits `{r > π}` (fields `param` … `param_rot`), their density
  (`principal_dense`) and the metric on them (`metric_eq`);
* AH5 (`noL2Harmonic`), verbatim. -/
structure AtiyahHitchinClassical where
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
  /-- Borel structure, used only to state `AH5`. -/
  [measurableSpace : MeasurableSpace Y]
  [borelSpace : BorelSpace Y]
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
  /-- AH5: no non-zero `L²` harmonic 2-form (Hausel–Hunsicker–Mazzeo 2004, §7.1.2; Hitchin 2000). -/
  noL2Harmonic : ∀ β : TauCeti.SmoothForm 𝓘(ℝ, E4) Y ℝ 2,
    TauCeti.mextDerivₗ 𝓘(ℝ, E4) 2 β = 0 →
    TauCeti.SmoothForm.codifferential orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
    (letI : IsContinuousRiemannianBundle E4 (fun y : Y ↦ TangentSpace 𝓘(ℝ, E4) y) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞);
      MeasureTheory.Integrable
        (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) 2 (β.val y) (β.val y))
        (TauCeti.riemannianVolume 𝓘(ℝ, E4) Y)) →
    β = 0

attribute [instance] AtiyahHitchinClassical.metricSpace AtiyahHitchinClassical.chartedSpace
  AtiyahHitchinClassical.isManifold AtiyahHitchinClassical.riemannianBundle
  AtiyahHitchinClassical.isContMDiffRiemannianBundle AtiyahHitchinClassical.isRiemannianManifold
  AtiyahHitchinClassical.completeSpace AtiyahHitchinClassical.connectedSpace
  AtiyahHitchinClassical.secondCountable AtiyahHitchinClassical.measurableSpace
  AtiyahHitchinClassical.borelSpace

end EinsteinSmallDiameter.AHClassical
