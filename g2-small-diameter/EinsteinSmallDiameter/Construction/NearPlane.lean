import EinsteinSmallDiameter.Construction.Bulk
import EinsteinSmallDiameter.Construction.Core
import EinsteinSmallDiameter.Construction.NearPlaneAux1
import Mathlib.Tactic.Group

/-!
# The identification of the cores with the bulk near the planes

**How it is packaged.** The identification of `N × Y_{R<r<r₁}` with the bulk
over the tube of a plane is the composite of the product chart `Ψ_P`, the bundle isomorphism
`Υ_P : P̃|_{T_P∖P} ≅ X_P^*P₀` (uniqueness on the simply connected tube) and the end map
`Φ_Y` of the Atiyah–Hitchin manifold (clause AH4). Since `P₀`, `Υ_P` and AH4
are not constructed here, the **result** of this step is packaged in the structure
`NearPlaneData`: for each family `F` a map `ν F : CoreCover → Bulk` (meaningful on
`{R < g_s r_Y}`) with the properties the gluing needs. Specification:
`ν F (n, y) = [Υ_{P_F}⁻¹(Ψ_{P_F}(n, X(y)), ψ(y))]`, where `(X, ψ) = Φ_Y(y)` scaled by `g_s` and
`P_F` is the base plane of family `F`.
-/

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Construction.AHEndModel

namespace EinsteinSmallDiameter.Construction

open EinsteinSmallDiameter.Nil

/-- **Lemma (C15).** **The sign `χ_P` is `±1`**: if two lifts `a, b` of the
same element commute with a fibre-reversing element `s` (which inverts the fibre rotations,
`s u s⁻¹ = u⁻¹` for `u = a b⁻¹`), then `u = a b⁻¹` satisfies `u² = 1`.

Proof plan: `s u s⁻¹ = s a s⁻¹ (s b s⁻¹)⁻¹ = a b⁻¹ = u` (`mul_inv_rev`, `hsa`, `hsb`), and also
`= u⁻¹` by hypothesis; so `u = u⁻¹`, `u * u = 1` (`inv_eq_iff_mul_eq_one`, `group`). -/
theorem chi_sq_eq_one {E : Type*} [Group E] {a b s : E} (hsa : s * a = a * s) (hsb : s * b = b * s)
    (hinv : s * (a * b⁻¹) * s⁻¹ = (a * b⁻¹)⁻¹) : (a * b⁻¹) * (a * b⁻¹) = 1 := by
  have h1 : s * (a * b⁻¹) * s⁻¹ = a * b⁻¹ := by
    have : s * b⁻¹ = b⁻¹ * s := by
      calc s * b⁻¹ = b⁻¹ * (b * s) * b⁻¹ := by group
        _ = b⁻¹ * (s * b) * b⁻¹ := by rw [hsb]
        _ = b⁻¹ * s := by group
    calc s * (a * b⁻¹) * s⁻¹ = (s * a) * b⁻¹ * s⁻¹ := by group
      _ = a * (s * b⁻¹) * s⁻¹ := by rw [hsa]; group
      _ = a * b⁻¹ := by rw [this]; group
  rw [h1] at hinv
  exact mul_eq_one_iff_eq_inv.mpr hinv

/-- **Lemma (C15).** **Uniqueness of prequantum bundles over a simply connected base**
(used for `Υ_P` and the radial gauge lemma): two prequantum circle bundles with connection (trivial group)
with the same curvature over a simply connected manifold are isomorphic: there is a smooth map
`Ψ : P₁ → P₂` commuting with the projections and the circle actions with `Ψ^*θ₂ = θ₁` (the connection
identity is part of the conclusion: `NearPlaneData'.lift_theta` needs it).

Proof plan: pick base points `p₁, p₂` over the same `b₀`. For `b` choose a path from `b₀`; the
horizontal lifts (solutions of `θ = 0` along the path, an ODE in a local section where
`θ = g_s dψ + α`) define `Ψ` on the fibre over `b`; independence of the path: the holonomy around a
loop is `exp(i/g_s ∫_D F)` for a spanning disc `D` (simple connectivity) in both bundles. Smoothness
from local sections (`local_section`). No library support for parallel transport exists; it is only needed to *construct* `NearPlaneData`.

Proved from the three lemmas `pu_exists_local`, `pu_unique_local`, `pu_glue` of
`NearPlaneAux1.lean`. -/
theorem prequantum_unique {EB HB : Type} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
    [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
    {B : Type} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [SimplyConnectedSpace B]
    {F : TauCeti.SmoothForm IB B ℝ 2} {gs : ℝ} {EP HP : Type} [NormedAddCommGroup EP]
    [NormedSpace ℝ EP] [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
    [CompleteSpace EP] [IP.Boundaryless] [FiniteDimensional ℝ EB] (hgs : gs ≠ 0)
    (D₁ D₂ : EqPrequantumDatum IB B F Unit 1 1 gs IP) :
    ∃ Ψ : D₁.P → D₂.P, ∃ hΨ : ContMDiff IP IP ∞ Ψ, (∀ p, D₂.proj (Ψ p) = D₁.proj p) ∧
      (∀ t p, Ψ (D₁.rot t p) = D₂.rot t (Ψ p)) ∧ Function.Bijective Ψ ∧
      TauCeti.SmoothForm.mpullback Ψ hΨ D₂.θ = D₁.θ :=
  NearPlaneAux.prequantum_unique' hgs D₁ D₂

variable {P : Params} {AH : AtiyahHitchinData} {F : TauCeti.SmoothForm 𝓘(ℝ, E6) HcircOpens ℝ 2}

/-- **The result of the near-plane identification, packaged**: for each family `F`
a map `ν F` from the core model to the bulk which, on the overlap `{R < g_s r_Y}`, is a local
diffeomorphism, invariant under `Π_σ`, radius preserving, injective modulo `Π_σ` and across
families, and whose images cover `{r_bulk < r₁}`. -/
structure NearPlaneData (D : BulkDatum P F) where
  /-- The identification of the core model of family `F` with the bulk near the planes of `F`. -/
  ν : Fam → CoreCover P AH → Bulk D
  /-- `ν F` is a local diffeomorphism on the overlap. -/
  ν_localDiffeo : ∀ Fm, IsLocalDiffeomorphOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (ν Fm)
    {q | P.R < P.gs * AH.r q.1.2}
  /-- `ν F` is invariant under the stabiliser `Π_σ` (it descends to the core). -/
  ν_invariant : ∀ Fm (g : coreGroup) q, ν Fm (g • q) = ν Fm q
  /-- `ν F` preserves the radius (`r_P = g_s r_Y` on the AH end, AH4). -/
  ν_radius : ∀ Fm q, P.R < P.gs * AH.r q.1.2 → rBulk D (ν Fm q) = P.gs * AH.r q.1.2
  /-- Injectivity modulo `Π_σ`, and the four families do not overlap (`tubes_disjoint`). -/
  ν_inj : ∀ Fm Fm' q q', P.R < P.gs * AH.r q.1.2 → P.R < P.gs * AH.r q'.1.2 →
    ν Fm q = ν Fm' q' → Fm = Fm' ∧ ∃ g : coreGroup, g • q = q'
  /-- Every bulk point with `r < r₁` is in the image (`Γ` is transitive on the planes of a
  family, `lem_planes_d_transitive`). -/
  ν_surj : ∀ x, rBulk D x < P.r1 → ∃ Fm q, P.R < P.gs * AH.r q.1.2 ∧ ν Fm q = x


/-! ### The near-plane identification with its overlap formula (`NearPlaneData'`)

`NearPlaneData` does not tie `ν` to the product-chart coordinates near the
plane, to the Taub–NUT coordinates of the end of `Y` (AH4), or to the connection; `NearPlaneData'` adds exactly
this description:
* a bundle chart `lift F : ℝ³ × ℂ² → P̃` over the punctured tube `{0 < g_s|z|² < r₁}` of the base plane `P_F`
  (`ℂ²` = eight-fold cover of the end of `Y`, four-fold cover of `P₀`), covering the product chart
  `(n, X) ↦ Φ_F(Ψ(n, X))` at `X = g_s X(z)`, equivariant for the circle (`e^{iα} ↦ rot_{4α}`) and for
  `J ↦` the reflection in `P_F`;
* the overlap formula `ν F (n, endMap z) = [lift F (n, z)]` on `{R < g_s|z|² < r₁}`;
* the connection in radial gauge: `lift F^*θ̃ = g_s θ_model + A_F(n, g_s X(z))`, `A_F` smooth on the whole tube
  (across the plane) with `A_F(n, X)(0, X) = 0`. With the reflection this pins `A_F = K(dA_F)`,
  the gauge of the radial gauge lemma.

`NearPlaneData'` is constructed (`PrequantumCert.nearPlaneData'_of_doubled`), never assumed: together with
`ν_invariant` it forces the character `χ` of the bulk's lifts on `Π_σ` to be `1` (see `PrequantumAssembly.lean`). -/

/-- The transverse coordinates `(X⁴, X⁵, X⁶) = (x₂, −x₃, x₁)` of the model point `z` (unit scale). -/
noncomputable def Xt (z : C2) : E3 := WithLp.toLp 2 ![xh z 1, -xh z 2, xh z 0]

/-- The punctured tube `{(n, z) : 0 < g_s|z|² < r₁}` on the eight-fold cover. -/
def tubeDom (P : Params) : Set (E3 × C2) := {q | 0 < sqNorm q.2 ∧ P.gs * sqNorm q.2 < P.r1}

/-- The point `Φ_F(Ψ(n, X))` of `H` with product-chart coordinates `(n, X)` near the base plane of family `F`
(`X` scaled: `x⁴ = X⁴/L₂`, `x⁵ = X⁵/L₃`, `x⁶ = X⁶/L_T`). -/
noncomputable def chartF (P : Params) (Fm : Fam) (n X : E3) : H :=
  Phi Fm (prodChart (n 0) (n 1) (n 2) (X 0 / P.L2) (X 1 / P.L3) (X 2 / P.LT))

/-- **`NearPlaneData` with the overlap formula and the connection clause** (section docstring). -/
structure NearPlaneData' (D : BulkDatum P F) extends NearPlaneData (AH := AH) D where
  /-- The bundle chart over the punctured tube of the base plane of each family. -/
  lift : Fam → E3 × C2 → D.P
  lift_smooth : ∀ Fm, ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (lift Fm) (tubeDom P)
  /-- It covers the product chart: base point `Φ_F(Ψ(n, g_s X(z)))`. -/
  lift_proj : ∀ Fm q, q ∈ tubeDom P →
    ((D.proj (lift Fm q) : HcircOpens) : H) = chartF P Fm q.1 (P.gs • Xt q.2)
  /-- Circle equivariance: `e^{iα}` acts as the rotation by `4α` (`θ_model(iz) = 4`). -/
  lift_circle : ∀ Fm q (α : ℝ), q ∈ tubeDom P →
    lift Fm (q.1, Complex.exp (α * Complex.I) • q.2) = D.rot (4 * α) (lift Fm q)
  /-- `J` corresponds to the lift of the reflection in the plane (`(n, X) ↦ (n, −X)`). -/
  lift_sigma : ∀ Fm (g : Pihat), (∀ n X, g.1 (chartF P Fm n X) = chartF P Fm n (-X)) →
    ∀ q, q ∈ tubeDom P → lift Fm (q.1, Jq q.2) = D.lift g (lift Fm q)
  /-- **The overlap formula**: `ν F (n, endMap z) = [lift F (n, z)]` on `{R < g_s|z|² < r₁}`. -/
  nu_lift : ∀ Fm (q : CoreCover P AH) z, q.1.2 = AH.endMap z → AH.R₁ < sqNorm z →
    P.R < P.gs * sqNorm z →
    ∃ p : BulkCover D, (p : D.P) = lift Fm (q.1.1, z) ∧ toNearPlaneData.ν Fm q = Quotient.mk _ p
  /-- The non-singular part of the connection, a 1-form on the tube in coordinates `(n, X)`. -/
  A : Fam → E3 × E3 → (E3 × E3 →L[ℝ] ℝ)
  A_smooth : ∀ Fm, ContDiffOn ℝ ∞ (A Fm) {p | ‖p.2‖ < P.r1}
  /-- Radial gauge: `A` vanishes on the radial field `X·∂_X`. -/
  A_radial : ∀ Fm n X, A Fm (n, X) (0, X) = 0
  /-- **The connection** (radial gauge lemma): `lift F^*θ̃ = g_s θ_model + A_F(n, g_s X)`. -/
  lift_theta : ∀ Fm q, q ∈ tubeDom P → ∀ v : E3 × C2,
    D.θ.val (lift Fm q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (lift Fm) q v] =
      P.gs * theta q.2 v.2 + A Fm (q.1, P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2)

end EinsteinSmallDiameter.Construction
