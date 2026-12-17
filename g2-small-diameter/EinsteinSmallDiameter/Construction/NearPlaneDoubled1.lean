import EinsteinSmallDiameter.Construction.NearPlane
import EinsteinSmallDiameter.Construction.NearPlaneDoubled0
import EinsteinSmallDiameter.Construction.NearPlaneAux1
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux6

/-!
# Near-plane charts of the doubled bulk, part 1: the connection charts

Decomposition of `PrequantumCert.nearPlaneData'_of_doubled`:

1. (this file) `PreChart`: a family `lift F : ℝ³ × ℂ² → P̃` of connection-preserving charts of the bulk bundle over the
   punctured tube (fields `lift_smooth, lift_proj, lift_circle, lift_theta, A, A_smooth, A_radial` of `NearPlaneData'`).
   Lemmas `exists_modelConnection` (analytic: the radial primitive `A = K(G')` of the smooth part of the curvature) and
   `exists_preChart_of_connection` (bundle theory: model bundle over the tube, `prequantum_unique`).
2. (`NearPlaneDoubled2`) the reflection normalisation `LiftSigma` and the sign `χ = +1`, `LiftPi`.
3. (`NearPlaneDoubled3`) from a chart system to `NearPlaneData'` (the map `ν`).

Sign test: for `θ_model(z)(w) = 4 Im(z̄·w)/|z|²` and `Xt = (x₂, −x₃, x₁)`:
`dθ_model = −2 Xt^*Ω` exactly (ratio `−2.000000`), `Ω = ⟨X, dX × dX⟩/|X|³`; this is the sign used in
`exists_modelConnection` (`dA = chartF^*F' + 2 g_s Ω`). `θ_model(iz) = 4`.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-- The solid-angle form `Ω = ⟨X, dX × dX⟩/|X|³` of the transverse variable, as a 2-form on `ℝ³ × ℝ³ ∋ (n, X)` at
the point `p = (n, X)` on the tangent vectors `u = (u₁, u₂)`, `v = (v₁, v₂)`: `⟨X, u₂ × v₂⟩/|X|³`. -/
noncomputable def solidAngleT (p u v : E3 × E3) : ℝ :=
  dotProduct (fun i => p.2 i) (crossProduct (fun i => u.2 i) (fun i => v.2 i)) / ‖p.2‖ ^ 3

/-- The product chart near the base plane of family `Fm` read in the coordinates of `H° ⊂ E6`:
`(n, X) ↦ toE6 (chartF P Fm n X)`. -/
noncomputable def chartE6 (P : Params) (Fm : Fam) (p : E3 × E3) : E6 := toE6 (chartF P Fm p.1 p.2)

/-- **The connection charts of the bulk bundle over the punctured tubes** (the fields of `NearPlaneData'` that do not
involve `ν`, the reflection `σ̂` or the stabiliser): for each family a bundle chart `lift` of `D` over
`{0 < g_s|z|² < r₁} ⊂ ℝ³ × ℂ²`, equivariant for the circle (`e^{iα} ↦ rot_{4α}`), with the connection in radial
gauge `lift^*θ̃ = g_s θ_model + A(n, g_s X(z))`. -/
structure PreChart (P : Params) {F' : Form2} (D : BulkDatum P F') where
  lift : Fam → E3 × C2 → D.P
  lift_smooth : ∀ Fm, ContMDiffOn 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞ (lift Fm) (tubeDom P)
  lift_proj : ∀ Fm q, q ∈ tubeDom P →
    ((D.proj (lift Fm q) : HcircOpens) : H) = chartF P Fm q.1 (P.gs • Xt q.2)
  lift_circle : ∀ Fm q (α : ℝ), q ∈ tubeDom P →
    lift Fm (q.1, Complex.exp (α * Complex.I) • q.2) = D.rot (4 * α) (lift Fm q)
  A : Fam → E3 × E3 → (E3 × E3 →L[ℝ] ℝ)
  A_smooth : ∀ Fm, ContDiffOn ℝ ∞ (A Fm) {p | ‖p.2‖ < P.r1}
  A_radial : ∀ Fm n X, A Fm (n, X) (0, X) = 0
  lift_theta : ∀ Fm q, q ∈ tubeDom P → ∀ v : E3 × C2,
    D.θ.val (lift Fm q) ![mfderiv 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) (lift Fm) q v] =
      P.gs * theta q.2 v.2 + A Fm (q.1, P.gs • Xt q.2) (v.1, P.gs • fderiv ℝ Xt q.2 v.2)

/-- **Lemma (analytic): the radial primitive of the smooth part of the curvature.** `F'` is closed,
`Π̂`-equivariant (so odd under the reflection in the plane) and has the monopole form `ProductMonopole` near the base
plane of `Fm`: `chartF^*F' = G' − 2 g_s Ω` with `G'` smooth on all of `ℝ³ × ℝ³` (the pull-back of `G`). Then
`A := K(G')`, `A(n, X)(v) = ∫₀¹ G'(n, tX)((0, X), (v₁, t v₂)) dt`, is smooth, vanishes on the radial field
(antisymmetry), and `dA = G'` because `G'` is closed (closed on the punctured tube from `d F' = 0`, `dΩ = 0`, hence
everywhere by continuity) and `ι₀^*G' = 0` (oddness: `σ̂` is `(n,X) ↦ (n,−X)` in the chart, `exists_reflection`,
and `Ω` is odd), so the homotopy formula `dK + Kd = id − π^*ι₀^*` gives `dA = G'`. The conclusion states
`dA = chartF^*F' + 2 g_s Ω` on the punctured tube in coordinates, and (needed by `chart_sigma_fix`)
that `A` is odd: `A(n,−X)(w₁,−w₂) = −A(n,X)(w₁,w₂)` for `‖X‖ < r₁` (immediate for `A = K(G')`, `G'` odd).

Hypothesis check: `ProductMonopole` gives `G` smooth on `E6` and `XplF ∘ chartF = id` (`Xpl_fst/snd/thd`,
`Phi_inv_F0`-type facts); sign of `Ω` tested against `θ_model` (see the file header). -/
theorem exists_modelConnection (P : Params) {F' : Form2}
    (hcl : TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 F' = 0) (heq : FormEquivariant F')
    (hmono : ProductMonopole P F') (Fm : Fam) :
    ∃ A : E3 × E3 → (E3 × E3 →L[ℝ] ℝ), ContDiffOn ℝ ∞ A {p | ‖p.2‖ < P.r1} ∧
      (∀ n X, A (n, X) (0, X) = 0) ∧
      (∀ p : E3 × E3, 0 < ‖p.2‖ → ‖p.2‖ < P.r1 → ∀ u v : E3 × E3,
        fderiv ℝ A p u v - fderiv ℝ A p v u =
          formAt F' (chartF P Fm p.1 p.2) (fderiv ℝ (chartE6 P Fm) p u) (fderiv ℝ (chartE6 P Fm) p v) +
            2 * P.gs * solidAngleT p u v) ∧
      (∀ n X : E3, ∀ w : E3 × E3, ‖X‖ < P.r1 → A (n, -X) (w.1, -w.2) = - A (n, X) w) := by
  obtain ⟨G, hG, hGF⟩ := hmono Fm
  obtain ⟨g, hw, hg⟩ := npd6_reflection P Fm
  obtain ⟨A, h1, h2, h3, h4⟩ := npd6_model P Fm hG hcl heq hGF g hw hg
  exact ⟨A, h1, h2, fun p h0 h1' u v => h3 p h0 h1' u v, h4⟩

end EinsteinSmallDiameter.Construction.PrequantumCert
