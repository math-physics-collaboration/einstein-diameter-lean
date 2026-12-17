import EinsteinSmallDiameter.AHBuild.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import EinsteinSmallDiameter.AHBuild.MetricM1Aux1
import EinsteinSmallDiameter.AHBuild.MetricM2Aux1
import EinsteinSmallDiameter.AHBuild.MetricM4Aux1
import EinsteinSmallDiameter.AHBuild.MetricM5Aux1
import EinsteinSmallDiameter.AHBuild.MetricM3Aux2

/-!
# L7, block M: the smooth Riemannian metric on `AHY`

`ahMetric` is the restriction to the open set `Yset ⊂ E4` (Tau Ceti
`TauCeti.Manifold.restrictOpenTangentSpaceBilinear`) of the field `gField` of bilinear forms on `E4`, the
pullback of the ambient form `Gform` by the inverse stereographic projection `Sinv`.

Lemmas of block M:
* M1 `gField_contDiffAt`: `gField` is `C^∞` at every point of `Yset` (THE CRUX: smoothness across the bolt);
* M2 `bilY_symm`, M3 `bilY_pos`, M4 `bilY_isVonNBounded`: symmetry, positivity, boundedness of the unit ball;
* M5 `gSection_contMDiffAt`: a `C^∞` field `E4 → E4 →L E4 →L ℝ` is a `C^∞` section of the bilinear-form
  bundle of the tangent bundle of `E4` (copy of the `contMDiff` field of `TauCeti.coerciveRiemannianMetric`).
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild

/-- The metric of `AHY` at `y`, on its tangent space (`= E4`): `gField` read through the canonical
identification of the tangent spaces of the open set `Yset` and of `E4`. -/
noncomputable def bilY (y : AHY) :
    TangentSpace 𝓘(ℝ, E4) y →L[ℝ] TangentSpace 𝓘(ℝ, E4) y →L[ℝ] ℝ :=
  TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E4)) (fun x => gField x) Yset y

/-- **Lemma M1 (the crux).** `gField` is `C^∞` at every point of `Yset`.
Route: `gmat y a b = Gform (Sinv y) (dSinv_y e_a) (dSinv_y e_b)`; `Sinv` is a rational map without poles
(`C^∞`, `contDiff_fderiv`); `Gform` is a polynomial in the entries of `S, X, Y, projP S, normN S` times
`cNu, c8, c3, c6` at `muOfS S`. Sub-lemmas: (M1a) `lamTopOfDet` is `C^∞` on `(−1/(3√6), ∞)` (copy of
`AHClassical.ellInv_contDiffOn`: inverse of `x³ − x/2` on `(1/√6, ∞)`, derivative `3x² − ½ > 0`);
(M1b) `Kmu, Emu, Dmu, Bmu` are `C^∞` on `(−∞, 1)` (`ContDiffOn.parametric_intervalIntegral`, integrand
`C^∞` on `{μ < 1} × ℝ` since `1 − μ sin² > 0`); (M1c) `Pc, Dl, Kmu > 0` and `1 − μ > 0` and
`ellC² − α²μ = (3/2)(1 − μ) > 0` for `μ < 1` (so `cNu … c6` are `C^∞` on `(−∞, 1)`); (M1d) `3λ₁² − ½ > 0`
(`projP` has no pole) and `muOfS (Sinv y) < 1` on `Yset`; then `contDiff_clm_apply_iff`-style assembly
of the finite sum. No parity argument, no Whitney lemma: every coefficient is an explicit smooth function
of `μ` (test (2), (5)). -/
theorem gField_contDiffAt {y : E4} (hy : y ∈ Yset) : ContDiffAt ℝ ∞ gField y := by
  exact MetricM1.gField_contDiffAt' hy

/-- **Lemma M5.** A field of bilinear forms on `E4` that is `C^∞` at `y` (as a map into
`E4 →L E4 →L ℝ`) is a `C^∞` section at `y` of the bilinear-form bundle of `TangentBundle 𝓘(ℝ, E4) E4`.
Route: copy the `contMDiff` field of `TauCeti.coerciveRiemannianMetric` (`contMDiffAt_section_iff`,
`hom_trivializationAt_apply`, `inCoordinates_apply_eq₂`, `Trivial.fiberBundle_trivializationAt'`),
pointwise instead of global. -/
theorem gSection_contMDiffAt {g : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} {y : E4} (hg : ContDiffAt ℝ ∞ g y) :
    ContMDiffAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x : E4 ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (E := fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ) x (g x)) y := by
  exact MetricM5.gSection_contMDiffAt' hg

/-- **Lemma M2.** The metric is symmetric. Route: `restrictOpenTangentSpaceBilinear_apply`, then
`gField y v w = Σ g_ab v_a w_b` and `g_ab = g_ba` (`Gform S X Y = Gform S Y X`: swap the two halves of
each term; `mtr (mmul …)` cyclic/transpose identities for symmetric `S`, `projP S`, `normN S`). -/
theorem bilY_symm (y : AHY) (v w : TangentSpace 𝓘(ℝ, E4) y) : bilY y v w = bilY y w v := by
  exact MetricM2.restrict_gField_symm y v w

/-- **Lemma M3.** The metric is positive definite. Route: `v ≠ 0` ⇒ `X = dSinv v ≠ 0` and `X` is tangent
to `S⁴` at `S = Sinv y` (`tr X = 0`, `tr(SX) = 0`; `stereo ∘ Sinv = id`); diagonalise
`S = Q Λ Qᵀ` (`Q ∈ O(3)`, block P, lemma F-spec) and use `Gform` equivariance (lemma F-eqv); at diagonal `Λ`:
`G(X,X) = (c_ν/2 + c₈n²)(x₂₂−x₃₃)² + 2c_ν x₂₃² + (c₃ + n c₆)x₁₂² + (c₃ − n c₆)x₁₃²` with all four
coefficients `> 0` and `(x₂₂ − x₃₃, x₂₃, x₁₂, x₁₃)` coordinates on `T_S S⁴` (test (5): min eigenvalue
`3.29` at the bolt). -/
theorem bilY_pos (y : AHY) (v : TangentSpace 𝓘(ℝ, E4) y) (hv : v ≠ 0) : 0 < bilY y v v := by
  exact MetricM3Aux2.restrict_pos y v hv

/-- **Lemma M4.** `{v | g(v, v) < 1}` is bounded. Route: from M3 and compactness of the unit sphere of
`E4` (`IsCompact.exists_isMinOn` for `v ↦ g(v,v)`), `g(v,v) ≥ c‖v‖²`, then as in
`TauCeti.coerciveRiemannianMetric.isVonNBounded`. -/
theorem bilY_isVonNBounded (y : AHY) :
    Bornology.IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ, E4) y | bilY y v v < 1} := by
  exact MetricM4.restrict_isVonNBounded y (fun v hv => bilY_pos y v hv)

/-- **The smooth Riemannian metric of `AHY`.** -/
noncomputable def ahMetric :
    ContMDiffRiemannianMetric 𝓘(ℝ, E4) ∞ E4 (fun y : AHY ↦ TangentSpace 𝓘(ℝ, E4) y) where
  inner := bilY
  symm := bilY_symm
  pos := bilY_pos
  isVonNBounded := bilY_isVonNBounded
  contMDiff := fun y =>
    TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
      (gSection_contMDiffAt (gField_contDiffAt (show ↥Yset from y).2))

noncomputable instance : RiemannianBundle (fun y : AHY ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  ⟨ahMetric.toRiemannianMetric⟩

instance : IsContMDiffRiemannianBundle 𝓘(ℝ, E4) ∞ E4 (fun y : AHY ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  Bundle.instIsContMDiffRiemannianBundle ahMetric

instance : IsContinuousRiemannianBundle E4 (fun y : AHY ↦ TangentSpace 𝓘(ℝ, E4) y) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞)

/-- The inner product of `AHY` is `bilY` (by definition). -/
theorem inner_eq_bilY (y : AHY) (v w : TangentSpace 𝓘(ℝ, E4) y) :
    @inner ℝ (TangentSpace 𝓘(ℝ, E4) y) _ v w = bilY y v w := by
  rfl

end EinsteinSmallDiameter.AHBuild
