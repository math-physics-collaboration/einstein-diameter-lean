import EinsteinSmallDiameter.AHL2.AlgebraLeaves
import EinsteinSmallDiameter.AHL2.GeomGE4Aux1
import EinsteinSmallDiameter.AHL2.GeomLeavesE1Aux1
import EinsteinSmallDiameter.AHL2.GeomLeavesE2Aux1
import EinsteinSmallDiameter.AHL2.GeomLeavesGE7Aux1

/-!
# Lemmas GE: the geometry of `G` on the principal set, and the two bounds of Step 1

Several lemmas restate, for `G : AtiyahHitchinGeometry`, lemmas proved in `AHClassical/` for the classical
package `Q`. Their proofs there use only the fields that the two structures share, so the route is
**copy and adapt** (replace `Q` by `G`, `AHClassical.gen Q` by `AHL2.gen G`); the exact source file is
named in each docstring. Model-level lemmas (no `Q`) of `AHClassical/ModelLeaves.lean`,
`AHClassical/CoeffLeaves.lean` and their `Aux` files are used directly.

The two bounds used in Step 1 (`norm_gen_le`, `norm_mfderiv_r_le`) are reduced to two inequalities about
the explicit metric (`gT_Xgen_le`, `dtF_sq_le`).
-/

open scoped ContDiff Manifold ComplexConjugate
open Bundle

namespace EinsteinSmallDiameter.AHL2.GeomLeaves

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- **Lemma GE1.** The generator `ξ_j` is a smooth vector field. Copy and adapt
`AHClassical.TransferEaAux2.gen_smooth` (from `rot_gen_smooth`; about 35 lines). -/
theorem gen_smooth (j : Fin 3) :
    ContMDiff 𝓘₄ (𝓘(ℝ, E4)).tangent ∞ (fun y ↦ (⟨y, gen G j y⟩ : TangentBundle 𝓘₄ G.Y)) := by
  exact GeomLeavesE1Aux1.gen_smooth G j

/-- **Lemma GE2.** On the principal set the pulled-back metric is the classical metric, on all vectors:
`⟨d param_z v, d param_z w⟩ = gT z v w`. Copy and adapt `AHClassical.TransferLeaves.pullMetric_eq` (E1,
from `metric_eq` and `CoeffLeaves.kOf_spec`) and the bilinear extension from the basis `basis` to all
vectors in `AHClassical/TransferEaAux4.lean` (lemma E2). Test: by definition of `metric_eq`. -/
theorem inner_dparam {z : C2} (hz : Real.pi < sqNorm z) (v w : C2) :
    @inner ℝ (TangentSpace 𝓘₄ (G.param z)) _ (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v)
      (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z w) = gT z v w := by
  exact GeomLeavesE1Aux1.inner_dparam_eq G hz (fun hz' ↦ GeomLeavesE1Aux1.pullMetric_eq G hz') v w

/-- **Lemma GE3.** At a principal point the generator is the image of the explicit generator:
`ξ_j(param z) = d param_z (Xgen j z)`. Copy and adapt `AHClassical.TransferEaAux3.gen_param` (lemma E4; uses
`ModelLeaves.Ls_spec`, `ModelLeaves.hasDerivAt_Ls` and `param_rot`). -/
theorem gen_param {z : C2} (hz : Real.pi < sqNorm z) (j : Fin 3) :
    gen G j (G.param z) = mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z (Xgen j z) := by
  exact GeomLeavesE1Aux1.gen_param G ModelLeaves.Ls_spec ModelLeaves.hasDerivAt_Ls hz j

/-- **Lemma GE4.** The radial function is smooth on the principal set and `dr ∘ d param = dt`:
near `y = param z` (`param_surj`), `r = sqNorm ∘ param⁻¹` with the local inverse of the local
diffeomorphism `param` (`param_localDiffeo`, `IsLocalDiffeomorphAt.localInverse`, `r_param`), and
`sqNorm` is smooth with `fderiv sqNorm z v = dtF z v`. Test: `dtF` is the differential of `sqNorm`
(`AHClassical/Package.lean`, `PackageSanity.dtF_real`). -/
theorem r_smooth {y : G.Y} (hy : Real.pi < G.r y) : ContMDiffAt 𝓘₄ 𝓘(ℝ, ℝ) ∞ G.r y ∧
    ∀ z, Real.pi < sqNorm z → G.param z = y → ∀ v : C2,
      mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y (mfderiv 𝓘(ℝ, C2) 𝓘₄ G.param z v) = dtF z v := by
  exact GeomGE4Aux1.r_smooth' G hy

/-- **Lemma GE5 (model inequality: the generators grow linearly).** `gT(Xgen j, Xgen j) ≤ C t²` for
`t = |z|² ≥ 4`. Route: `dtF(Xgen) = 0`, `σ_l(Xgen j) = −R_jl` (`ModelLeaves.coframe_Xgen`), so
`gT(Xgen j, Xgen j) = ∑_l a_l² R_jl² ≤ max(a², b², c²)` (`R` orthogonal, `ModelLeaves.Rz_mem`); and
`a² ≤ t²`, `b² ≤ C t²`, `c² ≤ C t` for `t ≥ 4` from the formulas `aSq`, `bSq`, `cSq` and the signs of
`CoeffLeaves.coeff_ineq` (`E > 0`, `t − 2E > 0`, `2E − qt > 0`), plus an upper bound on `b²`
(e.g. `CoeffLeaves.decay_coeffs`, or `b² = (ab)²/a²` with `ab = t(t − 2E)` and a lower bound on `a²`). -/
theorem gT_Xgen_le : ∃ C : ℝ, ∀ (j : Fin 3) (z : C2), 4 ≤ sqNorm z →
    gT z (Xgen j z) (Xgen j z) ≤ C * sqNorm z ^ 2 := by
  exact GeomLeavesE2Aux1.gT_Xgen_le

/-- **Lemma GE6 (model inequality: `|dt|_g` is bounded).** `(dt v)² ≤ C gT(v, v)` for `|z|² ≥ 4`.
Route: all four terms of `classicalMetric` are `≥ 0` (`CoeffLeaves.coeff_products`: `a², b², c² > 0`), so
`gT(v, v) ≥ (b²/t²) dt(v)²`; and `b² ≥ t(t − 2E) ≥ t(t − π) ≥ (1 − π/4) t²` for `t ≥ 4`, from
`bSq = 2Et(t − 2E)/(2E − qt)`, `0 < 2E − qt ≤ 2E` (`q t ≥ 0`) and `E ≤ π/2` (`ellipticE k ≤ π/2`:
integrand `≤ 1`). So `C = 1/(1 − π/4)` works. -/
theorem dtF_sq_le : ∃ C : ℝ, ∀ z : C2, 4 ≤ sqNorm z → ∀ v : C2, dtF z v ^ 2 ≤ C * gT z v v := by
  exact GeomLeavesE2Aux1.dtF_sq_le

/-- **Lemma GE7 (Step 1 bound on `ξ_j`).** `|ξ_j(y)| ≤ C r(y)` for `r(y) ≥ 4`. From GE2, GE3, GE5 at
`y = param z` (`param_surj`, `r_param`). -/
theorem norm_gen_le : ∃ C : ℝ, ∀ (j : Fin 3) (y : G.Y), 4 ≤ G.r y → ‖gen G j y‖ ≤ C * G.r y := by
  exact GeomLeavesGE7Aux1.norm_gen_le G (fun hz v w ↦ inner_dparam G hz v w)
    (fun hz j ↦ gen_param G hz j) (gT_Xgen_le)

/-- **Lemma GE8 (Step 1 bound on `dr`).** `|dr_y(v)| ≤ C |v|` for `r(y) ≥ 4`. From GE4, GE2, GE6 at
`y = param z`, and the surjectivity of `d param_z` (`param_localDiffeo`: `mfderiv` of a local
diffeomorphism is an isomorphism, e.g. `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv`). -/
theorem norm_mfderiv_r_le : ∃ C : ℝ, ∀ y : G.Y, 4 ≤ G.r y → ∀ v : TangentSpace 𝓘₄ y,
    |(show ℝ from mfderiv 𝓘₄ 𝓘(ℝ, ℝ) G.r y v)| ≤ C * ‖v‖ := by
  exact GeomLeavesGE7Aux1.norm_mfderiv_r_le G (fun hz v w ↦ inner_dparam G hz v w)
    (fun hy ↦ r_smooth G hy) (dtF_sq_le)

end EinsteinSmallDiameter.AHL2.GeomLeaves
