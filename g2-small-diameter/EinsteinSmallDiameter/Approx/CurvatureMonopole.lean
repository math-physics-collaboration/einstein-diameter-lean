import EinsteinSmallDiameter.Approx.CurvatureClosed
import EinsteinSmallDiameter.Approx.CurvatureEquiv
import EinsteinSmallDiameter.Construction.PrequantumAssembly
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux3
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux8

/-!
# Stage 4: the monopole form

Sign and normalisation:
`hArr ≈ −2g_s/|X|`, `−⋆_X d(−2g_s/|X|) = −2g_s·monoVal`, and for every family `F` the chart `Xarr ∘ Φ_F⁻¹` has
`det dX / T_F > 0` on the planes.
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil Curv Construction.PrequantumCert

/-- **Stage 4a (`CurvatureMonopoleAux{1,2,3}.lean`).** The monopole form in the product coordinates `Xpl` of the base plane of each family
(`ProductMonopole`): `curvF + 2g_s X_P^*Ω` extends smoothly on `{r_P < r₁}`. Proof: near the base plane `χ_b = 1`,
`F = F₀ + (smooth) − ⋆_X d𝔥`, and `𝔥 + 2g_s/|X|` is smooth on `|X| < 2L_T` (`arrayPot_regular`); `⋆_X d(1/|X|) = −X^*Ω`;
other arrays, other families and `h̄^r` terms are smooth there. -/
theorem curvF_productMonopole (P : Params) (h23 : P.L2 = P.L3) : ProductMonopole P (curvF P) :=
  Curv.CM.curvF_productMonopole' P h23

/-- `curvF_chargeForm` (identical statement), assembled from the stages. -/
theorem curvF_chargeForm' (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) : ChargeForm P.gs (curvF P) :=
  ⟨curvF_closed P h23 hgs, curvF_equivariant P h23, fun Fm a b c h y₀ hy =>
    Curv.CM.curvF_monopoleClause' P h23 hgs Fm a b c h y₀ hy⟩

end Approx
end EinsteinSmallDiameter
