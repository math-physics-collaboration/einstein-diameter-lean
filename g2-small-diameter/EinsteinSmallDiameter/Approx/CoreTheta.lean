import EinsteinSmallDiameter.Approx.Core
import EinsteinSmallDiameter.Approx.CoreThetaAux
import EinsteinSmallDiameter.Existence.CoreStep1Aux2
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY

/-!
# `Θ(φ_prod) = ψ_prod`

The pointwise identity `Θ(φ_prod) = ψ_prod` on the core cover is used by `torsion_chart_coreInner`
(`AtlasParts.lean`: on `{g_s r_Y < r_c}`, `T₁(φ_app) = τ₀(Θ(φ_prod) − Θ(φ_app))`) and by
`coverForms_of_shellData` (shell torsion).

Sign check: `Existence.Theta_phiN_eq_forms` gives
`Θ(φ_N) = ½W₀∧W₀ + dx²³∧W₀ + dx³¹∧W₁ + dx¹²∧W₂` for `φ_N = dx¹²³ + Σ dxⁱ∧Wᵢ`, the same signs as `psiProd`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

/-- **Lemma.** `Θ(φ_prod(q)) = ψ_prod(q)` at every point of the core cover.
Proof plan: at `q = (n, y)` let `D_q : E7 ≃L E7` be the linear isomorphism that is `Λ_n` on the `ℝ³` factor
(`Λ_n^*dxⁱ = λⁱ(q)`: `λ¹ = L_T(dn¹ − n²dn³)`, `λ² = L₂dn²`, `λ³ = L₃dn³`) and multiplication by `g_s` on the `Y`
factor, in the identification of the tangent spaces of `CoreCover` and of `E3 × Y` used by `lam`, `Wc` and
`Existence.dxN`, `Existence.WN` (both are `E7` through `Φ37`). Then `phiProd q = pullAlt D_q (phiN Y (n, y))`
with `Y = coreYOfEnd AH` (`Y.ah = AH`; a 2-form scales by `g_s²` = the factor of `Wc`), so
`Θ(phiProd q) = pullAlt D_q Θ(phiN Y (n, y))` (`ThetaSmooth.Theta_pullAlt`, `phiN_positive`), and
`Theta_phiN_eq_forms` pulled back by `D_q` is `psiProd q` term by term (`pullAlt` of wedges). The same `D_q`
gives the norm bound of `CoreCorrectionParts.phi1Of_norm` (`formNorm_phiN`). -/
theorem theta_phiProd (P : Params) (AH : AtiyahHitchinData) (q : CoreCover P AH) :
    Theta (phiProd P AH q) = psiProd P AH q := by
  have h := CoreThetaAux.cta_phiProd_eq P (Construction.AHEndFacts.coreYOfEnd AH) q
  have h2 := CoreThetaAux.cta_psiProd_eq P (Construction.AHEndFacts.coreYOfEnd AH) q
  have h3 := Theta_pullAlt (phiN_positive (Construction.AHEndFacts.coreYOfEnd AH) q.1)
    (CoreThetaAux.ctaM P (Construction.AHEndFacts.coreYOfEnd AH) q)
  have h4 := Existence.CoreStep1Aux2.Theta_phiN_eq_forms (Construction.AHEndFacts.coreYOfEnd AH) q.1
  exact (congrArg Theta h).trans (h3.trans ((congrArg (pullAlt _) h4).trans h2.symm))

end Approx
end EinsteinSmallDiameter
