import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Existence.JetIdentityC1

/-!
# The identity lemma for positive three-forms as a first-jet identity (shared input of `multiplier_bound`, `noether_data`,
`SolvInstJet.noether_P`)

-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma (identity lemma for positive three-forms, pointwise for `C¹` forms).** For a `C¹` 3-form `φ'`
on the manifold of a datum, positive at every point, with `ψ' = Θ(φ')`, and every point `x` and vector `Z`:
`(ι_Zφ')∧dψ' + (ι_Zψ')∧dφ' = 0`.
Proof plan: both sides are pointwise in the first jet of `φ'` at `x` (`dψ' = Σ dxʲ∧DΘ_{φ'}(∂ⱼφ')`
in a chart, `fderiv_Theta_eq_star_opS`), so it is an identity `I(w, L) = 0` for `w` positive and
`L : E7 →L Alt 3` (the derivative), linear in `L`. By `GL(7)`-equivariance (`Theta_pullAlt`) reduce to
`w = φ₀`; then `I(φ₀, ·)` is a linear map on a `7·35`-dimensional space: check it on a basis
(sparse table technique of `DTSymbolData.lean`/`G2/StandardCoeffIdentities.lean`; the identity is the
infinitesimal diffeomorphism invariance of `∫φ∧Θ(φ)`, `δV = (1/3)∫δφ∧ψ`). -/
theorem lem_identity_C1 (D : G2Datum) (φ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hφ' : TauCeti.IsSmoothForm 𝓘₇ 1 φ')
    (hpos : ∀ x, IsPositive (atPoint (k := 3) φ' x)) (x : D.M) (Z : E7) :
    (ContinuousAlternatingMap.wedge ((atPoint (k := 3) φ' x).curryLeft Z)
        (atPoint (k := 5) (TauCeti.mextDeriv (fun y => (Theta (atPoint (k := 3) φ' y) : Alt 4))) x) :
        Alt 7) +
      (ContinuousAlternatingMap.wedge ((Theta (atPoint (k := 3) φ' x)).curryLeft Z)
        (atPoint (k := 4) (TauCeti.mextDeriv φ') x) : Alt 7) = 0 := by
  exact ji_chart_identity φ' hφ' hpos x Z

end Existence
end EinsteinSmallDiameter
