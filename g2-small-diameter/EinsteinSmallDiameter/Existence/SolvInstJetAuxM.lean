import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstBJSJet

/-!
# `SolvInstJet.noether_mu` (the Dirac lemma, (iv)), pointwise proof

`noetherForm`/`diracForm` have values in the fibre type `TangentSpace 𝓘₇ x [⋀^Fin k]→L Trivial M ℝ x`
(defeq to `Alt k` at default transparency only). The proof avoids every comparison between a fibre-typed
and an `Alt`-typed restatement (these exhaust kernel memory): it only
* unfolds `noetherForm`, `diracForm` with `unfold` (NOT `unfold atPoint` / `simp only [atPoint]`, which
  is kernel-heavy),
* rewrites `atPoint (d φ) x` by the equation `hd'` whose right-hand side is wrapped in `@id fibre`
  (so that the `rw` motive is type correct) and proved from the `Alt`-typed `noetherAux_keyA`,
* finishes with `simp only` using fibre-typed instances `noetherAux_trAdd`, `noetherAux_trSmul` of the
  linearity of `topRatio` and the `bjs_basisForm_*` lemmas.
-/

open scoped Manifold ContDiff
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace SolvJetAux

/-- `a = a - t b + t b` on `Alt 4`. -/
theorem noetherAux_keyA (a b : Alt 4) (t : ℝ) : a = a - t • b + t • b :=
  (sub_add_cancel a (t • b)).symm

/-- Additivity of `topRatio (φ x)` (stated with the fibre-typed `φ x` of a datum). -/
theorem noetherAux_trAdd (D : G2Datum) (x : D.M) (a b : Alt 7) :
    topRatio (D.φ x) (a + b) = topRatio (D.φ x) a + topRatio (D.φ x) b := bjs_topRatio_add _ _ _

/-- Homogeneity of `topRatio (φ x)`. -/
theorem noetherAux_trSmul (D : G2Datum) (x : D.M) (c : ℝ) (a : Alt 7) :
    topRatio (D.φ x) (c • a) = c * topRatio (D.φ x) a := bjs_topRatio_smul _ _ _

set_option maxRecDepth 200000 in
/-- **Dirac lemma, (iv), version of `SolvInstJet.noether_mu`** (no smoothness hypothesis needed:
`d dφ`-type terms do not occur, only `dφ = T₁ + τ₀Θ(φ)` at the point). -/
theorem noether_mu' (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) :
    noetherForm D.φ D.τ₀ (muGen D.φ V u) 0 = fun x => atPoint (k := 1) (diracForm D.φ V u) x +
      D.τ₀⁻¹ • basisForm fun Z => topRatio (D.φ x)
        (ContinuousAlternatingMap.wedge ((D.T₁ x).curryLeft Z) (atPoint (k := 4) (muGen D.φ V u) x)) := by
  funext x
  unfold noetherForm diracForm
  have hd' : @Eq (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial D.M ℝ x)
      (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)
      (@id (TangentSpace 𝓘₇ x [⋀^Fin 4]→L[ℝ] Bundle.Trivial D.M ℝ x)
        (atPoint (k := 4) D.T₁ x + D.τ₀ • Theta (D.φ x))) := noetherAux_keyA _ _ _
  rw [hd']
  have h0 : atPoint (k := 5) (0 : TauCeti.RoughForm 𝓘₇ D.M ℝ 5) x = 0 := rfl
  rw [h0]
  simp only [id, ContinuousAlternatingMap.curryLeft_add, ContinuousAlternatingMap.curryLeft_smul,
    add_apply, smul_apply,
    ContinuousAlternatingMap.wedge_add_left, ContinuousAlternatingMap.wedge_smul_left,
    ContinuousAlternatingMap.wedge_zero_right, neg_zero, zero_add, noetherAux_trAdd D x,
    noetherAux_trSmul D x, bjs_basisForm_add, bjs_basisForm_smul]
  rw [smul_add, smul_smul, inv_mul_cancel₀ D.τ₀_ne, one_smul, add_comm]
  rfl

end SolvJetAux
end Existence
end EinsteinSmallDiameter
