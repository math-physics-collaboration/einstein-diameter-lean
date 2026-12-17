import EinsteinSmallDiameter.Approx.EndModel
import EinsteinSmallDiameter.Approx.CoreCorrectionAux

/-!
# Definitions for the bundle side of the shell (`extGamma_pointRef`)

All objects are forms on the unwrapped end space `W = E3 × ℂ²` (`Approx/EndModel.lean`; unit-scale Taub–NUT coordinates
`z`, `g_s` and `m̃` explicit).  Added here (the rest of `EndModel` is unchanged):

* `endZ`, `endGammaA`: `Z = −X⁴X⁵∂_{λ¹} + 4X⁵X⁶∂_{λ²} + 4X⁴X⁶∂_{λ³}` and `γ_A = m̃ ι_Z φ_prod^TN` (the matching lemma);
  `∂_{λⁱ}` is the frame dual to `λⁱ` (`λ¹ = L_T(dn¹ − n²dn³)`, so `∂_{λ³} = (n²∂_{n¹} + ∂_{n³})/L₃`).
* `endXiFlat j`, `endWTN j`: `ξ_j^♭` (for `g_TN = V|dx|² + V⁻¹θ²`, unit scale) and `W_j^TN = θ∧dx_j − V dx_{j+1}∧dx_{j+2}`
  (unit scale; the form on `Y` is `g_s²` times it).
* `endMuTN`, `endPsiL`, `endPsiP`, `endPhi1L`, `endPhi1P`: the Taub–NUT model of `φ₁` of the core-structure lemma.
  `endPsiL = −ξ₀^♭∧W₀` is the `Ψ` of the Lean definition `CoreCorrectionParts.psiY`; `endPsiP` the symmetric `Ψ`
  (`*(9ι_{ξ₁}W₁ − 4ι_{ξ₂}W₂ − 4ι_{ξ₃}W₃) = −(9ξ₁^♭W₁ − 4ξ₂^♭W₂ − 4ξ₃^♭W₃)` since `W` is self-dual).
  `endPsiP − endPsiL` is exact (`endPsiDiff_exact`, `ExtGammaSkel.lean`).
-/

open scoped ContDiff Manifold ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil AHEndModel

namespace EndDefs

/-- The vector `Z` of the matching lemma at `(n, z)` in `W` (components in the coordinates `n`; `X = g_s Xt z`). -/
noncomputable def endZ (P : Params) (n : E3) (z : C2) : W :=
  (WithLp.toLp 2 ![-(endX P z 0 * endX P z 1) / P.LT + 4 * endX P z 0 * endX P z 2 * n 1 / P.L3,
      4 * endX P z 1 * endX P z 2 / P.L2, 4 * endX P z 0 * endX P z 2 / P.L3], 0)

/-- `γ_A = m̃ ι_Z φ_prod^TN` (the matching lemma), a 2-form on `W`. -/
noncomputable def endGammaA (P : Params) (n : E3) (z : C2) : EndForm 2 :=
  Scales.mt P • (endPhiTN P n z).curryLeft (endZ P n z)

/-- `W_j^TN = θ∧dx_j − V dx_{j+1}∧dx_{j+2}` at `z` (unit scale), as a 2-form on `W`. -/
noncomputable def endWTN (j : Fin 3) (z : C2) : EndForm 2 :=
  w2 (endTheta z) (sndForm (dx j z)) - endV z • w2 (sndForm (dx (j + 1) z)) (sndForm (dx (j + 2) z))

/-- The Killing field `ξ_j(z) = X_j z` (`CoreCorrectionAux.Xz`) of the model, as a vector of `W`. -/
noncomputable def endXi (j : Fin 3) (z : C2) : W := (0, CoreCorrectionAux.Xz j z)

/-- `ξ_j^♭ = g_TN(ξ_j, ·)` with `g_TN = V|dx|² + V⁻¹θ²` (unit scale), as a 1-form on `W`. -/
noncomputable def endXiFlat (j : Fin 3) (z : C2) : EndForm 1 :=
  sndForm (endV z • ∑ i : Fin 3, dx i z (CoreCorrectionAux.Xz j z) • dx i z + ((endV z)⁻¹ * theta z (CoreCorrectionAux.Xz j z)) • thetaCLM z)

/-- `μ_i = ½(ι_{ξ_{i+1}}W_{i+2} − ι_{ξ_{i+2}}W_{i+1})` (unit scale). -/
noncomputable def endMuTN (i : Fin 3) (z : C2) : EndForm 1 :=
  (1 / 2 : ℝ) • ((endWTN (i + 2) z).curryLeft (endXi (i + 1) z) - (endWTN (i + 1) z).curryLeft (endXi (i + 2) z))

/-- `Ψ = −ξ₀^♭∧W₀` (the `Ψ` of `CoreCorrectionParts.psiY`), unit scale. -/
noncomputable def endPsiL (z : C2) : EndForm 3 :=
  -ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endXiFlat 0 z) (endWTN 0 z)

/-- The symmetric `Ψ = −(9ξ₀^♭W₀ − 4ξ₁^♭W₁ − 4ξ₂^♭W₂)`, unit scale. -/
noncomputable def endPsiP (z : C2) : EndForm 3 :=
  -(9 • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endXiFlat 0 z) (endWTN 0 z)
    - 4 • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endXiFlat 1 z) (endWTN 1 z)
    - 4 • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endXiFlat 2 z) (endWTN 2 z))

/-- `φ₁ = −2g_s²λ³¹∧μ₂ − 2g_s²λ¹²∧μ₃ + g_s⁴Ψ` with a given `Ψ` (`CoreCorrectionParts.phi1Of`, in `W`; `μ_{i}` is `endMuTN (i-1)`). -/
noncomputable def endPhi1With (P : Params) (Ψ : C2 → EndForm 3) (n : E3) (z : C2) : EndForm 3 :=
  (-2 * P.gs ^ 2) • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endMuTN 1 z)
      (w2 (lamEnd P 2 n) (lamEnd P 0 n)) +
    (-2 * P.gs ^ 2) • ContinuousAlternatingMap.wedge (k := 1) (l := 2) (endMuTN 2 z)
      (w2 (lamEnd P 0 n) (lamEnd P 1 n)) + (P.gs ^ 4) • Ψ z

/-- `ι_{ξ_a}W_b` (unit scale), a 1-form on `W`. -/
noncomputable def endIW (a b : Fin 3) (z : C2) : EndForm 1 := (endWTN b z).curryLeft (endXi a z)

/-- The primitive `β_j = ⅓[ξ_j^♭∧ι_{ξ_{j+2}}W_{j+1} + ξ_{j+1}^♭∧ι_{ξ_{j+2}}W_j − ξ_{j+2}^♭∧(ι_{ξ_j}W_{j+1} + ι_{ξ_{j+1}}W_j)]`
of `ξ_j^♭∧W_j − ξ_{j+1}^♭∧W_{j+1}` (`dβ_j = a_j − a_{j+1}`). -/
noncomputable def endBeta (j : Fin 3) (z : C2) : EndForm 2 :=
  (1 / 3 : ℝ) • (w2 (endXiFlat j z) (endIW (j + 2) (j + 1) z) + w2 (endXiFlat (j + 1) z) (endIW (j + 2) j z) -
    w2 (endXiFlat (j + 2) z) (endIW j (j + 1) z + endIW (j + 1) j z))

/-- `β_Ψ = −4(2β₀ + β₁)`: `endPsiP − endPsiL = d β_Ψ` (`endPsiDiff_exact`). -/
noncomputable def endBetaPsi (z : C2) : EndForm 2 := (-4 : ℝ) • ((2 : ℝ) • endBeta 0 z + endBeta 1 z)

end EndDefs
end Approx
end EinsteinSmallDiameter
