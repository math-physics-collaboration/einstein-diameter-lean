import EinsteinSmallDiameter.G2.E7Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Pointwise G₂ vocabulary used by the existence theorem

This file fixes the minimal pointwise vocabulary that the statement of the abstract existence
theorem (the conditional existence theorem with the regularity lemma) needs:

* `Alt k`: the space `Λᵏ(ℝ⁷)*` of continuous alternating `k`-forms on `E7`;
* `elemForm`: the elementary forms `e^{i₁…i_k}` (determinants of coordinate minors);
* `stdPhi`, `stdPsi`: the standard forms `φ₀`, `ψ₀ = ∗φ₀` in the convention of the
  SU(3) formulas, the same monomials as `EinsteinSmallDiameter.G2.phiTerms` and
  `EinsteinSmallDiameter.G2.psiTerms`;
* `IsPositive`: a 3-form is positive iff it is `A^*φ₀` for a linear automorphism `A`;
* `frame`, `Theta`, `formNorm`: a chosen `A`, the 4-form `Θ(ω) = ∗_ω ω` and the norm of a form
  measured in the metric of a positive form `ω`.

Note: `Theta`, `formNorm` are defined through
a *chosen* `A` with `ω = A^*φ₀`. They are independent of the choice because the stabiliser of
`φ₀` in `GL(7)` is `G₂ ⊂ SO(7)`, which also fixes `ψ₀`. That independence is a theorem to be
supplied by the G₂ files (`EinsteinSmallDiameter/G2/Standard*.lean`); nothing here depends on it.
The agreement with the definitions of the G₂ files is proved in `G2Frame.lean`.
-/

open scoped RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

/-- `Λᵏ(ℝ⁷)*`: continuous alternating `k`-linear forms on `E7`. At a point `x` of a manifold
modelled on `E7` with model `𝓘(ℝ, E7)`, the value of a `k`-form is an element of this space
(the tangent space is `E7` by definition). -/
abbrev Alt (k : ℕ) : Type := E7 [⋀^Fin k]→L[ℝ] ℝ

/-- The linear map `u ↦ (u^{i₁}, …, u^{i_k})` reading off the coordinates with indices `idx`. -/
noncomputable def coordTuple {k : ℕ} (idx : Fin k → Fin 7) : E7 →ₗ[ℝ] (Fin k → ℝ) :=
  LinearMap.pi fun r => (E7.coord (idx r)).toLinearMap

/-- The elementary form `e^{i₁} ∧ … ∧ e^{i_k}` on `ℝ⁷` (coframe `e⁰,…,e⁶`):
`(v₁,…,v_k) ↦ det (v_r^{i_c})_{r,c}`. -/
noncomputable def elemForm {k : ℕ} (idx : Fin k → Fin 7) : Alt k :=
  AlternatingMap.toContinuousAlternatingMap
    (Matrix.detRowAlternating.compLinearMap (coordTuple idx))

/-- The standard positive 3-form:
`φ₀ = -e⁰¹⁶ - e⁰²⁴ + e⁰³⁵ + e¹²³ + e¹⁴⁵ + e³⁴⁶ + e²⁵⁶`. -/
noncomputable def stdPhi : Alt 3 :=
  -elemForm ![0, 1, 6] - elemForm ![0, 2, 4] + elemForm ![0, 3, 5] + elemForm ![1, 2, 3] +
    elemForm ![1, 4, 5] + elemForm ![3, 4, 6] + elemForm ![2, 5, 6]

/-- The standard 4-form `ψ₀ = ∗φ₀` (orientation `vol = -e⁰¹²³⁴⁵⁶`, recorded in
`EinsteinSmallDiameter/G2/StandardCoeff.lean`):
`ψ₀ = e²³⁴⁵ - e¹³⁵⁶ + e¹²⁴⁶ + e⁰⁴⁵⁶ + e⁰²³⁶ - e⁰¹²⁵ - e⁰¹³⁴`. -/
noncomputable def stdPsi : Alt 4 :=
  elemForm ![2, 3, 4, 5] - elemForm ![1, 3, 5, 6] + elemForm ![1, 2, 4, 6] +
    elemForm ![0, 4, 5, 6] + elemForm ![0, 2, 3, 6] - elemForm ![0, 1, 2, 5] -
    elemForm ![0, 1, 3, 4]

/-- Pull-back of a `k`-form on `ℝ⁷` by a linear map: `(A^*ω)(v₁,…,v_k) = ω(Av₁,…,Av_k)`. -/
noncomputable def pullAlt {k : ℕ} (A : E7 →L[ℝ] E7) (ω : Alt k) : Alt k :=
  ω.compContinuousLinearMap A

/-- A 3-form on `ℝ⁷` is *positive* (defines a `G₂`-structure) iff it is `A^*φ₀` for some linear
automorphism `A` of `ℝ⁷` (the open `GL(7)`-orbit of `φ₀`). -/
def IsPositive (ω : Alt 3) : Prop :=
  ∃ A : E7 ≃L[ℝ] E7, ω = pullAlt (A : E7 →L[ℝ] E7) stdPhi

open Classical in
/-- A chosen adapted frame of a 3-form: an automorphism `A` with `ω = A^*φ₀` if `ω` is positive,
the identity otherwise (junk value). The metric of a positive `ω` is `g_ω(u,v) = ⟪Au, Av⟫`. -/
noncomputable def frame (ω : Alt 3) : E7 ≃L[ℝ] E7 :=
  if h : IsPositive ω then h.choose else ContinuousLinearEquiv.refl ℝ E7

/-- `Θ(ω) = ∗_ω ω` for a positive 3-form `ω` (the Θ lemma; Hitchin, Joyce): `A^*ψ₀` for the chosen frame
`A` of `ω`. (Junk value `ψ₀` if `ω` is not positive.) -/
noncomputable def Theta (ω : Alt 3) : Alt 4 :=
  pullAlt ((frame ω : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) stdPsi

/-- The size of a `k`-form `η` at a point, measured in the metric `g_ω` of a positive 3-form
`ω`: the Euclidean operator norm of `(A⁻¹)^*η`, where `ω = A^*φ₀`. This is uniformly equivalent
(with constants depending only on `k`) to the norm `|η|_{g_ω}`; only
smallness and uniform equivalence are ever used. -/
noncomputable def formNorm {k : ℕ} (ω : Alt 3) (η : Alt k) : ℝ :=
  ‖pullAlt (((frame ω).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖

end Existence
end EinsteinSmallDiameter
