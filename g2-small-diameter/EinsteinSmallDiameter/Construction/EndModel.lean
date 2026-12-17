import Mathlib.Analysis.Complex.Basic

/-!
# The model of the Atiyah–Hitchin end: Hopf map, the quaternionic involution `J`, and `Q₈`

The circle bundle `P₀ → ℝ³ ∖ 0` of degree `−4` (in the orientation of `X` used in the construction) is
`(ℂ² ∖ 0)/μ₄ → ℝ³ ∖ 0` via the Hopf map `h(z) = (|z₁|² − |z₂|², 2 z₁ z̄₂)`, with the circle acting by
`z ↦ e^{iα} z`. The map `J(z₁, z₂) = (−z̄₂, z̄₁)` satisfies `h ∘ J = −h`, `J(e^{iα}z) = e^{−iα}J z` and
`J² = −1 ∈ μ₄`; so it induces on `P₀` the fibre-reversing involution `ι` covering `X ↦ −X`, and
`P₀/ι = (ℂ² ∖ 0)/Q₈` with `Q₈ = ⟨i, J⟩`, which is `ℝ₊ × S³/Q₈ = ℝ₊ × SO(3)/D₂`: the end of the
Atiyah–Hitchin manifold. `SU(2)` acts on `ℂ²` commuting with `J` and the circle, and `−1 ∈ SU(2)` acts
as `−1 ∈ μ₄`, so `SO(3)` acts on `P₀` and on `P₀/ι`, covering the rotations of `ℝ³`.

Only the algebraic identities are formalised here. The orientation convention that makes the degree
`−4` rather than `+4` (`x = (X⁶, X⁴, −X⁵)` reverses orientation) is fixed in the construction.
-/

namespace EinsteinSmallDiameter.Construction.EndModel

open ComplexConjugate

/-- The Hopf map `h(z₁, z₂) = (|z₁|² − |z₂|², 2 z₁ z̄₂) ∈ ℝ × ℂ ≅ ℝ³`. It is invariant under the circle
`z ↦ u z`, `|u| = 1`, and its fibres over `ℝ³ ∖ 0` are the circle orbits. -/
noncomputable def hopf (z : ℂ × ℂ) : ℝ × ℂ :=
  (Complex.normSq z.1 - Complex.normSq z.2, 2 * z.1 * conj z.2)

/-- The quaternionic structure `J(z₁, z₂) = (−z̄₂, z̄₁)` on `ℂ²`. -/
def J (z : ℂ × ℂ) : ℂ × ℂ := (-conj z.2, conj z.1)

/-- `h ∘ J = −h`: `J` covers the antipodal map `X ↦ −X` of `ℝ³` (the involution of the AH end
covers `X ↦ −X`). -/
theorem hopf_J (z : ℂ × ℂ) : hopf (J z) = -hopf z := by
  simp only [hopf, J, Complex.normSq_neg, Complex.normSq_conj, Prod.neg_mk, neg_sub,
    RCLike.conj_conj]
  refine Prod.ext rfl ?_
  simp only
  ring

/-- `J² = −1`; in the quotient by `μ₄ = ⟨i⟩` the involution `ι = [J]` squares to the identity. -/
theorem J_J (z : ℂ × ℂ) : J (J z) = -z := by
  ext <;> simp [J]

/-- `J` is antilinear for the circle action: `J(u z) = ū J(z)`. So `ι` reverses the fibres of `P₀`
(`(X, ψ) ↦ (−X, −ψ)`). -/
theorem J_smul (u : ℂ) (z : ℂ × ℂ) : J (u • z) = conj u • J z := by
  simp [J]

/-- The Hopf map is invariant under the circle action `z ↦ u z`, `|u|² = 1`: the circle orbits lie in
the fibres of `h`. -/
theorem hopf_smul (u : ℂ) (hu : Complex.normSq u = 1) (z : ℂ × ℂ) : hopf (u • z) = hopf z := by
  have h1 : u * conj u = 1 := by
    rw [Complex.mul_conj, hu]; simp
  simp only [hopf, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hu, one_mul,
    map_mul]
  refine Prod.ext rfl ?_
  simp only
  linear_combination (2 * z.1 * conj z.2) * h1

end EinsteinSmallDiameter.Construction.EndModel
