import EinsteinSmallDiameter.Existence.Operators

/-!
# `SolvSmooth`: smooth solvability of the linearised problem at one member

The statement that replaces the solvability hypothesis. It is a statement about one fixed closed manifold and smooth
objects only: no Hölder spaces, no constants. Its proof is the fixed-index argument of
`SolvCore.lean` / `SolvIndex.lean`, instantiated on Sobolev spaces of sections
(`Elliptic/*.lean`).

`slice η` is the gauge condition (`𝔤*(𝖳η) = 0` with `𝖳 = 1 - (7/9)π₁` for Route A;
`𝔤*η = 0` for the other slice) and `adm V u` the multiplier normalisation
(`d*V♭ = 0` and `∫u = 0`). Both are parameters because the operators `𝔤*`, `𝖳`, `d*` are not
defined on `RoughForm`s in `Existence/Operators.lean`.
-/

open scoped Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **`SolvSmooth`.** For every smooth 4-form `f` on `M` there are a smooth 3-form `η` in the slice
and a smooth admissible multiplier pair `(V, u)` with `P_φ η - μ_φ(V, u) = f`. -/
def SolvSmooth (D : G2Datum) (slice : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 → Prop)
    (adm : ((x : D.M) → TangentSpace 𝓘₇ x) → (D.M → ℝ) → Prop) : Prop :=
  ∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
    ∃ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ η ∧
      ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞ (fun x => (⟨x, V x⟩ : TangentBundle 𝓘₇ D.M)) ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ slice η ∧ adm V u ∧ D.P η - D.μ V u = f

end Existence
end EinsteinSmallDiameter
