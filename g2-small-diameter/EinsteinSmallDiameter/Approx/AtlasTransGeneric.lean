import EinsteinSmallDiameter.Approx.AtlasRawGeneric
import EinsteinSmallDiameter.Approx.ShellReduce
import EinsteinSmallDiameter.Approx.AtlasTransGenericAux1
import EinsteinSmallDiameter.Approx.AtlasTransGenericAux3
import EinsteinSmallDiameter.Approx.AtlasTransGenericAux4
import EinsteinSmallDiameter.Approx.AtlasTransLiftAux3

/-!
# Transitions (A5) between raw-chart atlases: generic lemmas

`AtlasTransitions G` (L2, `Existence/BlowupHyps.lean`) asks, for every chart
`Φ_x`, every `p ∈ B(0, c₀)` and `y = Φ_x(p)`: a `C²` map `τ` on `B(p, r₁)` with `τ p = 0`, values in `B(0, c₀/2)`,
`Φ_y ∘ τ = Φ_x` and `‖τ‖_{C^{2,α}} ≤ C_T`. Nothing more is stated here. Route (no per-pair explicit inverses; only what every
family chart satisfies, `RawChart`):
1. `raw_lift`: path lifting of `rx ∘ (segments from p' = sqBall c₀ p)` through the local diffeomorphism `ry` (invertible
   differential on `B(0, 2c₀)`), with the length comparison `|λ'| ≤ K(A)|σ'|` from the two metric bounds and
   `ρ(y) ∈ [ρ(x)/2, 2ρ(x)]` (the `g_φ`-length of a curve is chart-independent: `chartReading_chain`);
2. `raw_lift_jets`: `ry ∘ τ' = rx` makes `τ'` an isometry of the scaled readings up to the factor `(ρ(y)/ρ(x))³`, so
   `ShellReduce.isometry_transfer'` (`C³` data on the unit ball, after rescaling `B(0, 2c₀)`) bounds `D^jτ'`, `j ≤ 3`;
3. `sqBall_jets`: the squash has bounded derivatives and is Lipschitz;
4. `transition_of_rawChart` (assembly): `τ = τ' ∘ sqBall c₀` on `B(p, r₁)`, `r₁ = r'/L`, chain rule, `holder_of_jets`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Lemma T1.** Jets of the squash: `sqBall c₀ : E7 → E7` has derivatives of order `≤ 3` bounded by `L` and is
`L`-Lipschitz. Proof: `sqBall r v = χ(2 − ‖v‖²/r²)·v` with `χ = Real.smoothTransition`; it vanishes for `‖v‖² ≥ 2r²`, so all
derivatives are continuous and compactly supported away from a compact set (`‖v‖ ≤ √2 r`), hence bounded
(`HasCompactSupport`-type argument on `fun v ↦ sqBall r v − v·χ(…)`, or directly: continuity of `iteratedFDeriv` on the
compact ball and `= 0` outside it except for the identity part); Lipschitz from the derivative bound (mean value). -/
theorem sqBall_jets (c₀ : ℝ) (hc : 0 < c₀) :
    ∃ L : ℝ, 1 ≤ L ∧ (∀ j ≤ 3, ∀ v : E7, ‖iteratedFDeriv ℝ j (fun w : E7 ↦ sqBall c₀ w) v‖ ≤ L) ∧
      ∀ v w : E7, ‖sqBall c₀ v - sqBall c₀ w‖ ≤ L * ‖v - w‖ := by
  exact sqBall_jets' c₀ hc

/-- **Lemma T2 (generic manifold topology).** Path lifting through a raw chart. For raw charts `rx`, `ry` (centres
`x`, `y`, comparable `ρ`) and a point `p'` with `‖p'‖ ≤ (3/2)c₀` and `rx p' = y`, there is a smooth `τ'` on `B(p', r')`
(`r'` depending only on `c₀, A`) with `τ' p' = 0`, values in `B(0, c₀/2)` and `ry ∘ τ' = rx`.
Proof plan: for `q ∈ B(p', r')` lift the curve `t ↦ rx(p' + t(q − p'))` through `ry` from `0` (`ry 0 = y`): `ry` is a local
diffeomorphism on `B(0, 2c₀)` (`isInvertible`, inverse function theorem, Mathlib `HasStrictFDerivAt.toOpenPartialHomeomorph`
in the charts of `D.M`); the set of times up to which the lift exists in `B(0, c₀/2)` is open and closed, because the lift
has speed `≤ K(A)‖q − p'‖`: `g_{ry^*φ}(λ', λ') = g_{rx^*φ}(σ', σ')` (`chartReading_chain`), so
`A⁻¹|λ'|² ≤ ρ(y)⁻²g(λ', λ') ≤ 4ρ(x)⁻²g(σ', σ') ≤ 4C(A)|σ'|²` (upper metric bound of `rx` from `‖ω_x‖ ≤ A`); choose
`r' = c₀/(4K)`. `τ'(q)` := endpoint of the lift; locally `τ' = (local inverse of ry) ∘ rx` (uniqueness of lifts), hence
smooth. -/
theorem raw_lift (c₀ A : ℝ) (hc : 0 < c₀) (hA : 0 < A) :
    ∃ r' > 0, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      ∀ p' : E7, ‖p'‖ ≤ 3 / 2 * c₀ → rx p' = y →
      ∃ τ' : E7 → E7, τ' p' = 0 ∧ ContDiffOn ℝ ∞ τ' (ball p' r') ∧
        ∀ q ∈ ball p' r', τ' q ∈ ball (0 : E7) (c₀ / 2) ∧ ry (τ' q) = rx q := by
  exact raw_lift' c₀ A hc hA

/-- **Lemma T3 (flat analysis).** Jets of a lift. If `τ'` is smooth on an open `U ⊆ B(0, 2c₀)` with values in
`B(0, c₀)` and `ry ∘ τ' = rx` on `U`, then `‖D^jτ'‖ ≤ C(c₀, A)` on `U` for `1 ≤ j ≤ 3`.
Proof plan: `chartReading rx φ q = pullAlt (fderiv τ' q) (chartReading ry φ (τ' q))` (`PointRef.chartReading_chain`, `rx =ᶠ
ry ∘ τ'` near `q`), so with `ω₁ = ρ(x)⁻³rx^*φ`, `ω₂ = (ρ(y)/ρ(x))³·ρ(y)⁻³ry^*φ` one has `τ'^*ω₂ = ω₁`; rescale `B(0, 2c₀)` to the
unit ball (`v ↦ 2c₀v`: readings multiply by `(2c₀)³`, `j`-th derivatives by `(2c₀)^j`), then `ShellReduce.isometry_transfer'`
with the constant `A' = A'(c₀, A)` (the factor `(ρ(y)/ρ(x))³ ∈ [1/8, 8]`). -/
theorem raw_lift_jets (c₀ A : ℝ) (hc : 0 < c₀) (hA : 0 < A) :
    ∃ C : ℝ, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M) (U : Set E7) (τ' : E7 → E7),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      IsOpen U → U ⊆ ball 0 (2 * c₀) → ContDiffOn ℝ ∞ τ' U → Set.MapsTo τ' U (ball 0 c₀) →
      (∀ q ∈ U, ry (τ' q) = rx q) →
      ∀ j, 1 ≤ j → j ≤ 3 → ∀ q ∈ U, ‖iteratedFDeriv ℝ j τ' q‖ ≤ C := by
  exact raw_lift_jets' c₀ A hc hA

/-- **Lemma T4 (assembly).** Transitions between two raw-chart charts with comparable `ρ`: the clause of
`AtlasTransitions` for one pair `(x, p)`, with `r₁`, `C_T` depending only on `(c₀, A, α)`.
Proof plan: `p' := sqBall c₀ p` (`‖p'‖ ≤ (3/2)c₀`, `rx p' = Φx p = y`); `τ'` from `raw_lift` on `B(p', r')`;
`r₁ := r'/L` (`sqBall_jets`), so `sqBall c₀ (B(p, r₁)) ⊆ B(p', r')`; `τ := τ' ∘ sqBall c₀`. Then `τ p = 0`;
`Φy (τ q) = ry (sqBall c₀ (τ q)) = ry (τ q)` (`‖τ q‖ < c₀/2`, squash = identity) `= rx (sqBall c₀ q) = Φx q`; `C²`: composition;
the `C^{2,α}` bound: `|τ| ≤ c₀/2`, `D^jτ` for `j ≤ 3` by the chain rule from `raw_lift_jets` (`U = B(p', r')`) and
`sqBall_jets`, then `ShellReduceAux7.holder_of_jets`-type conversion (the `α`-Hölder quotient of `D²τ` on a ball of radius
`r₁ ≤ 1` is `≤ sup|D³τ|`). -/
theorem transition_of_rawChart (c₀ A : ℝ) (α : ℝ≥0) (hα : α ≤ 1) (hc : 0 < c₀) (hc1 : c₀ < 1) (hA : 0 < A) :
    ∃ r₁ > 0, ∃ CT : ℝ, ∀ (D : G2Datum) (x y : D.M) (Φx Φy rx ry : E7 → D.M),
      RawChart D c₀ A x Φx rx → RawChart D c₀ A y Φy ry →
      D.ρ x / 2 ≤ D.ρ y → D.ρ y ≤ 2 * D.ρ x →
      ∀ p ∈ ball (0 : E7) c₀, Φx p = y →
      ∃ τ : E7 → E7, τ p = 0 ∧ (∀ q ∈ ball p r₁, τ q ∈ ball (0 : E7) (c₀ / 2) ∧ Φy (τ q) = Φx q) ∧
        holderENormOn 2 α (ball p r₁) τ ≤ ENNReal.ofReal CT ∧ ContDiffOn ℝ 2 τ (ball p r₁) := by
  exact transition_of_rawChart' c₀ A α hα hc hc1 hA (raw_lift c₀ A hc hA)

end Approx
end EinsteinSmallDiameter
