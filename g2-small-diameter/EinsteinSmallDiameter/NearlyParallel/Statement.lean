import EinsteinSmallDiameter.NearlyParallel.Curvature

/-!
# L1: a nearly parallel G₂-structure is Einstein — the statement

Bryant, *Some remarks on
G₂-structures*, (4.30): if `dφ = τ₀ ⋆φ` for a G₂-structure `φ` then `Ric = (3/8) τ₀² g`.

The hypothesis package `NearlyParallelG2` is in `Defs.lean` (G₂ frame at every point, with the
standard form `φ₀` and orientation `vol = -e⁰¹²³⁴⁵⁶`; `dφ = τ₀ ⋆φ`).

We assume `τ₀ ≠ 0`. This is necessary: for `τ₀ = 0` (closed
G₂-structures) the conclusion `Ric = 0` is false in general (Bryant, §4.4: `Scal = -½|τ₂|²`).
The case used here is `τ₀ = ±4`, where the conclusion is `Ric = 6 g`, the field `ricci_eq` of
`ClosedEinsteinSevenManifold` in `MainStatement.lean`.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace NearlyParallel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
  [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E7) ∞ E7 (fun x : M ↦ TangentSpace 𝓘(ℝ, E7) x)]

/-- **L1 (Bryant (4.30)).** A nearly parallel G₂-structure `dφ = τ₀ ⋆φ` with `τ₀ ≠ 0` on a
Riemannian 7-manifold is Einstein: `Ric = (3/8) τ₀² g` at every point. -/
theorem ricci_eq_of_nearlyParallel (P : NearlyParallelG2 M) (hτ : P.τ₀ ≠ 0) (x : M) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
      ((3 / 8) * P.τ₀ ^ 2) • innerₗ (TangentSpace 𝓘(ℝ, E7) x) :=
  ricci_eq P hτ x

/-- The case used for `MainStatement.lean` (`ricci_eq` with constant 6): `τ₀ = 4` or `τ₀ = -4`
gives `Ric = 6 g`. -/
theorem ricci_eq_six_of_nearlyParallel (P : NearlyParallelG2 M) (hτ : P.τ₀ = 4 ∨ P.τ₀ = -4)
    (x : M) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E7) M).ricciTensor x =
      (6 : ℝ) • innerₗ (TangentSpace 𝓘(ℝ, E7) x) := by
  have h0 : P.τ₀ ≠ 0 := by
    rcases hτ with h | h
    · rw [h]; exact four_ne_zero
    · rw [h]; exact neg_ne_zero.2 four_ne_zero
  have h6 : (3 / 8 : ℝ) * P.τ₀ ^ 2 = 6 := by
    have hsq : P.τ₀ ^ 2 = 16 := by
      rcases hτ with h | h
      · rw [h]; ring
      · rw [h]; ring
    rw [hsq]; ring
  rw [ricci_eq_of_nearlyParallel P h0 x, h6]

end NearlyParallel
end EinsteinSmallDiameter
