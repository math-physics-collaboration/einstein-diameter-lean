import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The complete elliptic integrals `K` and `E`

The classical Atiyah–Hitchin package
(`AHClassical/Package.lean`) states the metric coefficients in terms of these two definitions.

Legendre's normal form, with the modulus `k` (not the parameter `m = k²`), as in DLMF §19.2(ii):
`K(k) = ∫₀^{π/2} dθ / √(1 − k² sin²θ)`, `E(k) = ∫₀^{π/2} √(1 − k² sin²θ) dθ`.
So `K(0) = E(0) = π/2`, `K(k) → ∞` and `E(k) → 1` as `k → 1`.
-/

namespace EinsteinSmallDiameter.AHClassical

/-- The complete elliptic integral of the first kind, `K(k) = ∫₀^{π/2} dθ / √(1 − k² sin²θ)`. -/
noncomputable def ellipticK (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), 1 / Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

/-- The complete elliptic integral of the second kind, `E(k) = ∫₀^{π/2} √(1 − k² sin²θ) dθ`. -/
noncomputable def ellipticE (k : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sqrt (1 - k ^ 2 * Real.sin θ ^ 2)

end EinsteinSmallDiameter.AHClassical
