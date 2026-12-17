import EinsteinSmallDiameter.AHClassical.EllipticDefs
import EinsteinSmallDiameter.AHClassical.EllipticDiffInt
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Block B, lemma group 1: differentiation of `K`, `E` under the integral sign

Write `Δ(k, θ) = √(1 − k² sin²θ)`. For `|k| < 1` the integrands of `ellipticK` and `ellipticE` are
smooth in `k` with derivatives bounded uniformly in `θ` on a neighbourhood of `k`, so
(DLMF 19.4.1–19.4.2, before simplification)

* `K'(k) = ∫₀^{π/2} k sin²θ / Δ³ dθ`,
* `E'(k) = − ∫₀^{π/2} k sin²θ / Δ dθ`,

and the integration-by-parts identity `∫₀^{π/2} Δ⁻³ dθ = E(k)/(1 − k²)` holds, from the pointwise
identity `(1 − k²)/Δ³ = Δ − k² · d/dθ (sin θ cos θ / Δ)` (the boundary term vanishes at `0`, `π/2`).
-/

namespace EinsteinSmallDiameter.AHClassical

open Real

/-- **Lemma L1a.** Differentiation of `K` under the integral sign: for `|k| < 1`,
`K'(k) = ∫₀^{π/2} k sin²θ / (1 − k² sin²θ)^{3/2} dθ`. -/
theorem ellK_hasDerivAt_integral {k : ℝ} (hk : |k| < 1) :
    HasDerivAt ellipticK
      (∫ θ in (0 : ℝ)..(π / 2), k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3) k := by
  exact ellDI_K_hasDerivAt_integral hk

/-- **Lemma L1b.** Differentiation of `E` under the integral sign: for `|k| < 1`,
`E'(k) = − ∫₀^{π/2} k sin²θ / (1 − k² sin²θ)^{1/2} dθ`. -/
theorem ellE_hasDerivAt_integral {k : ℝ} (hk : |k| < 1) :
    HasDerivAt ellipticE
      (∫ θ in (0 : ℝ)..(π / 2), -(k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))) k := by
  exact ellDI_E_hasDerivAt_integral hk

/-- **Lemma L1c.** The integration-by-parts identity behind Legendre's formula for `K'`: for `|k| < 1`,
`∫₀^{π/2} (1 − k² sin²θ)^{−3/2} dθ = E(k)/(1 − k²)`. -/
theorem ellK_integral_inv_cube {k : ℝ} (hk : |k| < 1) :
    ∫ θ in (0 : ℝ)..(π / 2), 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3
      = ellipticE k / (1 - k ^ 2) := by
  exact ellDI_integral_inv_cube hk

end EinsteinSmallDiameter.AHClassical
