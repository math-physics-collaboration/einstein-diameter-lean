import EinsteinSmallDiameter.AHClassical.EllipticDefs
import EinsteinSmallDiameter.AHClassical.EllipticLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Block B, lemma group 4: the logarithmic two-sided bound for `K`

With `q = 1 − k²`, `Δ = √(1 − k² sin²θ)`, `0 < k < 1`:

* `∫₀^{π/2} sin θ / Δ dθ = arsinh(k/√q)/k = log((1 + k)/√q)/k` (antiderivative
  `θ ↦ −arsinh(k cos θ/√q)/k`, whose derivative is `sin θ/√(q + k² cos²θ) = sin θ/Δ`);
* lower bound: `1/Δ ≥ sin θ/Δ`, so `K ≥ log((1+k)/√q)/k ≥ log(1/√q) = ½ log(1/q)`;
* upper bound: `1/Δ = sin θ/Δ + (1 − sin θ)/Δ` and `(1 − sin θ)/Δ ≤ 1` (because `Δ ≥ cos θ ≥ 1 − sin θ`), so
  `K ≤ log((1+k)/√q)/k + π/2`; and `log((1+k)/√q)/k − ½ log(1/q) ≤ 3/2` (true supremum `1`), using
  `log(1+k) ≤ k` and `−log(1−k) ≤ k/(1−k)`. Since `3/2 + π/2 < 4`, `K ≤ ½ log(1/q) + 4`.
-/

namespace EinsteinSmallDiameter.AHClassical

open Real

/-- **Lemma L4a.** `∫₀^{π/2} sin θ / √(1 − k² sin²θ) dθ = log((1 + k)/√(1 − k²)) / k` for `0 < k < 1`. -/
theorem ellK_integral_sin {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ∫ θ in (0 : ℝ)..(π / 2), sin θ / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)
      = Real.log ((1 + k) / Real.sqrt (1 - k ^ 2)) / k := by
  exact ellLog_integral_sin h0 h1

/-- **Lemma L4b.** Lower bound `½ log(1/(1 − k²)) ≤ K(k)` for `0 < k < 1`. -/
theorem ellK_ge_half_log {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    Real.log (1 / (1 - k ^ 2)) / 2 ≤ ellipticK k := by
  exact ellLog_ge h0 h1

/-- **Lemma L4c.** Upper bound `K(k) ≤ ½ log(1/(1 − k²)) + 4` for `0 < k < 1` (the true supremum of
`K − ½ log(1/q)` is `π/2`, attained as `k → 0`). -/
theorem ellK_le_half_log {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ellipticK k ≤ Real.log (1 / (1 - k ^ 2)) / 2 + 4 := by
  exact ellLog_le h0 h1

end EinsteinSmallDiameter.AHClassical
