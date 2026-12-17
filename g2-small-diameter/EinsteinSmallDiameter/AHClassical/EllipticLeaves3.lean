import EinsteinSmallDiameter.AHClassical.EllipticDefs
import EinsteinSmallDiameter.AHClassical.EllipticIneq
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block B, lemma group 3: elementary inequalities for `K` and `E` (comparison of integrands)

Write `s = sin θ`, `c = cos θ`, `q = 1 − k²`, `Δ = √(1 − k² s²) = √(c² + q s²)`. All statements follow by
comparing integrands on `[0, π/2]` and integrating (`intervalIntegral.integral_mono_on`,
`intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt`), plus the explicit
integrals `∫₀^{π/2} cos θ dθ = 1`, `∫₀^{π/2} cos²θ dθ = π/4`.

* `E < K` for `0 < k < 1` (`Δ < 1/Δ` where `0 < Δ < 1`, i.e. for `θ ∈ (0, π/2]`);
* `E − qK = ∫ k² c²/Δ ≥ k² ∫ c² = k² π/4` (the denominator `Δ ≤ 1`);
* `1 ≤ E` for `k² ≤ 1` (`Δ ≥ c`, `∫ c = 1`);
* `E − 1 ≤ qK` (`Δ − c = q s²/(Δ + c) ≤ q/Δ`);
* `K ≤ π/(2√q)` (`Δ ≥ √q`).
-/

namespace EinsteinSmallDiameter.AHClassical

open Real

/-- **Lemma L3a.** `E(k) < K(k)` for `0 < k < 1`. -/
theorem ellE_lt_ellK {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : ellipticE k < ellipticK k := by
  exact ellIneq_E_lt_K h0 h1

/-- **Lemma L3b.** `E(k) − (1 − k²) K(k) ≥ k² π/4` for `0 ≤ k < 1`
(since `E − qK = ∫₀^{π/2} k² cos²θ / Δ dθ` and `Δ ≤ 1`). In particular `E > qK` for `0 < k < 1`. -/
theorem ellE_sub_mul_ellK_ge {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    k ^ 2 * π / 4 ≤ ellipticE k - (1 - k ^ 2) * ellipticK k := by
  exact ellIneq_E_sub_ge h0 h1

/-- **Lemma L3c.** `1 ≤ E(k)` for `k² ≤ 1` (since `√(1 − k² sin²θ) ≥ cos θ` on `[0, π/2]`). -/
theorem one_le_ellE {k : ℝ} (hk : k ^ 2 ≤ 1) : 1 ≤ ellipticE k := by
  exact ellIneq_one_le_E hk

/-- **Lemma L3d.** `E(k) − 1 ≤ (1 − k²) K(k)` for `0 ≤ k < 1` (pointwise
`√(c² + q s²) − c ≤ q/√(c² + q s²)`). -/
theorem ellE_sub_one_le {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    ellipticE k - 1 ≤ (1 - k ^ 2) * ellipticK k := by
  exact ellIneq_E_sub_one_le h0 h1

/-- **Lemma L3e.** `K(k) ≤ π / (2 √(1 − k²))` for `0 ≤ k < 1` (pointwise `Δ ≥ √q`). -/
theorem ellK_le_pi_div_sqrt {k : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) :
    ellipticK k ≤ π / (2 * Real.sqrt (1 - k ^ 2)) := by
  exact ellIneq_K_le h0 h1

end EinsteinSmallDiameter.AHClassical
