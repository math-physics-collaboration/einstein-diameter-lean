import EinsteinSmallDiameter.AHClassical.EllipticLeaves5
import EinsteinSmallDiameter.AHClassical.EllipticSystem
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Block B, lemma group 6: `q(t)`, `E(t)` as functions of `t = 2K`: the Atiyah–Hitchin ODE system and bounds

For `t > π` write `k = kOfB t`, so `2K(k) = t` (`kOfB_spec`), `q = qT t = 1 − k²`, `E = ET t = E(k)`.

* `k'(t) = 1/(2K'(k)) = k q / (2 (E − qK))` (chain rule on `2K(kOfB t) = t`, `kOfB` differentiable by L5c);
* `q' = −2k k' = −(1 − q) q/(E − qt/2)`, `E' = E'(k) k' = q(E − t/2)/(2(E − qt/2))`
  (the Atiyah–Hitchin ODE system);
* `e^{−t} ≤ q ≤ e⁸ e^{−t}` (from `½ log(1/q) ≤ K ≤ ½ log(1/q) + 4`, lemmas L4b, L4c);
* `E − qt/2 ≥ 1/4` for `t ≥ 4`: `E − qK ≥ k² π/4` (L3b) and `q ≤ (π/t)²` (L3e), so
  `E − qt/2 ≥ (1 − π²/16) π/4 ≈ 0.3009 ≥ 1/4`, using `3.14 < π < 3.15` (`Real.pi_gt_d2`, `Real.pi_lt_d2`).
-/

namespace EinsteinSmallDiameter.AHClassical

open Real

/-- **Lemma L6a.** Derivative of the inverse modulus: for `t > π`, with `k = kOfB t`,
`k'(t) = k (1 − k²) / (2 (E(k) − (1 − k²) K(k)))`. -/
theorem kOfB_hasDerivAt {t : ℝ} (ht : π < t) :
    HasDerivAt kOfB (kOfB t * (1 - kOfB t ^ 2) /
      (2 * (ellipticE (kOfB t) - (1 - kOfB t ^ 2) * ellipticK (kOfB t)))) t := by
  exact ellSys_kOfB_hasDerivAt ht

/-- **Lemma L6b.** The first equation of the Atiyah–Hitchin ODE system: `dq/dt = −(1 − q) q/(E − q t/2)` for `t > π`. -/
theorem qT_hasDerivAt {t : ℝ} (ht : π < t) :
    HasDerivAt qT (-(1 - qT t) * qT t / (ET t - qT t * t / 2)) t := by
  exact ellSys_qT_hasDerivAt ht

/-- **Lemma L6c.** The second equation of the Atiyah–Hitchin ODE system: `dE/dt = q (E − t/2)/(2 (E − q t/2))` for `t > π`. -/
theorem ET_hasDerivAt {t : ℝ} (ht : π < t) :
    HasDerivAt ET (qT t * (ET t - t / 2) / (2 * (ET t - qT t * t / 2))) t := by
  exact ellSys_ET_hasDerivAt ht

/-- **Lemma L6d.** Exponential smallness of `q`: `q(t) ≤ e⁸ e^{−t}` for `t > π`. -/
theorem qT_le_exp {t : ℝ} (ht : π < t) : qT t ≤ Real.exp 8 * Real.exp (-t) := by
  exact ellSys_qT_le_exp ht

/-- **Lemma L6e.** Lower bound `e^{−t} ≤ q(t)` for `t > π` (not needed downstream; shows L6d is sharp
up to the constant). -/
theorem exp_neg_le_qT {t : ℝ} (ht : π < t) : Real.exp (-t) ≤ qT t := by
  exact ellSys_exp_neg_le_qT ht

/-- **Lemma L6f.** The denominator of the Atiyah–Hitchin ODE system is bounded below for `t ≥ 4`:
`1/4 ≤ E(t) − q(t) t/2`. -/
theorem ET_sub_qT_ge_quarter {t : ℝ} (ht : 4 ≤ t) : 1 / 4 ≤ ET t - qT t * t / 2 := by
  exact ellSys_ET_sub_qT_ge_quarter ht

end EinsteinSmallDiameter.AHClassical
