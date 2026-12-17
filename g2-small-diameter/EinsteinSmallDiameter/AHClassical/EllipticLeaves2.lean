import EinsteinSmallDiameter.AHClassical.EllipticLeaves1
import EinsteinSmallDiameter.AHClassical.EllipticLegendre
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Block B, lemma group 2: Legendre's derivative formulas and smoothness of `K`, `E`

From the lemmas of `EllipticLeaves1` (only their statements are used):

* `K'(k) = (E − qK)/(k q)`, `E'(k) = (E − K)/k` for `0 < k < 1`, `q = 1 − k²` (DLMF 19.4.1–19.4.2);
* hence `K`, `E` are `C^∞` on `(0, 1)` (bootstrap: if `K, E` are `C^n`, the right-hand sides are
  `C^n`, so `K, E` are `C^{n+1}`).
-/

namespace EinsteinSmallDiameter.AHClassical

open Real
open scoped ContDiff

/-- **Lemma L2a.** Legendre's formula `dK/dk = (E − (1 − k²) K)/(k (1 − k²))` for `0 < k < 1`
(DLMF 19.4.1). -/
theorem ellK_hasDerivAt {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    HasDerivAt ellipticK
      ((ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2))) k := by
  exact ellK_hasDerivAt' h0 h1

/-- **Lemma L2b.** Legendre's formula `dE/dk = (E − K)/k` for `0 < k < 1` (DLMF 19.4.2). -/
theorem ellE_hasDerivAt {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    HasDerivAt ellipticE ((ellipticE k - ellipticK k) / k) k := by
  exact ellE_hasDerivAt' h0 h1

/-- **Lemma L2c.** `K` and `E` are smooth (`C^∞`, not analytic) on `(0, 1)`. -/
theorem ellKE_contDiffOn :
    ContDiffOn ℝ ∞ ellipticK (Set.Ioo 0 1) ∧ ContDiffOn ℝ ∞ ellipticE (Set.Ioo 0 1) := by
  exact ellKE_contDiffOn'

end EinsteinSmallDiameter.AHClassical
