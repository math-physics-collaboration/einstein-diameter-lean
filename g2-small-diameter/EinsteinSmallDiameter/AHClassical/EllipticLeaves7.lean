import EinsteinSmallDiameter.AHClassical.EllipticDecay
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Block B, lemma group 7: decay of all derivatives from the Atiyah–Hitchin ODE system (abstract form)

This file does not mention `K`, `E`: it is the induction (every derivative of `q` or
`E` in the Atiyah–Hitchin ODE system contains a factor `q`) for ANY pair of functions `q`, `E` on `(π, ∞)` that solve
the system with `D = E − q t/2 > 0`, `D ≥ 1/4` on `[4, ∞)`, and `|q| ≤ C₀ e^{−t}`, `|E − 1| ≤ C₀(1+t)e^{−t}`
on `[4, ∞)`. It is applied to `qT`, `ET` in `EllipticFacts`.

Suggested route (all bounds pointwise at `t ≥ 4`; `iteratedDeriv j f t` only depends on `f` near `t`,
`Filter.EventuallyEq.iteratedDeriv_eq`):
1. Class `P` of functions smooth on `(π,∞)` with `|f^{(j)}(t)| ≤ C_j (1+t)^{N_j}` on `[4,∞)` for every `j`;
   class `X` (same with an extra factor `e^{−t}`). `P` is closed under `+`, `·` (Leibniz,
   `iteratedDeriv_mul`), contains `t ↦ t` and constants; `P · X ⊆ X`; `X ⊆ P`.
2. By induction on `j`, `q, E, D, 1/D` have polynomially bounded `j`-th derivatives:
   `q' = −(1 − q) q · (1/D)`, `E' = q (E − t/2) · (1/(2D))`, `(1/D)' = −D' (1/D)²`, with `1/D ≤ 4`.
3. Then by induction on `j`, `q^{(j)}`, `(E − 1)^{(j)}` are in `X` at order `j`: `q' = q · G`,
   `(E − 1)' = q · H` with `G, H ∈ P`.
-/

namespace EinsteinSmallDiameter.AHClassical

open Real
open scoped ContDiff

/-- **Lemma L7a.** Decay to all orders from the Atiyah–Hitchin ODE system (abstract form). -/
theorem ellDecay_of_ode {q E : ℝ → ℝ}
    (hq : ContDiffOn ℝ ∞ q (Set.Ioi π)) (hE : ContDiffOn ℝ ∞ E (Set.Ioi π))
    (hD : ∀ t, π < t → 0 < E t - q t * t / 2)
    (hq' : ∀ t, π < t → HasDerivAt q (-(1 - q t) * q t / (E t - q t * t / 2)) t)
    (hE' : ∀ t, π < t → HasDerivAt E (q t * (E t - t / 2) / (2 * (E t - q t * t / 2))) t)
    (hD4 : ∀ t, 4 ≤ t → 1 / 4 ≤ E t - q t * t / 2)
    {C₀ : ℝ} (hq0 : ∀ t, 4 ≤ t → |q t| ≤ C₀ * Real.exp (-t))
    (hE0 : ∀ t, 4 ≤ t → |E t - 1| ≤ C₀ * (1 + t) * Real.exp (-t)) (j : ℕ) :
    ∃ C : ℝ, ∃ N : ℕ, ∀ t, 4 ≤ t →
      |iteratedDeriv j q t| + |iteratedDeriv j (fun s => E s - 1) t|
        ≤ C * (1 + t) ^ N * Real.exp (-t) := by
  exact ellDec_main hq hE hD hq' hE' hD4 hq0 hE0 j

/-- **Lemma L7b.** A polynomial times `e^{−t}` is `O(e^{−t/2})` on `[0, ∞)`. -/
theorem ellDecay_half (C : ℝ) (N : ℕ) :
    ∃ C' : ℝ, ∀ t, 0 ≤ t → C * (1 + t) ^ N * Real.exp (-t) ≤ C' * Real.exp (-t / 2) := by
  exact ellDec_half C N

end EinsteinSmallDiameter.AHClassical
