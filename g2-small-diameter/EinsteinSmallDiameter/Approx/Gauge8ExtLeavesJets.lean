import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoef
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesJetsAux1

/-!
# Shared jets layer: frame jets of `G_ext` (assembly)

`gaugeG_jets` is the order-`≤ 5` bound `|∇^kG_ext| ≤ C m̃ L_T^{−k}` of the radial gauge lemma in the frame `(λ, dX)`, on the
chart region `{|u| ≤ L_T, |X| ≤ 9L_T/32}`, uniformly in `P, Fm, n₀` and the `ω`-coefficients.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs

/-- **JA1 (assembly).** Plan: on the open set `U = {‖ξ.1‖ < 2L_T, ‖ξ.2‖ < 3L_T/8}` rewrite
`nxFramed G` by `nxFramed_gaugeG_expand` (a global identity, so `iteratedFDeriv` of both sides agree), then
`jets_wedge_sum 5`-style bound at each `k ≤ 5` with `c_{ij} = ½ frameCoef∘Ψ̂` (`frameCoef_jets`, `B = C₁m̃`),
`α_i = chartCoframe` (`chartCoframe_jets`, `A = C₂`), `L = L_T`; `C = max_k Ck · C₁ · C₂²/2`. -/
theorem gaugeG_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (gaugeG P Fm a b)) p‖ ≤ C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  exact JAAux.gaugeG_jets_aux

end GaugeExtX
end Approx
end EinsteinSmallDiameter
