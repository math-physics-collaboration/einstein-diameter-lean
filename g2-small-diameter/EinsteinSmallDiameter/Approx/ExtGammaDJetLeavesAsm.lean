import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesBase
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOwn
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOther
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesAsmAux3

/-!
# `phiExt_d_jets`, lemmas Bj, Bm: bounded forms and the assembly of `mainR`

Helpers in `ExtGammaDJetLeavesAsmAux*.lean`. `mainR_jets` uses the statements of `Rb_jets`,
`Ro_jets`, `Rf_jets`, `Pa_own_jets`, `Pa_other_jets`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **Bj.** `Ĵ₀` and `χ̂_F` are bounded with jets `≤ C L_T^{-k}`, `k ≤ 3` (polynomials of the coframe).
Plan: `Jp` by `ExtJet.framed_pullJ0`; `chiP F = Σ_{F'≠F} stdPull (Vs F')` = sums of `α∧α∧α` (`stdPull_dict` style
unfolding or directly `wedge_compContinuousLinearMap`); `chartCoframe_jets` (region `|u| ≤ 2L_T`), `ExtJet.JB.bil`. -/
theorem Jp_chiP_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (Jp P Fm n₀) C ∧ ∀ F : Fam, JetB P 3 (chiP P Fm n₀ F) C := by
  exact AsmAux2.Jp_chiP_jets_aux

/-- **Bm (Leibniz assembly).** `|∇^k mainR| ≤ C m̃ ε log(1/ε) L_T^{-k}`, `k ≤ 3`.
Plan: `Rb_jets`, `Ro_jets`, `Rf_jets` (three families in `S4.erase Fm`), `Pa_own_jets`/`Pa_other_jets` (case `F = Fm`),
`Jp_chiP_jets`; `m̃ε ≤ m̃ε log(1/ε)` (`PotAux2a.one_le_logeps`); `ExtJet.JB.add`, `JB.finsetSum`, `JB.bil` with
`ExtJet.wedgeC 2 2`, `wedgeC 1 3` (norm bounds `ContinuousAlternatingMap.norm_wedge_le`); convert `JB` at each point of
the region to `JetB`. -/
theorem mainR_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (mainR P Fm a b n₀) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  exact AsmAux3.mainR_jets_aux

end DJet
end Approx
end EinsteinSmallDiameter
