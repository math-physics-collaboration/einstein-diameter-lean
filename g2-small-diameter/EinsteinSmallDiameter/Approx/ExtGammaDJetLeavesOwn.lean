import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOwnAux4

/-!
# `phiExt_d_jets`, lemmas Bo, Bpo: the own family near its plane

Everything is a function of `X = ξ.2` (`CoefAux1e.ownC_eq`: `ownCoef(Ψ̂ξ) = s_is_j Qown(πi,πj)(X)`;
`PotAux2a.own_formula`/`ownFn_eq_Fo`: `hRegChart Fm Fm = Hb(Bm X) + hreg(X) + const` on the tube), and frame derivatives of
functions of `X` are `E_c f = s_c Df(X)(wArr_{πc} X)` (`pr₂ (vD c) = s_c wArr (πc) X`, explicit).
Helpers in `ExtGammaDJetLeavesOwnAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **Bo.** `|∇^k Ro| ≤ C m̃ ε log(1/ε) L_T^{-k}`, `k ≤ 3`.
Content: the components of `Ro` are `s_is_j ρ(πi,πj)(X)` with
`ρ(a,b) = Qown(a,b) + starS(0, u^σ)(a,b)`, `u^σ_c = DHb(BmX)(Bm wArr_c) + Dhreg(X)(wArr_c X)`; the `h̄`-terms cancel exactly
(`Bm (wArr c X) = wBase c (Bm X)`), the `±∂_c hreg` terms of `⋆_X` and `⋆_⊥` cancel for transverse pairs, and
`ρ = 2m̃ Hb(BmX)(e¹³ − e²⁴) + Σ (±2m̃ X_i ∂_j hreg)` (`−(⋆_X − ⋆_⊥)d hreg + 2m̃h̄^r κ`).
Sizes: `|Hb(BmX)| ≤ C ε log(1/ε)` on `|BmX| < 1/8` (`Hb = 2ε(greenR1 − log(L₂/2L_T))`, `PotAux2a.log_ratio_le`;
NOTE `CoefAux1d.Hb_ball` only gives `≤ C`, the sharp version is needed), `‖D^k Hb∘Bm‖ ≤ Cε L_T^{-k}` (`hb_jet`),
`|∂ hreg| ≤ 2C_R m̃` with jets (`gR_jet`), `|X| ≤ L_T`, `m̃L_T = πε/5`; jets by `CoefAux1b.JetOK` and `jets_wedge_sum`.
The table consistency `starS(fidx Fm, u)(i,j) = s_is_j starS(0,u^σ)(πi,πj)` holds for all four families. -/
theorem Ro_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (Ro P Fm n₀) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  exact OwnAux.Ro_jets_core

/-- **Bpo.** The parallel part of the own family: `|∇^k Pa_{Fm}| ≤ C m̃ ε L_T^{-k}`, `k ≤ 3`.
Content: `plI (fidx Fm)` is mapped by `psiPerm Fm` onto `{0,1,2}`, `wArr 0 = 0`, `wArr 1, 2 = −2m̃X_{1,0} e_z`,
`∂_z(Hb∘Bm) = 0`; so the components are `∓2m̃ X_i ∂_z hreg(X)`, `≤ 2m̃·L_T·2C_R m̃ = C m̃ε`, jets alike. -/
theorem Pa_own_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3),
    JetB P 3 (Pa P Fm n₀ Fm) (C * Scales.mt P * Scales.ε P) := by
  exact OwnAux.Pa_jets_core

end DJet
end Approx
end EinsteinSmallDiameter
