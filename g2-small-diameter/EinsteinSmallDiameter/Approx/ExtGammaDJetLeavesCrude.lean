import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCrudeAux3

/-!
# `phiExt_d_jets`, lemma Bc: the crude terms `−a∧dĴ₀ + Σ s_F dV̂_F`

Helpers in `ExtGammaDJetLeavesCrudeAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **Bc.** For `Ah` with the smoothness and jets clauses of `GaugeExt` (constant `Cg`):
`|∇^k crudeD| ≤ C m̃ ε log(1/ε) L_T^{-k}`, `k ≤ 3`, `C` depending only on `Cg`.
Plan: (i) `dα_a` is a CONSTANT 2-form of size `≤ 4m̃` (`chartCoframe_apply`: the coefficients of `cfE` are affine in `ξ` with
slopes `L_T/(L₂L₃) = 2m̃` and `2m̃`); so `dĴ₀ = d(−α₀∧α₅ − α₁∧α₃ + α₂∧α₄)` and `dV̂_F` (`ExtJet.framed_pullJ0`,
`framed_pull3`, `extDeriv_wedge12`-type Leibniz or a direct computation) have jets `≤ C m̃ L_T^{-k}` (`ExtJet.JB.bil`,
`chartCoframe_jets`); NOTE the bound needs the slope `2m̃`, not the cruder `1/(8L_T)` of `JFAux.norm_cfQ_apply_le`.
(ii) `a = nxFramed Âh − θ̂`: jets `≤ (Cg + C) m̃ L_T^{1−k} = C' ε L_T^{-k}` (hypothesis `hj`, `ExtJet.thetaHat_JB`,
`ExtJet.mt_LT_eq`). (iii) `sF F = Σ_{F'≠F} hRegChart` (`ExtJet.sF_eq`), `|·| ≤ Cε log(1/ε)`, jets `≤ Cε L_T^{-k}`
(`hRegChart_jets`, `ExtJet.hRegChart_JB`), `log(1/ε) ≥ 1` (`PotAux2a.one_le_logeps`). Leibniz (`JB.bil`, `wedgeC`).
If `Cg < 0` the hypothesis `hj` (order 0) is contradictory; no case split is needed if `C` uses `max Cg 0`. -/
theorem crudeD_jets (Cg : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (Ah : NX → (NX →L[ℝ] ℝ)),
    ContDiffOn ℝ ∞ Ah (tube P) →
    (∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀
        (fun q => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (Ah q))) p‖ ≤
        Cg * Scales.mt P * P.LT ^ (1 - (k : ℤ))) →
    ∀ n₀ : E3, JetB P 3 (crudeD P Fm Ah n₀) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) := by
  exact CrudeAux.crudeD_jets_aux Cg

end DJet
end Approx
end EinsteinSmallDiameter
