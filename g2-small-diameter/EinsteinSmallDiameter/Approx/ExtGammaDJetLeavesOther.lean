import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesOtherAux5

/-!
# `phiExt_d_jets`, lemmas Bf, Bpf: the other three families

Near every point of the wide tube, `otherCoef F (Ψ̂ξ) = s_is_j PhiAB(πi,πj)(Θ̂ξ)` (`CoefAux2a.otherCoef_local`),
`hRegChart F = sigLoc ∘ Θ̂` (`PotAux2b.hF_eq_gsig`, `gsig_local`) and `DΘ̂ = Σ_a α_a ⊗ (wv F a + Mv F a Θ̂)`
(`CoefAux2a.thetaHat_fderiv`), so `uF F ξ c = s_c dsig(πc)(Θ̂ξ)` (with `coframe_dual`), and by definition
`PhiAB + (dsig₃e⁴⁵ + dsig₄e⁵³ + dsig₅e³⁴) = Rform`. Tables: `psiPerm F`, `psiSign F` of the family `F`.
Helpers in `ExtGammaDJetLeavesOtherAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **Bf (a copy of the JC2c assembly with `Rform` in place of `PhiAB`).** For `F ≠ Fm`:
`|∇^k Rf_F| ≤ C m̃ ε log(1/ε) L_T^{-k}`, `k ≤ 3`.
Plan: components of `Rf F` are locally `s_is_j Rform(πi,πj)(Θ̂ξ)`; sharp atoms at distance `≥ 3L_T/16` from the charges
(`thetaHat_charge_dist` gives `3L_T/8`): `2m̃ Hb∘xOf` (`CoefAux2b.Hbx_jets`: `Cε(1+|log(L₂/2L_T)|)(2L₂)^{-k}`, and
`1 + log(L₂/2L_T) ≤ 2 log(1/ε)`), `blkMain` (`Blk.good_main5`: `C m̃ ε`, σ-weighted; copy `Blk.blkMain_jets_aux` WITHOUT the
final weakening `ε ≤ 1`), `blkTail` (`Blk.goodTail5`: `C m̃ ε log(1/ε)`; copy `Blk.blkTail_jets_aux` without the weakening
`ε log(1/ε) ≤ 1`); then `CoefAux2a_Faa.comp_scaled_bound` with `thetaHat_jets` (as in `CoefAux2b.otherC_jets_assembly`),
and `jets_wedge_sum`. Compare the curvature lemma, (iii) (`|β| ≤ C m̃(g_s/r + ε log(1/ε))`, `r ≥ 15L_T/32` here). -/
theorem Rf_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ n₀ : E3,
    JetB P 3 (Rf P Fm n₀ F) (C * Scales.mt P * Scales.ε P * Real.log (1 / Scales.ε P)) :=
  OtherAux5.Rf_jets_main

/-- **Bpf.** For `F ≠ Fm`, the parallel part: `|∇^k Pa_F| ≤ C m̃ ε L_T^{-k}`, `k ≤ 3`.
Plan: locally the components are `∓2m̃ X_i ∂_z sigLoc(Θ̂) = ∓2m̃ X_i χ gArr₂(Θ̂)` (`sigLoc = Hb∘xOf + Tarr`, `xOf` does not
depend on `X₂`, `Tarr = χ·Aarr` with `χ` a function of `ρ_X`, `∂Aarr = gArr`); `Blk.good_gArr5` (`|D^j gArr| ≤ Cε σ^{-1-j}`,
`σ = L_T + ρ_X`), `Good5.coord`, `Good5.mul` with `χ` (`good_chi5`) give `C ε` σ-weighted (exactly as `good_main5`, with
`gArr 2`); for `ρ_X > L₂/2` the term vanishes; then `comp_scaled_bound` with `thetaHat_jets`, times `2m̃`.
Compare the potentials lemma, (iv): `|(dh_F)_∥| ≤ C m̃(g_s/r_F + ε)`. -/
theorem Pa_other_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ n₀ : E3,
    JetB P 3 (Pa P Fm n₀ F) (C * Scales.mt P * Scales.ε P) :=
  OtherAux5.Pa_other_jets_main

end DJet
end Approx
end EinsteinSmallDiameter
