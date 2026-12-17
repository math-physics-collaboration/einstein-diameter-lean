import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesComm
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesSplitAux1

/-!
# `phiExt_d_jets`, lemma D1c: the exact Leibniz expansion of `d φ_ext`

Helpers in `ExtGammaDJetLeavesSplitAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **D1c.** On the wide tube, `nxFramed(dφ_ext) = mainD + crudeD`, i.e.
`d[a∧Ĵ₀ + Σ_F s_F V̂_F] = (G_ext − dθ̂_lin)∧Ĵ₀ − a∧dĴ₀ + Σ_F (Σ_{F'≠F} d hRegChart F')∧V̂_F + Σ_F s_F dV̂_F`.
Plan: `nxFramed_extDeriv` (`phiExtNX` smooth at `nxPt ξ`: `ExtX4.phiExt_smooth_X4` with `h23`, `hsm`); `ExtJet.framed_phiExt`
rewritten back as `wedge (aF ξ) (Jp ξ) + Σ_F sF F ξ • Vp F ξ` (`ExtJet.framed_pullJ0`, `framed_pull3`, or directly by unfolding
`nxFramed`, `phiExtNX`, `ContinuousAlternatingMap.wedge_compContinuousLinearMap`); `extDeriv_add`, `extDeriv_wedge12`,
`extDeriv_smul3`; `d aF = nxFramed(d Âh) − dTh` (`nxFramed` is linear, `nxFramed_extDeriv`), `nxFramed(d Âh) ξ =
nxFramed gaugeG ξ` (`hdA` at `nxPt ξ ∈ tube`, `(nxPt ξ).2 = ξ.2`) `= form2 frameCoef ξ` (`nxFramed_gaugeG_expand`);
`fderiv (sF F) = Σ_{F'≠F} fderiv (hRegChart F')` (`ExtJet.sF_eq` holds for every `η`, so `sF F` is that sum as a
function; `hRegChart_jets` smoothness; `Curv.CM.S4` is the literal set of `sF_eq`). Differentiability of `aF`, `Jp`, `Vp`
at `ξ`: `ExtJet.contDiffOn_nxFramed_inf`, `chartCoframe_jets`. -/
theorem dPhiExt_split (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (Fm : Fam) (a b : ℝ) (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube P))
    (hdA : ∀ p ∈ tube P, (extDeriv (fun q => ExtJet.ofS (Ah q)) p : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG P Fm a b p)
    (n₀ : E3) (ξ : NX) (hξ : ξ ∈ tube P) :
    (nxFramed P n₀ (fun q => extDeriv (phiExtNX P Fm Ah) q) ξ : NX [⋀^Fin 4]→L[ℝ] ℝ) =
      mainD P Fm a b n₀ ξ + crudeD P Fm Ah n₀ ξ :=
  dPhiExt_split_aux P h23 hgs Fm a b Ah hsm hdA n₀ ξ hξ

end DJet
end Approx
end EinsteinSmallDiameter
