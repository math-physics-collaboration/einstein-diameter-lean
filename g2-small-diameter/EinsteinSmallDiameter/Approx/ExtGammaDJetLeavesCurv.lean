import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesCurvAux2

/-!
# `phiExt_d_jets`, lemma D2: the curvature of `Ah` on `NX`

`GaugeExt.curv` is stated in `W` on the punctured tube; we need `dAh = G_ext` (`gaugeG`) on all of the wide tube in `NX`.
Helpers in `ExtGammaDJetLeavesCurvAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX AHEndModel

/-- **D2.** If `Ah` is smooth on the wide tube and satisfies the curvature clause of `GaugeExt` (in `W`), then
`d(Ah) = G_ext = gaugeG` on the whole wide tube of `NX`, including `X = 0`.
Plan: (1) for `w` with `0 < |z|²`, `g_s|z|² < 3L_T/8`: `basicPull (d Âh) w = d(endAform Ah) w`
(`Gauge8ExtLeavesAhAux2.endAform_eq_basicPull_aux`, `ExtGammaLeavesAux2.basicPull_extDeriv_X1` with `ρ = 3L_T/8`)
`= basicPull(nxPullB gCurvE) w − g_s dθ_model w` (`hcurv`) `= basicPull gaugeG w` (`GaugeExtX.gaugeG_curv`, needs `hab`, `h23`).
(2) Injectivity of `basicPull` at such `w`: for `p = (n, X)`, `0 < |X| < 3L_T/8`, choose a smooth local section
`s` of `X = g_s Xt(z)` near `X` (e.g. through `ghZ`, `ghZ_spec`, or `npd_xh_surj` plus surjectivity of `D xh` at `z ≠ 0`);
then `om p = (basicPull om (n, s X)).compContinuousLinearMap (D(id × s) p)` (chain rule, `endXmap ∘ (id × s) = id`).
(3) `X = 0`: both sides are continuous on the tube (`hsm`: `ContDiffOn.continuousOn_fderivWithin`/`contDiff_extDeriv`
style; `gaugeG_smooth`), and `(n, X)` with `X ≠ 0` accumulate at `(n, 0)`.
Note: `GaugeExt.curv` uses `curvE I`, which is `gCurvE I` by definition; `gaugeG_curv` is the same identity for
`gaugeG`; no hypothesis on `Ah` beyond smoothness and `curv` is used. -/
theorem dAh_eq_gaugeG (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (Ah : NX → (NX →L[ℝ] ℝ)) (hsm : ContDiffOn ℝ ∞ Ah (tube I.P))
    (hcurv : ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      extDeriv (endAform I.P Ah) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W => endTheta w'.2) w) :
    ∀ p ∈ tube I.P, (extDeriv (fun q => ExtJet.ofS (Ah q)) p : NX [⋀^Fin 2]→L[ℝ] ℝ) = gaugeG I.P Fm a b p := by
  exact dAh_eq_gaugeG_main I h23 Fm a b hab Ah hsm hcurv

end DJet
end Approx
end EinsteinSmallDiameter
