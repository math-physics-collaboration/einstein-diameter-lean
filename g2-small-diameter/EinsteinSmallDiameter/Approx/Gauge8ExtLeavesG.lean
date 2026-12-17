import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux2
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux4
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesGAux5

/-!
# `exists_gaugeExt`: the non-jet properties of `G_ext = gaugeG`

Every statement comes with its plan. Helpers are in `Gauge8ExtLeavesGAux*.lean`.
Radial gauge lemma: `G_ext` smooth, closed, odd, `Π_P`-equivariant on the wide tube, `G_ext = F − dθ_A`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

/-- **NG1.** `G_ext` is smooth on the wide tube `|X| < 3L_T/8`.
Plan: `contDiffAt_GlocP` at `npd6C P Fm p` (`nu2P_chart`: `nu2P P (basePlane Fm) (npd6C P Fm p) = ‖p.2‖²`); `npd6C` is
polynomial (`ContDiff ℝ ∞`), so `fderiv (npd6C P Fm)` is smooth; `compContinuousLinearMap` is continuous bilinear
(`ContinuousAlternatingMap.compContinuousLinearMapCLM` / `contDiff` of the composition). -/
theorem gaugeG_smooth (P : Params) (h23 : P.L2 = P.L3) (Fm : Fam) (a b : ℝ) :
    ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8} := fun p hp =>
  (ngA_smoothAt P h23 Fm a b p hp).contDiffWithinAt

/-- **NG2 (copy of `BulkTorsion.dA_eq_Gloc` with the coefficients given).** On the punctured tube `0 < |X| < r₁`,
`G_ext = dA` for the constructed connection `A = I.N.A Fm`.
Plan: the proof of `dA_eq_Gloc` (`GlocBound4.lean`) with `a, b, ω₂₄, ω₃₅` taken from `hab` instead of `hF.curv`
(`gauge8_dA`, `curvF_val`, `curvAt_eq_GlocP`, `npd6_monoVal`), then `omegaAB` evaluated by `Curv.wedge2_apply`. -/
theorem gaugeG_eq_dA (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (a b : ℝ) (hab : CurvAB I a b) (p : NX) (h0 : 0 < ‖p.2‖) (h1 : ‖p.2‖ < I.P.r1) (u v : NX) :
    gaugeG I.P Fm a b p ![u, v] = fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u :=
  ngB_eq_dA I hF h23 Fm a b hab p h0 h1 u v

/-- **NG3.** `G_ext` is closed on the wide tube.
Plan: `extDeriv_GlocP` (needs `h23`, `hgs`; `nu2P_chart`), `omegaAB` is constant hence closed, and `extDeriv` commutes with
the pull-back by the smooth map `npd6C` (same argument as `basicPull_extDeriv_X1`, `ExtGammaLeavesAux2.lean`). -/
theorem gaugeG_closed (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (Fm : Fam) (a b : ℝ) (p : NX) (hp : ‖p.2‖ < 3 * P.LT / 8) :
    extDeriv (gaugeG P Fm a b) p = 0 :=
  ngA_closed P h23 hgs Fm a b p hp

/-- **NG4.** `G_ext` is odd under `σ(n, X) = (n, −X)` on the wide tube (`σ^*G_ext = −G_ext`).
Plan: on `0 < |X| < 3L_T/8`, `gaugeG = nxPullB (gCurvE I) + 2g_sΩ` (as in NG6: `curvAt_eq_GlocP`, `npd6_monoVal`);
`I.F` is odd under the reflection `σ̂` of the base plane (`curvF_equivariant`: `w(σ̂) = −1`; `η²⁴`, `η³⁵` are `σ̂`-odd —
check this first; alternatively use NG2: `G = dA` and `A` odd (`HasOddGauge`) on `|X| < r₁`, and the algebraic
oddness of the constant part outside), `Ω` is odd under `X ↦ −X`; `X = 0` by continuity (NG1). -/
theorem gaugeG_odd (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (a b : ℝ) (hab : CurvAB I a b) (p : NX) (hp : ‖p.2‖ < 3 * I.P.LT / 8) :
    (gaugeG I.P Fm a b (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = -gaugeG I.P Fm a b p :=
  ngD_odd I h23 Fm a b hab p hp

/-- **NG5.** `G_ext` is invariant under the stabiliser `coreGroup` acting by `coreActNX` on the wide tube.
Plan: as NG4 with `curvF_equivariant` (`w = 1` on `Π`), the rotation `ρ(g) ∈ SO(3)` preserving `Ω`, and the chart
identity `chartF P Fm (coreN g n) (ρ(g)X) = g'·chartF P Fm n X` (`Φ_Fm`-conjugate of `g`); `X = 0` by continuity. -/
theorem gaugeG_equiv (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) (Fm : Fam)
    (a b : ℝ) (hab : CurvAB I a b) (g : coreGroup) (p : NX) (hp : ‖p.2‖ < 3 * I.P.LT / 8) :
    (gaugeG I.P Fm a b (coreActNX g p)).compContinuousLinearMap (fderiv ℝ (coreActNX g) p) =
      gaugeG I.P Fm a b p :=
  ngD_equiv I h23 Fm a b hab g p hp

/-- **NG6.** In `W`, on the punctured wide tube, `G_ext` pulls back to `chartF^*I.F − g_s dθ_model`.
Plan: at `q = endXmap w` (`‖q.2‖ = g_s|z|²`, `npd_norm_Xt`): `gaugeG = nxPullB (gCurvE I) + 2g_s Ω` (`curvAt_eq_GlocP`,
`curvF_val` off the planes, `CurvAB` for the `ω` part, `npd6_monoVal` for `X_p^*Ω = Ω(X)`), and
`dθ_model = −2·endXmap^*Ω` (`nph_dtheta`, directional derivatives to `extDeriv`). -/
theorem gaugeG_curv (I : ConstructionInput) (h23 : I.P.L2 = I.P.L3) (Fm : Fam) (a b : ℝ) (hab : CurvAB I a b)
    (w : W) (h0 : 0 < sqNorm w.2) (h1 : I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8) :
    basicPull I.P (gaugeG I.P Fm a b) w =
      basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w :=
  ngE_curv I h23 Fm a b hab w h0 h1

end GaugeExtX
end Approx
end EinsteinSmallDiameter
