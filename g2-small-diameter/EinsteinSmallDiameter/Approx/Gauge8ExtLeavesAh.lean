import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAhAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAhAux2
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesAhAux3

/-!
# `exists_gaugeExt`: from properties of `G_ext` to the clauses of `GaugeExt` for `A_ext = K(G_ext)`

Generic transfer through the radial homotopy operator `K = endRadialK` (`K` commutes with
`σ` and the stabiliser, `ω − π^*ι₀^*ω = dKω + Kdω`). Each lemma takes the needed facts about `G = gaugeG P Fm a b` as
hypotheses (helpers in `Gauge8ExtLeavesAhAux*.lean`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs AHEndModel

/-- **NA1.** `A_ext` is smooth on the wide tube. Plan: on the open tube `gaugeAh = ofSubsingleton.symm ∘ K(G)`
(`if_pos`); `endRadialK_contDiffOn_X3` (`ExtGammaCoreAux4`); `ofSubsingleton.symm` is a continuous linear equivalence
(build it as `ContinuousLinearEquiv` or use `ContinuousAlternatingMap.ofSubsingleton` + `apply_symm_apply`). -/
theorem gaugeAh_smooth (P : Params) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8}) :
    ContDiffOn ℝ ∞ (gaugeAh P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8} := by
  exact gaugeAh_smooth_aux P Fm a b hG

/-- **NA2.** `A_ext = A` on the tube `|X| < r₁`. Plan: `Gauge8.gauge8_K_constructed` gives
`A(n,X)w = ∫₀¹ dA(n,tX)((0,X),(w₁,tw₂)) dt`; by `gaugeG_eq_dA` (hypothesis `hdA`, for `X ≠ 0`; at `tX = 0` the integrand
is one point, or use continuity) this is `∫₀¹ G(n,tX)((0,X),(w₁,tw₂)) dt = K(G)(n,X)(w)` (unfold `endRadialK`, `mDil`,
`curryLeft`; `intervalIntegral` of the evaluation CLM). `r₁ ≤ L_T/4 < 3L_T/8` (`Params.r1_le`). -/
theorem gaugeAh_eqA (I : ConstructionInput) (hF : HasPaperCurvature I) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG I.P Fm a b) {p : NX | ‖p.2‖ < 3 * I.P.LT / 8})
    (hdA : ∀ p : NX, 0 < ‖p.2‖ → ‖p.2‖ < I.P.r1 → ∀ u v : NX,
      gaugeG I.P Fm a b p ![u, v] = fderiv ℝ (I.N.A Fm) p u v - fderiv ℝ (I.N.A Fm) p v u) :
    ∀ p : NX, ‖p.2‖ < I.P.r1 → gaugeAh I.P Fm a b p = I.N.A Fm p := by
  exact gaugeAh_eqA_aux I hF Fm a b hG hdA

/-- **NA3.** `A_ext` is odd under `σ` at every point. Plan: outside the tube both sides are `0` (`‖(nxSigma p).2‖ =
‖p.2‖`); inside, `endRadialK_equivar_X5` with `c = −1`, `f = id`, `M = −id` (`Gauge8ExtAux1.lean`), then `ofSubsingleton.symm`
commutes with `compContinuousLinearMap`. -/
theorem gaugeAh_odd (P : Params) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hodd : ∀ p : NX, ‖p.2‖ < 3 * P.LT / 8 →
      (gaugeG P Fm a b (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = -gaugeG P Fm a b p) :
    ∀ p : NX, (gaugeAh P Fm a b (nxSigma p)).comp (fderiv ℝ nxSigma p) = -gaugeAh P Fm a b p := by
  exact gaugeAh_odd_aux P Fm a b hG hodd

/-- **NA4.** `A_ext` is `coreGroup`-invariant on the wide tube. Plan: `endRadialK_inv'_X1` with
`T = coreActNX g`, `f = coreN g` (differentiable: affine in `n`, from the `Π_σ` formulas in `Stabiliser.lean`),
`M = Xt∘ρ(g)∘Xt⁻¹` (isometry); then `ofSubsingleton.symm`. -/
theorem gaugeAh_equiv (P : Params) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hinv : ∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * P.LT / 8 →
      (gaugeG P Fm a b (coreActNX g p)).compContinuousLinearMap (fderiv ℝ (coreActNX g) p) = gaugeG P Fm a b p) :
    ∀ (g : coreGroup) (p : NX), ‖p.2‖ < 3 * P.LT / 8 →
      (gaugeAh P Fm a b (coreActNX g p)).comp (fderiv ℝ (coreActNX g) p) = gaugeAh P Fm a b p := by
  exact gaugeAh_equiv_aux P Fm a b hG hinv

/-- **NA5.** The curvature identity of `GaugeExt.curv`. Plan: `endAform P Ah = basicPull P (ofSubsingleton ∘ Ah)`
(chain rule for `endXmap`, `endX = g_s Xt`); near `w` this is `basicPull P (K G)` (`Ah = K G` on the open tube);
`basicPull_extDeriv_X1`; `d(KG) = G − π^*ι₀^*G − K dG = G` (`endRadialK_homotopy_on_X1`, `hclosed`, and
`iota0_zero_of_odd_X5` from `hodd` at `(n, 0)`); then `hcurv`. -/
theorem gaugeAh_curv (I : ConstructionInput) (Fm : Fam) (a b : ℝ)
    (hG : ContDiffOn ℝ ∞ (gaugeG I.P Fm a b) {p : NX | ‖p.2‖ < 3 * I.P.LT / 8})
    (hclosed : ∀ p : NX, ‖p.2‖ < 3 * I.P.LT / 8 → extDeriv (gaugeG I.P Fm a b) p = 0)
    (hodd : ∀ p : NX, ‖p.2‖ < 3 * I.P.LT / 8 →
      (gaugeG I.P Fm a b (nxSigma p)).compContinuousLinearMap (fderiv ℝ nxSigma p) = -gaugeG I.P Fm a b p)
    (hcurv : ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      basicPull I.P (gaugeG I.P Fm a b) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w) :
    ∀ w : W, 0 < sqNorm w.2 → I.P.gs * sqNorm w.2 < 3 * I.P.LT / 8 →
      extDeriv (endAform I.P (gaugeAh I.P Fm a b)) w =
        basicPull I.P (nxPullB I.P Fm (gCurvE I)) w - I.P.gs • extDeriv (fun w' : W ↦ endTheta w'.2) w := by
  exact gaugeAh_curv_aux I Fm a b hG hclosed hodd hcurv

/-- **NA6.** Jets of `A_ext` from jets of `G_ext`. Plan: `hK` (= `endRadialK_framed_jets 5`) with `L = L_T`,
`ρ = 9L_T/32` (`4ρ/3 = 3L_T/8`, `ρ ≤ L`), `B = C_G m̃`; on the open set `{‖q.2‖ < 3L_T/8}`, which `nxPt` preserves,
`nxFramed (ofSubsingleton ∘ gaugeAh) = nxFramed (K G)` (`if_pos`, `apply_symm_apply`), so their `iteratedFDeriv` agree at
`p` (`Filter.EventuallyEq.iteratedFDeriv`). -/
theorem gaugeAh_jets (P : Params) (Fm : Fam) (a b CG : ℝ) (hK : EndRadialKJets 5)
    (hG : ContDiffOn ℝ ∞ (gaugeG P Fm a b) {p : NX | ‖p.2‖ < 3 * P.LT / 8})
    (hGj : ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀ (gaugeG P Fm a b)) p‖ ≤ CG * Scales.mt P * P.LT ^ (-(k : ℤ))) :
    ∀ (n₀ : E3) (k : ℕ), k ≤ 5 → ∀ p : NX, ‖p.1‖ ≤ P.LT → ‖p.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (nxFramed P n₀
        (fun q ↦ ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (gaugeAh P Fm a b q))) p‖ ≤
        (Classical.choose hK * CG) * Scales.mt P * P.LT ^ (1 - (k : ℤ)) := by
  exact gaugeAh_jets_aux P Fm a b CG hK hG hGj

end GaugeExtX
end Approx
end EinsteinSmallDiameter
