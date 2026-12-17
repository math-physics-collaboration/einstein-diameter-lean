import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesPotAux2b

/-!
# Shared jets layer: potentials to order 6

The library's derivative bounds of the potentials stop at order 3 (`CFBoundAux3–7`), but their proofs are compactness /
homogeneity / periodicity arguments in which the order is a free parameter, and the raw inputs go to order 6
(`exists_green_unit`, `arrayPot_regular`, `arrayPot_osc_decay`, `hCh_iter_bound`). Here: the order-6 unit-scale atoms
(copies of the order-3 proofs with `k ≤ 6`, `Finset.range 7`) and the near-plane chart jets of the potentials
`h_F`, the input of `phiExt_jets` and of `otherCoef_jets`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs

/-- **P1a (`BulkTorsion.cfb_array_unit` to order 6).** Away from the charges `(0,0,2j)` (distance `≥ 1/64`) the
unit array potential has `|𝔥(Y)| ≤ C(1 + log(1+ρ_Y))` and `|D^k𝔥(Y)| ≤ C(1+ρ_Y)^{−k}`, `1 ≤ k ≤ 6`. Plan: the proof of
`cfb_array_unit` with `k ≤ 6`: `cfb_array_near_bound k` (any `k`), `arrayPot_osc_decay` (`k ≤ 6`), `cfb_log_rhoAx_bound`
extended to `k ≤ 6` (`cfb_logNorm_sphere_bound k` is for any `k`; homogeneity), `cfb_exp_decay k`. -/
theorem array_unit_six : ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Assembly.Potentials.E3,
    (∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • Assembly.Potentials.ez‖) →
    |Assembly.Potentials.arrayPot Y| ≤ C * (1 + Real.log (1 + Assembly.Potentials.rhoAx Y)) ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      ‖iteratedFDeriv ℝ k Assembly.Potentials.arrayPot Y‖ ≤ C * (1 + Assembly.Potentials.rhoAx Y)⁻¹ ^ k := PotAux1.array_unit_six_aux

/-- **P1b (`BulkTorsion.greenR1_bound`, `Ssum_bound` to order 6).** The regularised unit Green function and the
lattice cut-off sum have all derivatives of order `≤ 6` bounded on `ℝ²`. Plan: the order-3 proofs with `k ≤ 6`
(`exists_green_unit` gives `g` to order 6; `green1_far_bound` is compactness + periodicity, any order; `Ssum` is locally
a single compactly supported smooth bump, `HasCompactSupport.exists_bound_iteratedFDeriv`). -/
theorem greenR1_Ssum_six : ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ 6, ∀ x : Assembly.Potentials.E2,
    ‖iteratedFDeriv ℝ k Curv.greenR1 x‖ ≤ C ∧ ‖iteratedFDeriv ℝ k BulkTorsion.Ssum x‖ ≤ C := PotAux1.greenR1_Ssum_six_aux

/-- The potential `h_F` along the frame-normalised chart of the base plane of `Fm`, with the monopole singularity of the
own family removed: `h_F(Ψ̂ξ) + 2g_s/|X|` if `F = Fm` (smooth across `X = 0`: `hσ_eq_reg_all`, `arrayPot_regular`; at
`X = 0` the junk value `2g_s/0 = 0` and Lean's value of `hσ` on the plane agree with the limit),
`h_F(Ψ̂ξ)` otherwise. -/
noncomputable def hRegChart (P : Params) (Fm F : Fam) (n₀ : E3) (ξ : NX) : ℝ :=
  EinsteinSmallDiameter.Approx.hF P F (toE6.symm (psiHat P Fm n₀ ξ)) + (if F = Fm then 2 * P.gs / ‖ξ.2‖ else 0)

/-- **P2 (own family P2a / other families P2b).** Chart jets of the
potentials near the plane (the potentials lemma, (ii),(iii)): on `{|u| ≤ L_T, |X| ≤ 9L_T/32}`, `|h_reg| ≤ Cε log(1/ε)` and
`‖D^k h_reg‖ ≤ C ε L_T^{−k}` for `1 ≤ k ≤ 6` (sharp, no logarithm), uniformly in `P, Fm, F, n₀`.
Plan: own family `F = Fm`: function of `X` only, `= h̄^r(X_base/(2L₂)) + ε(R(X/L_T) − 2γ)` with `R = arrayPot + 2/|·|`
(`hσ_eq_reg_all`; `arrayPot_regular` order 6; `Hb` jets `2ε(2L₂)^{−k}(C + C log(L₂/2L_T))` by `greenR1_Ssum_six`, and
`δ^k log(1/δ) ≤ 1` for `δ = L_T/L₂`). Other families: `h_F = Φ(Θ)` with `Θ` the family coordinates (as in `otherCoef_jets`),
`frame_ode_jets` for `Θ∘Ψ̂`, `array_unit_six`, `greenR1_Ssum_six`, cut-off jets, Faà di Bruno. -/
theorem hRegChart_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam) (n₀ : E3),
    ContDiffOn ℝ ∞ (hRegChart P Fm F n₀) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      |hRegChart P Fm F n₀ ξ| ≤ C * Scales.ε P * Real.log (1 / Scales.ε P) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 6 → ‖iteratedFDeriv ℝ k (hRegChart P Fm F n₀) ξ‖ ≤ C * Scales.ε P * P.LT ^ (-(k : ℤ)) :=
  PotAux2a.hRegChart_jets_split PotAux2b.hRegOther

end GaugeExtX
end Approx
end EinsteinSmallDiameter
