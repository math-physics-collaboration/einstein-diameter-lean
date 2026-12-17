import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs
import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesBaseAux3

/-!
# `phiExt_d_jets`, lemma Bb: the base residual `(F₀ − ω) − dθ̂_lin`

Helpers in `ExtGammaDJetLeavesBaseAux*.lean`.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- **Bb (explicit polynomials).** `|∇^k Rb| ≤ C m̃ ε L_T^{-k}`, `k ≤ 3`, on the chart region.
Content: in the `cfE` frame `dθ̂_lin = m̃[5e⁰⁵ + 3e³¹ − 3e⁴² + 10m̃X¹e¹⁰ + 10m̃X⁰e²⁰ + 10m̃X²e¹² − 10m̃X⁰e⁵⁴
+ 20m̃²X⁰X¹e¹⁴ + 20m̃²(X⁰)²e²⁴]` (0-based, `e^{ab} = cfE_a∧cfE_b`; from `ExtJet.thetaFramed_eq`/`thetaHat`, `lamHat`:
`λ̂⁰ = cfE₀ + 2m̃X⁰cfE₄`, `dcfE₀ = −2m̃(cfE₁₂ + cfE₃₄)`, `dX² = cfE₅ − 2m̃(X¹cfE₁ + X⁰cfE₂)`); its leading part is
`F0s = m̃(5e⁰⁵ − 3e¹³ + 3e²⁴)`, which is `Φ_F`-invariant (`s_is_j F0s(πi,πj) = F0s(i,j)` for the tables `psiPerm`,
`psiSign`), and `baseCoef P a b i j z = F0s(i,j) − ω(E_i,E_j)` is constant (`CoefAux1.baseC_jets_aux`'s computation).
So `Rb = −form2(ω + G_A^{(2)})`, `|ω-components| ≤ 4π max(|a|,|b|) g_s/L₂² ≤ π m̃ ε` (`g_s/L₂² = 2εm̃` from `L₂ = L₃`, `hgs`),
`G_A^{(2)}`-components `≤ 30 m̃²|X| ≤ 9 m̃² L_T`, `m̃L_T = πε/5` (`ExtJet.mt_LT_eq`); jets by `ExtJet.JB` (`affine`, `bil`)
with `chartCoframe_jets`.
Smoothness: `Rb` is a polynomial in `ξ`. -/
theorem Rb_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : E3), JetB P 3 (Rb P Fm a b n₀) (C * Scales.mt P * Scales.ε P) := by
  exact BaseAux.Rb_jets_aux

end DJet
end Approx
end EinsteinSmallDiameter
