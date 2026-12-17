import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesODEAux1

/-!
# Shared jets layer: jets of coordinates transported by an affine frame action (generic)

Replaces the order-specific frame calculus (`BulkTorsion.cfb_dop_bound`, `|l| ≤ 3`; `coord_of_frame`, `k ≤ 3`) by ONE
induction. Situation: `Θ` = the transverse/base coordinates of an array of a family, composed with the chart `Ψ̂`. The frame
`E_a` of `H` acts on functions of `Θ` by affine vector fields `W_a(x) = w_a + M_a x` (`fderiv_Xarr_frame`: `E₂ = −2m̃X⁵∂_z`,
…; `fderiv_base_frame`), and `DΨ̂ = Σ_a α_a ⊗ E_a` (`chartCoframe`), so `DΘ̂(ξ) = Σ_a α_a(ξ) ⊗ W_a(Θ̂ ξ)`. Then all jets of `Θ̂`
follow from those of `α_a` (no `n₀`-dependence anywhere).
-/

open scoped ContDiff

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

/-- **JO1 (generic).** If `DΘ(ξ) = Σ_a p_a(ξ) ⊗ (w_a + M_a Θ(ξ))` on an open set `U`, with `‖w_a + M_aΘ‖ ≤ 1`,
`‖M_a‖ ≤ κ/L` and `‖D^m p_a‖ ≤ c L^{−m}` (`m ≤ k`) on `U`, then `‖D^mΘ‖ ≤ C L^{1−m}` on `U` for `1 ≤ m ≤ k + 1`,
with `C` depending on `k, c, κ` only.
Plan: induction on `m`; `D^{m}Θ = D^{m−1}(Σ_a p_a • (w_a + M_a∘Θ))` on `U` (`iteratedFDerivWithin_congr`, `U` open);
Leibniz (`norm_iteratedFDeriv_smul_le` / bilinear version with `ContinuousLinearMap.smulRight`),
`D^i(M_a∘Θ) = M_a∘D^iΘ` for `i ≥ 1` (`ContinuousLinearMap.iteratedFDeriv_comp_left`). Check of the powers:
`‖D^j p‖‖D^{m−1−j}(W∘Θ)‖ ≤ cL^{−j}·κC L^{−(m−1−j)}` (or `·1` when `m−1−j = 0`) `= O(L^{1−m})`. -/
theorem frame_ode_jets {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : ℕ) (c κ : ℝ) (hc : 0 ≤ c)
    (hκ : 0 ≤ κ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : EndDefs.NX → V) (p : Fin 6 → EndDefs.NX → (EndDefs.NX →L[ℝ] ℝ))
    (w : Fin 6 → V) (M : Fin 6 → V →L[ℝ] V) (U : Set EndDefs.NX) (L : ℝ), IsOpen U → 0 < L →
    ContDiffOn ℝ ∞ Θ U → (∀ a, ContDiffOn ℝ ∞ (p a) U) →
    (∀ ξ ∈ U, fderiv ℝ Θ ξ = ∑ a : Fin 6, (p a ξ).smulRight (w a + M a (Θ ξ))) →
    (∀ a, ∀ ξ ∈ U, ‖w a + M a (Θ ξ)‖ ≤ 1) → (∀ a, ‖M a‖ ≤ κ / L) →
    (∀ a, ∀ m ≤ k, ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m (p a) ξ‖ ≤ c * L ^ (-(m : ℤ))) →
    ∀ m : ℕ, 1 ≤ m → m ≤ k + 1 → ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m Θ ξ‖ ≤ C * L ^ (1 - (m : ℤ)) := ODEAux1.frame_ode_jets_aux k c κ hc hκ

end GaugeExtX
end Approx
end EinsteinSmallDiameter
