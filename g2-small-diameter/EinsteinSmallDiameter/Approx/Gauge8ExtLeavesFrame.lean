import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrameAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrameAux3

/-!
# Shared jets layer: forms pulled back to the frame-normalised chart

The chart `Ψ̂ = chartF ∘ nxPt n₀` pulls the left-invariant coframe `e^a` of `H` back to explicit linear forms
`α_a = chartCoframe P Fm n₀ a` with polynomial coefficients of degree `≤ 1` in `ξ = (u, X)` that do NOT depend on `n₀`
(left invariance; product-frame lemma: `e¹ = λ¹ − 2m̃X⁴dX⁵`, …). Every pulled-back form is then
`Σ (frame components ∘ Ψ̂) · (wedges of α_a)`, and its jets come from scalar jets by one generic Leibniz lemma.
Consumers: `gaugeG_jets` (this development), `phiExt_jets` / `phiExt_d_jets` (helpers in `Gauge8ExtLeavesFrameAux*.lean`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs

/-- **JF1 (frame expansion).** In the frame-normalised chart, `G_ext = ½ Σ_{i,j} (G_loc − ω)(E_i, E_j)∘Ψ̂ ·
α_i ∧ α_j`. Plan: `nxFramed G ξ = (G_loc − ω)(Ψ̂ ξ) ∘ DΨ̂(ξ)` because `D(nxPt) = nxFrameL` (affine map) and the chain
rule; every `s ∈ E6` is `Σ_a e^a(s) E_a` (`Curv.eLin_frameVec`: dual bases); antisymmetry of the frame components gives
the factor `½`; `wedgeNX` evaluated as in `Curv.wedge2_apply`. True for every `ξ` (no region). -/
theorem nxFramed_gaugeG_expand (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) :
    nxFramed P n₀ (gaugeG P Fm a b) ξ =
      ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) •
        wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
  exact JFAux.nxFramed_gaugeG_expand_aux P Fm a b n₀ ξ

/-- **JF2 (the same for any pulled-back 1-form of the coframe).** `nxFramed (nxPullB e^a)`
is the 1-form `α_a`. Plan: unfold `nxPullB`, `nxFramed`, `baseE`; `chartFE = npd6C` (same body); chain rule for `nxPt`. -/
theorem nxFramed_nxPullB_baseE (P : Params) (Fm : Fam) (n₀ : E3) (i : Fin 6) (ξ : NX) :
    nxFramed P n₀ (nxPullB P Fm (baseE P i)) ξ =
      ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (chartCoframe P Fm n₀ i ξ) := by
  exact JFAux.nxFramed_nxPullB_baseE_aux P Fm n₀ i ξ

/-- **JF3 (the product-frame lemma in frame-normalised coordinates).** The pulled-back coframe is smooth and has jets
`‖D^k α_i‖ ≤ C L_T^{−k}` (`k ≤ 7`) on `{|u| ≤ 2L_T, |X| ≤ 3L_T/8}`, uniformly in `P, Fm, n₀`.
Plan: `Ψ̂(u, X) = chartF(n₀·Λ⁻¹u, X)`; for `Fm = F0` the chart is `ι(n, X) = prodChart(n, X/L)` and `ι(n₀·m, X)` is the left
translate of `ι(m, X)` by `ι(n₀, 0)` (check with the formulas of `prodChart`/`nPoint`), so `α_i(ξ)` is `e^i(ι(Λ⁻¹u, X))∘Dι∘Λ⁻¹`
(left invariance of `eLin`, independent of `n₀`); explicit formulas `BulkTorsion.iota_eLin` (`GlocBound3`):
`λ¹ = du¹ − (L_T/(L₂L₃))u²du³`, `λ²`, `λ³`, `dX`, `−2m̃X dX` terms. Coefficients are affine in `ξ` with value `≤ 2` and
gradient `≤ max(L_T/(L₂L₃), 2m̃) ≤ 1/(16L_T)` (`L₂, L₃ ≥ 4L_T`, `m̃L_T ≤ 1/32`), second derivatives `0`. Other `Fm`:
`psiE` permutes the frame with signs (`BulkTorsion.fderiv_psi_Xf`). -/
theorem chartCoframe_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm : Fam) (n₀ : E3) (i : Fin 6),
    ContDiff ℝ ∞ (chartCoframe P Fm n₀ i) ∧
    ∀ k ≤ 7, ∀ ξ : NX, ‖ξ.1‖ ≤ 2 * P.LT → ‖ξ.2‖ ≤ 3 * P.LT / 8 →
      ‖iteratedFDeriv ℝ k (chartCoframe P Fm n₀ i) ξ‖ ≤ C * P.LT ^ (-(k : ℤ)) := by
  exact JFAux.chartCoframe_jets_aux

/-- **JF4 (generic Leibniz for the expansion).** If on an open set `U ∋ ξ` the scalar
coefficients `c i j` and the linear forms `α i` are smooth with `‖D^m c‖ ≤ B L^{−m}`, `‖D^m α‖ ≤ A L^{−m}` (`m ≤ k`) at
`ξ`, then `‖D^k(Σ c_{ij} • α_i∧α_j)(ξ)‖ ≤ C_k B A² L^{−k}`. Plan: `wedgeNX` is a continuous bilinear map (norm `≤ 2`);
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` twice, `norm_iteratedFDeriv_smul_le`, `Finset.sum`;
`C_k = 36·2·4^k` works. -/
theorem jets_wedge_sum (k : ℕ) : ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ (c : Fin 6 → Fin 6 → NX → ℝ) (α : Fin 6 → NX → (NX →L[ℝ] ℝ))
    (U : Set NX) (ξ : NX) (A B L : ℝ), IsOpen U → ξ ∈ U → 0 < L → 0 ≤ A → 0 ≤ B →
    (∀ i j, ContDiffOn ℝ ∞ (c i j) U) → (∀ i, ContDiffOn ℝ ∞ (α i) U) →
    (∀ i j, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (c i j) ξ‖ ≤ B * L ^ (-(m : ℤ))) →
    (∀ i, ∀ m ≤ k, ‖iteratedFDeriv ℝ m (α i) ξ‖ ≤ A * L ^ (-(m : ℤ))) →
    ‖iteratedFDeriv ℝ k (fun η ↦ ∑ i : Fin 6, ∑ j : Fin 6, c i j η • wedgeNX (α i η) (α j η)) ξ‖ ≤
      Ck * B * A ^ 2 * L ^ (-(k : ℤ)) := by
  exact ⟨72 * 4 ^ k, by positivity, fun c α U ξ A B L hU hξ hL hA hB hc hα hcb hαb =>
    JFAux.jets_wedge_sum_aux k c α U ξ A B L hU hξ hL hA hB hc hα hcb hαb⟩

end GaugeExtX
end Approx
end EinsteinSmallDiameter
