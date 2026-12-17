import EinsteinSmallDiameter.Approx.Gauge8ExtDefs
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux1f
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesCoefAux2b

/-!
# Shared jets layer: jets of the frame components of `G_loc − ω` along the chart

`frameCoef = (F₀ − ω)-part + own-family part + Σ other families` (unfold `GlocP`: the `if F = p.F` sum over `S4`,
`(basePlane Fm).F = Fm`). The composite `ξ ↦ coef(Ψ̂ ξ)` is a function on the frame-normalised chart; its Euclidean jets
are bounded by `C m̃ L_T^{−k}`, `k ≤ 5`, on `{|u| ≤ L_T, |X| ≤ 9L_T/32}` (proof of the radial gauge lemma: `|∇^kG_ext| ≤ Cm̃L_T^{−k}`).
Common hypotheses: `L₂ = L₃`, `g_s = 5m̃L_T²/π` (`FamilyScales`); no smallness of `ε` is needed
(`ε log(L₂/L_T) = (5/2π)δ²log(1/δ)`, `δ = L_T/L₂ ≤ 1/4`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM

/-- `(F₀ − ω)(E_i, E_j)` at `z`. -/
noncomputable def baseCoef (P : Params) (a b : ℝ) (i j : Fin 6) (z : E6) : ℝ :=
  (F0 P (toE6.symm z) - omegaAB P a b) ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

/-- The own-family term `ψ_{Fm}^*(R̄₀ − S_{g,0})` of `G_loc` (no monopole singularity) on `(E_i, E_j)` at `z`. -/
noncomputable def ownCoef (P : Params) (Fm : Fam) (i j : Fin 6) (z : E6) : ℝ :=
  pullC (CD.psiE Fm) (fun v ↦ Rb0 P v - Sg0S P (BulkTorsion.basePlane Fm) v) z
    ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

/-- The term `ψ_F^*G_σ` of another family `F` on `(E_i, E_j)` at `z`. -/
noncomputable def otherCoef (P : Params) (F : Fam) (i j : Fin 6) (z : E6) : ℝ :=
  pullC (CD.psiE F) (fun v ↦ Gsigma P (toE6.symm v)) z ![BulkTorsion.Xf P i z, BulkTorsion.Xf P j z]

/-- **JC0.** `F₀` and `ω` have constant frame components (`F₀ = m̃(5e¹⁶ − 3e²⁴ + 3e³⁵)`, `dy²∧dy⁴ = e²∧e⁴/L₂²`:
`BulkTorsion.eLin_eq_proj`, `F0_frame_comps`), so the composite is constant: jets vanish for `k ≥ 1`, and the value is
`≤ 11m̃ + 13m̃` (`F0_frame_comps`, `omega_part_bound`). -/
theorem baseCoef_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
    ContDiff ℝ ∞ (fun ξ ↦ baseCoef P a b i j (psiHat P Fm n₀ ξ)) ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖iteratedFDeriv ℝ k (fun ξ ↦ baseCoef P a b i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
      C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  exact CoefAux1.baseC_jets_aux

/-- **JC1 (scaling of two FIXED functions).** The own-family coefficient along the chart depends on `X = ξ.2`
only and is built from `∂hreg(X) = (ε/L_T)·(∂R)(X/L_T)` with the fixed `R = arrayPot + 2/|·|` (`arrayPot_regular`: `C⁶` on
the unit ball; `|X/L_T| ≤ 3/8`), from `E h̄^r = (2ε/(2L₂))·∂g(X_base/(2L₂))` with the fixed regular part `g` of the unit Green
function (`exists_green_unit`, `k ≤ 6`, ball `1/2`; `greenR1 = g` on `B(0,1/8)`), and from `2m̃h̄^r κ` (constant frame
components of `κ`; `|h̄^r| ≤ Cε(1 + log(L₂/L_T)) ≤ C`). Plan: first the identity
`ownCoef P Fm i j (Ψ̂ξ) = φ_ij(ξ.2)` (`pullC_frame_eval`, `own_smooth_comps`'s computation in `GlocBound1`, `Xarr` of the
chart point is `X`), then chain rule with the linear maps `X ↦ X/L_T`, `X ↦ X_base/(2L₂)`; `ε/L_T = 5m̃/π`,
`ε/L₂ ≤ ε/L_T`. -/
theorem ownCoef_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
    ContDiffOn ℝ ∞ (fun ξ ↦ ownCoef P Fm i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ ownCoef P Fm i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  exact CoefAux1e.ownC_jets

/-- **JC2.** The coefficient of another family `F ≠ Fm` along the chart.
Its planes are at distance `≥ 15L_T/32` from the chart region (`tubes_disjointW`). Plan: (i) local formula: near each
point `otherCoef = ±(Rc(πi, πj) − ⋆_⊥dh_F(E_{πi}, E_{πj}))∘psiE F` (`beta_family_comp`), and `Rc`, `h_F` are explicit
functions `Φ(Θ)` of the family coordinates `Θ = (2L₂·x, X_b)` of one array (`Rc_local`, `gσ_eq_local`); (ii) jets of
`Θ∘Ψ̂`: `‖D^mΘ̂‖ ≤ C L_T^{1−m}` by `frame_ode_jets` (the frame acts on `Θ` by the affine fields `wArr`, `wBase`:
`fderiv_Xarr_frame`, `fderiv_base_frame`, `fderiv_psi_Xf`; `DΨ̂ = Σ α_a ⊗ E_a`); (iii) unit-scale jets of `Φ` of order
`≤ 5` at scale `L_T` (`pot_unit_jets`); (iv) Faà di Bruno (`norm_iteratedFDerivWithin_comp_le`). -/
theorem otherCoef_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (Fm F : Fam), F ≠ Fm → ∀ (n₀ : E3) (i j : Fin 6),
    ContDiffOn ℝ ∞ (fun ξ ↦ otherCoef P F i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ otherCoef P F i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  exact CoefAux2b.otherC_jets_assembly

/-- **JC3 (assembly).** The whole frame coefficient. Plan: unfold `frameCoef`, `GlocP` (`S4` sum, `if F = Fm`,
`(basePlane Fm).F = Fm` by `rfl`), `ContinuousAlternatingMap.add_apply`/`sum_apply`/`sub_apply`; `iteratedFDeriv_add`,
`iteratedFDeriv_sum` on the open tube; constant `C₀ + C₁ + 3C₂`. -/
theorem frameCoef_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (a b : ℝ), |a| ≤ 1 / 8 → |b| ≤ 1 / 8 →
    ∀ (Fm : Fam) (n₀ : E3) (i j : Fin 6),
    ContDiffOn ℝ ∞ (fun ξ ↦ frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) {ξ : NX | ‖ξ.2‖ < 3 * P.LT / 8} ∧
    ∀ k ≤ 5, ∀ ξ : NX, ‖ξ.1‖ ≤ P.LT → ‖ξ.2‖ ≤ 9 * P.LT / 32 →
      ‖iteratedFDeriv ℝ k (fun ξ ↦ frameCoef P Fm a b i j (psiHat P Fm n₀ ξ)) ξ‖ ≤
        C * Scales.mt P * P.LT ^ (-(k : ℤ)) := by
  exact CoefAux1f.frameCoef_jets_of baseCoef_jets ownCoef_jets otherCoef_jets

end GaugeExtX
end Approx
end EinsteinSmallDiameter
