import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux1
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCutAux12

/-!
# The shell cut-off `χ_c` and the radius in admissible charts

Content: the cut-off of the approximate solution (`|∇^jχ_c| ≤ C_j r_c^{−j}`), (Y4) (`r_Y` on the end).

* elementary facts on `shellChi` (smooth, invariant, `0`/`1` regions, values in `[0,1]`);
* `sblc_rY_chart` (the only lemma depending on the Atiyah–Hitchin package, hence `hY`): in an admissible chart at scale
  `s`, at points with `g_s r_Y ≥ r_c/2`, the derivatives of order `1..4` of `g_s r_Y ∘ Φ` are `≤ K_r(A)·s`;
* `sblc_chi_chart`: the derivatives of order `1..4` of `χ_c ∘ Φ` are `≤ K_χ(A)·s/r_c` (from `sblc_rY_chart`);
* `sblc_margin`: a chart point with `g_s r_Y ≥ r_c` has a ball of radius `c(A)` (in chart coordinates) on which
  `g_s r_Y ≥ 7r_c/8` (from `sblc_rY_chart`, mean value inequality).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable (I : ConstructionInput)

/-- `χ_c` is smooth on the core cover when `g_s R₁ < r_c` (true for every input: `g_sR₁ < R < L_T/16 < r_c`;
from `cutPsi_smooth`). -/
theorem sblc_chi_smooth (h : I.P.gs * I.AH.R₁ < Scales.rc I.P) :
    ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) ∞ (shellChi I) := by
  have hrc := sr_rc_pos I
  exact cutPsi_smooth I.P I.AH (by linarith) h

/-- `g_s R₁ < r_c` for every input (`g_sR₁ < R`, `16R < L_T = 8r_c`). -/
theorem sblc_gsR1_lt : I.P.gs * I.AH.R₁ < Scales.rc I.P := by
  have hR1 : I.P.gs * I.AH.R₁ < I.P.R := I.hR
  have hRrc : I.P.R < Scales.rc I.P / 2 := by
    have := I.P.R_lt_LT; unfold Scales.rc; linarith
  have hrc := sr_rc_pos I
  linarith

/-- `χ_c = 0` on `{g_s r_Y ≤ r_c}` (from `cutPsi_zero`). -/
theorem sblc_chi_zero {q : CoreCover I.P I.AH} (h : I.P.gs * I.AH.r q.1.2 ≤ Scales.rc I.P) : shellChi I q = 0 := by
  have hrc := sr_rc_pos I
  exact cutPsi_zero (by linarith) h

/-- **Lemma.** `χ_c = 1` on `{g_s r_Y ≥ 3r_c/2}` (`cutPsi_one`). -/
theorem sblc_chi_one {q : CoreCover I.P I.AH} (h : 3 * Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r q.1.2) :
    shellChi I q = 1 :=
  sblcx_chi_one I h

/-- **Lemma.** `0 ≤ χ_c ≤ 1` (`Real.smoothTransition` takes values in `[0,1]`). -/
theorem sblc_chi_mem (q : CoreCover I.P I.AH) : 0 ≤ shellChi I q ∧ shellChi I q ≤ 1 :=
  sblcx_chi_mem I q

/-- **Lemma.** `χ_c` is `coreGroup`-invariant (`r_Y ∘ rot = r_Y`, `AtiyahHitchinData.r_rot`, `coe_smul_coreCover`). -/
theorem sblc_chi_inv (g : coreGroup) (q : CoreCover I.P I.AH) : shellChi I (g • q) = shellChi I q :=
  sblcx_chi_inv I g q

/-- **Lemma (the radius in admissible charts; depends on the package, hence `hY`).** For large `N`, in a chart
with the admissibility bounds of `CoreAdmB` (constant `A`, scale `s`, any region of the core cover), at every point `p`
of the unit ball with `g_s r_Y(Φ p) ≥ r_c/2`, `‖D^m(g_s r_Y ∘ Φ)(p)‖ ≤ K_r(A)·s` for `1 ≤ m ≤ 4`.
Proof plan: `PointRef` of the 1-form `d(g_s r_Y)` (extended to `ℝ³ × Y`, `pointRef_of_chart_ext`) in the reference charts
`refChart'` (end branch `endChartU` since `r_Y ≥ 1/(16ε) > 2R₁`): there `g_s r_Y = g_s|z|²` (`r_endMap`) with
`z = ghZ(x₀ + κw, ψ₀ + κw⁰)`, `κ = s/(8g_s)`, so the scaled reading `s⁻¹ Ψ^*d(g_s r_Y)` has `C³` norm `≤ C` uniformly
(`|∂^i(g_s|x|)| ≤ C g_s|x|^{1−i}`, `κ/|x| ≤ 1/8`); `ccs_of_pointRef` with `k = 1`, `j = 3` gives
`‖s⁻¹ D(g_s r_Y ∘ Φ)‖_{C³} ≤ K(A)`. Scale check: at `g_s r_Y ≈ r_c`, `|d(g_s r_Y)|_{g_prod} ≈ 1` and a chart of scale `s` has
`|DΦ|_{g_prod} ≲ s`. -/
theorem sblc_rY_chart {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (Kr : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kr A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A → ∀ p ∈ ball (0 : E7) 1,
      Scales.rc (Is N).P / 2 ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 → ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun v ↦ (Is N).P.gs * (Is N).AH.r (Φ v).1.2) p‖ ≤ Kr A * s :=
  SblcAux.sblcx_rY_chart hI hY

/-- **Lemma (Faà di Bruno).** For large `N`, in a chart as in `sblc_rY_chart`, at every point of the unit ball,
`|χ_c ∘ Φ| ≤ 1` and `‖D^m(χ_c ∘ Φ)‖ ≤ K_χ(A)·s/r_c` for `1 ≤ m ≤ 4`.
Proof plan: where `g_s r_Y(Φ p) < r_c`, `χ_c ∘ Φ` vanishes near `p` (`sblc_chi_zero`, continuity), so the derivatives
vanish; otherwise `χ_c = h(g_s r_Y)` with `h(t) = 1 − cutoff(1 + 2(t − r_c)/r_c)`, `|h^{(i)}| ≤ C_i r_c^{−i}`, and Faà di
Bruno with `sblc_rY_chart` gives `≤ C Σ_i r_c^{−i}(K_r s)^i`; `s ≤ max(g_s, g_s r_Y) ≤ 2r_c` (region), so this is
`≤ K_χ s/r_c`. -/
theorem sblc_chi_chart {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (Kχ : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kχ A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A → ∀ p ∈ ball (0 : E7) 1,
      ‖shellChi (Is N) (Φ p)‖ ≤ 1 ∧ ∀ m : ℕ, 1 ≤ m → m ≤ 4 →
        ‖iteratedFDeriv ℝ m (fun v ↦ shellChi (Is N) (Φ v)) p‖ ≤ Kχ A * (s / Scales.rc (Is N).P) :=
  SblcAux.sblcx_chi_chart hI hY

/-- **Lemma (radial margin).** For large `N`, in a chart as in `sblc_rY_chart`, a point `p` of the unit ball
with `g_s r_Y(Φ p) ≥ r_c` has `g_s r_Y(Φ p') ≥ 7r_c/8` for every `p'` of the unit ball with `‖p' − p‖ < c(A)`.
Proof plan: along the segment `[p, p']` (inside the convex ball) `g_s r_Y ∘ Φ` has derivative `≤ K_r(A)s ≤ 2K_r(A)r_c`
as long as it stays `≥ r_c/2` (`sblc_rY_chart`, `m = 1`); first-exit argument: with `c(A) = 1/(16(K_r(A) + 1))` it drops by
less than `r_c/8`. -/
theorem sblc_margin {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (c : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 < c A) ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ (Φ : E7 → CoreCover (Is N).P (Is N).AH) (s A : ℝ),
      CoreAdmB (Is N) 0 (2 * Scales.rc (Is N).P) Φ s A → ∀ p ∈ ball (0 : E7) 1,
      Scales.rc (Is N).P ≤ (Is N).P.gs * (Is N).AH.r (Φ p).1.2 → ∀ p' ∈ ball (0 : E7) 1, ‖p' - p‖ < c A →
      7 * Scales.rc (Is N).P / 8 ≤ (Is N).P.gs * (Is N).AH.r (Φ p').1.2 :=
  SblcAux.sblcx_margin hI hY

end Approx
end EinsteinSmallDiameter
