import EinsteinSmallDiameter.Approx.ShellReduce
import EinsteinSmallDiameter.Approx.ShellBoundsDefs

/-!
# Definitions for the split of `coverFormsT_of_shellData`

Content: the definition of the approximate solution, the splitting, the torsion theorem for the approximate solution.

Only definitions. Every lemma file `ShellBoundsLeaves*.lean` imports this file.

* `shellChi I q = χ_c(q)`: the shell cut-off `0` on `{g_s r_Y ≤ r_c}`, `1` on `{g_s r_Y ≥ 3r_c/2}` (the existing
  `cutPsi` with `a = r_c`, `b = 3r_c/2`). It reaches `1` strictly below `r₁ = 2r_c`, so that the core and bulk
  descriptions agree on the open band `3r_c/2 < r < 2r_c` used for the gluing, and `G = (1 − χ_c)Γ`,
  `E = (1 − χ_c)D` vanish on the open set `{r > 3r_c/2}`.
* `phiC S F = φ_core + d(χ_cΓ_F) + χ_cD_F`: the approximate solution on the core cover.
* `omegaOf S F = φ_core + dΓ_F + D_F` (`= ν^*φ_add` on `{g_s r_Y ≥ 3r_c/4}` by `ShellLow.split`).
* `shellG`, `shellE`: `(1 − χ_c)Γ_F`, `(1 − χ_c)D_F` (the band data of `TubeData`, on the core side).
* `ShellLow S`: the band bounds and the shell identity of `ShellData` on the LOWER band `[3r_c/4, 2r_c]`
  (instead of `[r_c, 2r_c]`); `TubeData` near `r = r_c` needs them.
* `CoreAdmB`, `BulkAdmB`: admissible charts that are smooth only on the unit ball (reference charts and lifted charts
  are not defined on all of `ℝ⁷`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- The shell cut-off `χ_c = cutPsi(r_c, 3r_c/2)`: `0` where `g_s r_Y ≤ r_c`, `1` where `g_s r_Y ≥ 3r_c/2`, a smooth
function of `g_s r_Y` in between (`χ_c = 1 − χ(r/r_c)` with a steep transition, so that it
reaches `1` below `r₁ = 2r_c`). -/
noncomputable def shellChi (I : ConstructionInput) (q : CoreCover I.P I.AH) : ℝ :=
  cutPsi I.P I.AH (Scales.rc I.P) (3 * Scales.rc I.P / 2) q

variable {I : ConstructionInput} {K : ℝ → ℝ}

/-- `φ_C^app = φ_core + d(χ_cΓ_F) + χ_cD_F` on the core cover of the family `F` (the approximate solution, core side). -/
noncomputable def phiC (S : ShellData I K) (F : Fam) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
  fun q ↦ (atPoint (phiCore I S.φ₁ F) q +
    atPoint (k := 3) (TauCeti.mextDeriv (fun q' : CoreCover I.P I.AH ↦ shellChi I q' • S.Γ F q')) q +
    shellChi I q • atPoint (S.D F) q : Alt 3)

/-- `ω_F = φ_core + dΓ_F + D_F` on the core cover (equal to `ν_F^*φ_add` on `{g_s r_Y ≥ 3r_c/4}`, `ShellLow.split`). -/
noncomputable def omegaOf (S : ShellData I K) (F : Fam) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
  fun q ↦ (atPoint (phiCore I S.φ₁ F) q + atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q +
    atPoint (S.D F) q : Alt 3)

/-- `G_F = (1 − χ_c)Γ_F` (core side of the band datum `G` of `TubeData`). -/
noncomputable def shellG (S : ShellData I K) (F : Fam) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 2 :=
  fun q ↦ (1 - shellChi I q) • S.Γ F q

/-- `E_F = (1 − χ_c)D_F` (core side of the band datum `E` of `TubeData`). -/
noncomputable def shellE (S : ShellData I K) (F : Fam) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover I.P I.AH) ℝ 3 :=
  fun q ↦ (1 - shellChi I q) • S.D F q

/-- **The lower band of the shell data.** The bounds `Γ_small`, `dΓ_small`, `D_small` and the shell identity `split`
of `ShellData`, on the band `[3r_c/4, 2r_c]` instead of `[r_c, 2r_c]` (the splitting, the external-part lemma, the matching lemma: the
estimates hold on the whole overlap; `ShellSplit.shellData_of_pieces` has them on `[r_c/2, 2r_c]` for `Γ` and,
since its `D` is `ψ·(ω − φ_core − dΓ)` with `ψ = 1` on `{g_s r_Y ≥ 3r_c/4}`, on `[3r_c/4, 2r_c]` for `D`). -/
structure ShellLow (S : ShellData I K) : Prop where
  Γ_small : ∀ F, CoreChartSmall I K (3 * Scales.rc I.P / 4) (2 * Scales.rc I.P) (S.Γ F) 3 (Scales.rc I.P * S.err)
  dΓ_small : ∀ F, CoreChartSmall I K (3 * Scales.rc I.P / 4) (2 * Scales.rc I.P)
    (fun q ↦ atPoint (k := 3) (TauCeti.mextDeriv (S.Γ F)) q) 3 S.err
  D_small : ∀ F, CoreChartSmall I K (3 * Scales.rc I.P / 4) (2 * Scales.rc I.P) (S.D F) 3
    (|Scales.τ₀ I.P| * Scales.rc I.P * S.err)
  split : ∀ F (q : CoreCover I.P I.AH) (p : BulkCover I.D), 3 * Scales.rc I.P / 4 ≤ I.P.gs * I.AH.r q.1.2 →
    I.N.ν F q = Quotient.mk _ p →
    ∃ U : Set (CoreCover I.P I.AH), IsOpen U ∧ q ∈ U ∧ ∃ ℓ : CoreCover I.P I.AH → BulkCover I.D,
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U ∧ ℓ q = p ∧ (∀ q' ∈ U, I.N.ν F q' = Quotient.mk _ (ℓ q')) ∧
      ∀ q' ∈ U, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (phiAdd I)) q' = atPoint (omegaOf S F) q'

variable (I)

/-- `CoreAdm` for charts smooth only on the unit ball: `0 < s`, `Φ` smooth on `B₁`, region `[lo, hi]` and
`s ≤ max(g_s, g_s r_Y)` on `B₁`, the scaled reading of `φ_prod` with `C³` norm `≤ A`, metric `≥ A⁻¹`, positive. -/
def CoreAdmB (lo hi : ℝ) (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ) : Prop :=
  0 < s ∧ ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ (ball 0 1) ∧
    (∀ p ∈ ball (0 : E7) 1, lo ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧ I.P.gs * I.AH.r (Φ p).1.2 ≤ hi ∧
      s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) ∧
    holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
      ENNReal.ofReal A ∧
    (∀ p ∈ ball (0 : E7) 1, ∀ v : E7,
      A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) ∧
    (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p))

/-- The bulk analogue (reference structure `φ_add`, region `{lo ≤ r}`, `s ≤ r`), for charts smooth on the unit ball:
the hypotheses of `BulkChartSmall` with `ContMDiffOn` instead of `ContMDiff`. -/
def BulkAdmB (lo : ℝ) (Φ : E7 → BulkCover I.D) (s A : ℝ) : Prop :=
  0 < s ∧ ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ (ball 0 1) ∧
    (∀ p ∈ ball (0 : E7) 1, lo ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p)) ∧
      s ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Φ p))) ∧
    holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) ≤ ENNReal.ofReal A ∧
    (∀ p ∈ ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p) v‖ ^ 2) ∧
    (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiAdd I) p))

end Approx
end EinsteinSmallDiameter
