import EinsteinSmallDiameter.Approx.ShellBoundsDefs

/-!
# Band data of order 4 with a pointwise clause

`TubeData` (`ShellBoundsDefs`) controls the band corrector `G` in `C³` only, so `dG` in `C²`; the raw bulk charts
(`RawChart.c3`, `.bound`: `C³` of the `φ_app` reading) need `dG` in `C³`. And the metric half of `RawChart` needs a
threshold independent of `c₀`, i.e. a POINTWISE bound of `dG + E` (chart-free). `TubeData4` adds both; `TubeData` itself is
unchanged (its producer and consumers are untouched).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

/-- (The clause is `C³` of `dG` with bound `err`, NOT `C⁴` of `G`:
chart readings of a form are controlled only to order 3 (`ccs_of_pointRef`), and
`dG = −dχ_c∧Γ + (1−χ_c)dΓ` is `C³`-small from `Γ_small`, `dΓ_small`.)
**Band data of order 4** of a 3-form `φB` on the bulk cover (error `err`): on `{r ≥ r_c}`, `φB = φ_add − dG − E` with
`‖G‖_{C⁴} ≲ r_c·err` and `‖E‖_{C³} ≲ |τ₀|r_c·err` chart-universally (`BulkChartSmall`, scale `s ≤ r`), and POINTWISE
`|dG + E|_{g_add} ≤ Cp·err` on `{r ≥ r_c}`. Scale check: `G = (1 − χ_c)Γ`, `|∇ʲΓ| ≲ r·err·r^{−j}` for `j ≤ 4` (from four
derivatives of `φ_A − φ_C` (AH4) and `phiExt_jets`, `k ≤ 4`, by the radial homotopy formula); pointwise
`|dG| ≤ |dχ_c||Γ| + |dΓ| ≲ err`, `|E| ≲ |τ₀|r_c·err`. -/
def TubeData4 (I : ConstructionInput) (φB : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3) (err : ℝ)
    (Kt : ℝ → ℝ) (Cp : ℝ) : Prop :=
  ∃ (G : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 2) (E : TauCeti.RoughForm 𝓘(ℝ, E7) (BulkCover I.D) ℝ 3),
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ G ∧ TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ E ∧
    (∀ p : BulkCover I.D, Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
      atPoint φB p = atPoint (phiAdd I) p - atPoint (k := 3) (TauCeti.mextDeriv G) p - atPoint E p) ∧
    BulkChartSmall I Kt (Scales.rc I.P) (TauCeti.mextDeriv G) 3 err ∧
    BulkChartSmall I Kt (Scales.rc I.P) E 3 (|Scales.τ₀ I.P| * Scales.rc I.P * err) ∧
    ∀ p : BulkCover I.D, Scales.rc I.P ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D p) →
      formNorm (atPoint (phiAdd I) p) (atPoint (k := 3) (TauCeti.mextDeriv G) p + atPoint E p) ≤ Cp * err

/-- The order-4 band data of an approximate solution (read on the bulk cover). -/
def TubeBounds4 {I : ConstructionInput} {K : ℝ → ℝ} (S : ApproxSolution I (l4Inputs I) K) (Kt : ℝ → ℝ) (Cp : ℝ) :
    Prop :=
  TubeData4 I (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) S.φ) S.err Kt Cp

end Approx
end EinsteinSmallDiameter
