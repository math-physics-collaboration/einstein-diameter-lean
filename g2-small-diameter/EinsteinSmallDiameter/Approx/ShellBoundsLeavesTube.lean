import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsion
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux2
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTubeAux1

/-!
# The band data `TubeData` on the bulk side

`TubeData` asks chart-universal bounds of `G = bulkMap^*G_M`, `E = bulkMap^*E_M` (`G_M`, `E_M` glued from `0` on
`{r > 3r_c/2}` and `(1 − χ_c)Γ_F`, `(1 − χ_c)D_F` on the cores) in BULK charts admissible for `φ_add`. Lifting such a chart to
the core cover would need the admissibility transfer bulk → core, which is circular (the `C³` bound of the `φ_prod`-reading
would need the bounds being proved). Instead: `PointRef` on the bulk cover with reference charts that are lifts of the
core reference charts `refChart'` (`sblu_bulk_ref`); the isometry transfer inside `ccs_of_pointRef` then compares two
`φ_add`-readings, with no circularity.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- **Lemma (bulk reference charts on the band).** For large `N` there is `A₀` such that for every bulk point `p`
with `r_c ≤ r(p) ≤ 13r_c/8` and every scale `0 < s ≤ r(p)` there are a family `F`, a core chart `Ψc` (smooth on the unit
ball, admissible at scale `7s/8` with constant `A₀` in the region `[7r_c/8, 2r_c]`) and a bulk chart `ΨB` (smooth on the
ball, `ΨB 0 = p`, invertible differential at `0`) with `bulkMap ∘ ΨB = coreMap F ∘ Ψc` on the ball.
Proof plan: `ν_surj` gives `F`, `q` with `ν_F(q) = [p]`, `g_s r_Y(q) = r(p)` (`ν_radius`); `Ψc` := the reference chart
`refChart' q.1 (7s/8)` (end branch `endChartU`; `refChart'_props`, `endChartU_props`: its ball lies in
`{7|x₀|/8 ≤ |x| ≤ 9|x₀|/8}`, i.e. `g_s r_Y ∈ [7r(p)/8, 9r(p)/8] ⊆ [7r_c/8, 117r_c/64]`, inside the core cover; the scale
`7s/8 ≤ 7r(p)/8 ≤ g_s r_Y` on the ball), co-restricted to `CoreCover` on the ball; `ΨB` := `sblt_lift_chart` with
`p₀ = p`; invertibility: near `0`, `ΨB = ℓ ∘ Ψc` with `ℓ` a local lift of `ν_F` (local diffeomorphism). -/
theorem sblu_bulk_ref {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (A₀ N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ (p : BulkCover (Is N).D) (s : ℝ),
      Scales.rc (Is N).P ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) ≤ 13 * Scales.rc (Is N).P / 8 →
      0 < s → s ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      ∃ (F : Fam) (Ψc : E7 → CoreCover (Is N).P (Is N).AH) (ΨB : E7 → BulkCover (Is N).D),
        CoreAdmB (Is N) (7 * Scales.rc (Is N).P / 8) (2 * Scales.rc (Is N).P) Ψc (7 * s / 8) A₀ ∧
        ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ΨB (ball 0 1) ∧ ΨB 0 = p ∧
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ΨB 0).IsInvertible ∧
        ∀ v ∈ ball (0 : E7) 1, bulkMap (Is N) (ΨB v) = coreMap (Is N) F (Ψc v) :=
  sbluA_bulk_ref hI hY

/-- **Lemma (`ccs_of_pointRef` on the bulk cover).** Under the hypotheses of `sblu_tube_pointRef`, the band
bounds of `TubeData`: `BulkChartSmall K_t r_c (bulkMap^*G_M) 3 (r_c·err)` and
`BulkChartSmall K_t r_c (bulkMap^*E_M) 3 (|τ₀|r_c·err)`.
Proof plan: as `ShellReduce.ccs_const`/`ccs_of_ref`, with `X = BulkCover`, `φr = φ_add`, `PointRef` from
`sblu_tube_pointRef`, `ccs_of_pointRef A (A₀ A) k 3`. -/
theorem sblu_tubeData_bounds {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (hY : ∀ N, (Is N).AH = (Is 0).AH) (K : ℝ → ℝ) (C : ℝ) (hC : 1 ≤ C) :
    ∃ (Kt : ℝ → ℝ) (N₀ : ℝ), (∀ A, 0 ≤ Kt A) ∧ ∀ N : ℕ, N₀ ≤ N → ∀ S : ShellData (Is N) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) → ShellLow S →
      ∀ (GM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 2)
        (EM : TauCeti.RoughForm 𝓘(ℝ, E7) (Is N).sevenManifold.M ℝ 3),
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ GM → TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ EM →
      (∀ p : BulkCover (Is N).D, 3 * Scales.rc (Is N).P / 2 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
          (bulkProj (Is N).D p) →
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) p = 0 ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) p = 0) →
      (∀ F q, atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) GM) q = atPoint (shellG S F) q ∧
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap (Is N) F) EM) q = atPoint (shellE S F) q) →
      BulkChartSmall (Is N) Kt (Scales.rc (Is N).P) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) GM) 3
          (Scales.rc (Is N).P * S.err) ∧
        BulkChartSmall (Is N) Kt (Scales.rc (Is N).P) (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap (Is N)) EM) 3
          (|Scales.τ₀ (Is N).P| * Scales.rc (Is N).P * S.err) :=
  sblu_tubeData_bounds' hI hF hY K C hC

end Approx
end EinsteinSmallDiameter
