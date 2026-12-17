import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux4

/-!
# Bulk atlas, flow auxiliary 5: `r_min` along the chart

`r_c ≤ r_min (π Φ p)` on the chart ball (cover clause of `CoverClause3`; also the hypothesis `L_T/64 ≤ r_min` of the curvature
bounds): the margin of `BulkPieceOK` and `abx_rmin_along`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **`r_c ≤ r_min` along the chart.** For `|s| ≤ (5/4) s₂`, `‖v16 v‖ ≤ 2c₀`:
`r_c + 5δ ≤ r_min (π (bulkChartUp (bulkCentre B q) s v))`. -/
theorem abx_rmin_chart (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂) (v : E7) (hv : ‖v16 v‖ ≤ 2 * c₀) :
    Scales.rc I.P + 5 * B.δ ≤
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v)) := by
  have hdom := abx_hdom_gen I c₀ B hB q s v hs hv
  have hB' := hB
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB'
  obtain ⟨-, hrm⟩ := abx_bulk_margin_first I c₀ B hB q
  set w := s • v16 v with hw
  set r0 := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) with hr0
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 (by linarith)
  have hwn : ‖w‖ ≤ 5 / 2 * (c₀ * B.s₂) := by
    rw [hw, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖v16 v‖ ≤ (5 / 4 * B.s₂) * (2 * c₀) :=
          mul_le_mul hs hv (norm_nonneg _) (by linarith)
      _ = 5 / 2 * (c₀ * B.s₂) := by ring
  have hmt0 := abx_mt_nonneg I.P
  have hmr : Scales.mt I.P * r0 ≤ 9 / 32 := rml_mt_rmin_le I.P _
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith [hB.2.1]
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 1 / 6 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have h2 := abx_rmin_along I w (bulkCentre I B q) hmt hdom zero_le_one 1 ⟨zero_le_one, le_rfl⟩
  have hcen : bulkProj I.D (bulkCentre I B q) = bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀) :=
    abx_proj_rotB I _ _
  have hch : bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v) =
      bulkProj I.D (TauCeti.flowOf (hVec I w) 1 (bulkCentre I B q)) := by
    unfold bulkChartUp
    rw [abx_proj_rotB, abx_hFlow_eq]
  rw [hch]
  rw [hcen] at h2
  nlinarith [hB.2.1]

end Approx
end EinsteinSmallDiameter
