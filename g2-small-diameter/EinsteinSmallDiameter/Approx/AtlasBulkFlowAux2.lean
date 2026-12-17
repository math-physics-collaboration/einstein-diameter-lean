import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux1

/-!
# Bulk atlas, flow auxiliary 2: flow domain of the chart maps

`hdom` of `abx_chartUp_base` for every chart point used by the bulk lemmas: the squashed chart
`v ↦ bulkChartUp (bulkCentre B q) (sqIcc s₁ s₂ (q 7)) (sqBall c₀ v)` (cover and kernel clauses) and the raw chart
`v ↦ bulkChartUp (bulkCentre B q) s v` on `‖v‖ ≤ 2c₀` (raw chart), from `abx_flowDomain` and the margin of `BulkPieceOK`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Flow domain at the centre of a parameter.** For `|s| ≤ (5/4) s₂` and `‖v16 v‖ ≤ 2c₀` the horizontal flow of
`hVec (s • v16 v)` through `bulkCentre B q` exists up to time `1` (margin of `BulkPieceOK`). -/
theorem abx_hdom_gen (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (v : E7) (hs : |s| ≤ 5 / 4 * B.s₂) (hv : ‖v16 v‖ ≤ 2 * c₀) :
    ((1 : ℝ), bulkCentre I B q) ∈ TauCeti.flowDomain (hVec I (s • v16 v)) := by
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
  have hrc := abx_R_lt_rc I.P
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have hmr : Scales.mt I.P * r0 ≤ 9 / 32 := rml_mt_rmin_le I.P _
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith [hB.2.1]
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 1 / 6 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have hcen : bulkProj I.D (bulkCentre I B q) = bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀) :=
    abx_proj_rotB I _ _
  have hm : I.P.R + 2 * ‖w‖ < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) := by
    rw [hcen]
    nlinarith [hB.2.1]
  exact abx_flowDomain I w _ hm hmt

/-- `|sqIcc s₁ s₂ t| ≤ (5/4) s₂` when `0 < s₁ < s₂ ≤ 2 s₁`. -/
theorem abx_sqIcc_abs_le (B_s₁ B_s₂ : ℝ) (_h1 : 0 < B_s₁) (h12 : B_s₁ < B_s₂) (_h2 : B_s₂ ≤ 2 * B_s₁) (t : ℝ) :
    |sqIcc B_s₁ B_s₂ t| ≤ 5 / 4 * B_s₂ := by
  have hsb := acpt_sqIcc_bounds h12 t
  rw [abs_le]
  constructor <;> nlinarith [hsb.1, hsb.2]

/-- Flow domain for the squashed chart (cover and kernel clauses): all `q ∈ ℝ⁸`, all `v ∈ ℝ⁷`. -/
theorem abx_hdom_squash (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (v : E7) :
    ((1 : ℝ), bulkCentre I B q) ∈
      TauCeti.flowDomain (hVec I (sqIcc B.s₁ B.s₂ (q 7) • v16 (sqBall c₀ v))) :=
  abx_hdom_gen I c₀ B hB q _ _ (abx_sqIcc_abs_le _ _ hB.2.2.1 hB.2.2.2.1 hB.2.2.2.2.1 _)
    ((abx_v16_norm _).trans ((acpt_sqBall_norm_le hB.1 v).trans (by linarith [hB.1])))

/-- Flow domain for the raw chart (no squash) on `‖v‖ ≤ 2c₀`, any scale `s` with `|s| ≤ (5/4) s₂`
(in particular `s = q 7 ∈ [s₁, s₂]`). -/
theorem abx_hdom_raw (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂) (v : E7) (hv : ‖v‖ ≤ 2 * c₀) :
    ((1 : ℝ), bulkCentre I B q) ∈ TauCeti.flowDomain (hVec I (s • v16 v)) :=
  abx_hdom_gen I c₀ B hB q s v hs ((abx_v16_norm _).trans hv)

/-- The base of the squashed chart is the closed form `abxBase`, for all `q ∈ ℝ⁸`, `v ∈ ℝ⁷`. -/
theorem abx_chartUp_base_squash (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (v : E7) :
    toE6 (bulkProj I.D (bulkChartUp I (bulkCentre I B q) (sqIcc B.s₁ B.s₂ (q 7)) (sqBall c₀ v))) =
      abxBase I.P (sqIcc B.s₁ B.s₂ (q 7)) (toE6 (bulkProj I.D (bulkCentre I B q))) (sqBall c₀ v) :=
  abx_chartUp_base I _ _ _ (abx_hdom_squash I c₀ B hB q v)

/-- The base of the raw chart is the closed form `abxBase`, for `‖v‖ ≤ 2c₀`. -/
theorem abx_chartUp_base_raw (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂) (v : E7) (hv : ‖v‖ ≤ 2 * c₀) :
    toE6 (bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v)) =
      abxBase I.P s (toE6 (bulkProj I.D (bulkCentre I B q))) v :=
  abx_chartUp_base I _ _ _ (abx_hdom_raw I c₀ B hB q s hs v hv)

/-- On the parameter set `bulkKp` the scale is `q 7 ∈ [s₁, s₂]`, so the squash is the identity, and `|q 7| ≤ (5/4) s₂`. -/
theorem abx_kp_scale (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) {q : E8}
    (hq : q ∈ bulkKp I c₀ B) :
    sqIcc B.s₁ B.s₂ (q 7) = q 7 ∧ |q 7| ≤ 5 / 4 * B.s₂ := by
  have h := acpt_sqIcc_eq hB.2.2.2.1 hq.2.2.1
  refine ⟨h, ?_⟩
  rw [abs_of_pos (lt_of_lt_of_le hB.2.2.1 hq.2.2.1.1)]
  have := hB.2.2.1
  have := hB.2.2.2.1
  linarith [hq.2.2.1.2]

end Approx
end EinsteinSmallDiameter
