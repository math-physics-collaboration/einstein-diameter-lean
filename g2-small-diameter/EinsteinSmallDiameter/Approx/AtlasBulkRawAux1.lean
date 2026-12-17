import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux7

/-!
# Bulk raw chart, auxiliary 1: the globally smooth chart `Φ₂`

`bulkChartUp c ρ` is smooth only where the flow of `hVec (ρ • v16 v)` through the centre exists up to time `1`
(`abx_hdom_gen`: `‖v16 v‖ ≤ 2c₀`). `BulkChartSmall` needs a GLOBALLY smooth chart, so we use
`Φ₂ v = bulkChartUp c ρ (sqBall (2c₀) v)`: the identity on `B(0, 2c₀)` and with values in `‖·‖ ≤ 3c₀`. The margin of
`BulkPieceOK` (`r_c + 8(δ + 2c₀s₂) ≤ r_min p₀`) suffices for time `1` at radius `3c₀`
(`‖w‖ ≤ (15/4) c₀ s₂`, `r₀ ≥ 16 c₀ s₂`); it would NOT suffice for time `3` at that radius (not needed here: the
θ̃-reading is only read on `B(0,2c₀)`, where `abx_hdom_tau` applies).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Flow domain at radius `3c₀`: for `|s| ≤ (5/4) s₂`, `‖v16 v‖ ≤ 3c₀`, the flow of `hVec (s • v16 v)` through
`bulkCentre B q` exists up to time `1`. -/
theorem abr_hdom_wide (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (v : E7) (hs : |s| ≤ 5 / 4 * B.s₂) (hv : ‖v16 v‖ ≤ 3 * c₀) :
    ((1 : ℝ), bulkCentre I B q) ∈ TauCeti.flowDomain (hVec I (s • v16 v)) := by
  have hB' := hB
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB'
  obtain ⟨-, hrm⟩ := abx_bulk_margin_first I c₀ B hB q
  set w := s • v16 v with hw
  set r0 := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) with hr0
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 (by linarith)
  have hwn : ‖w‖ ≤ 15 / 4 * (c₀ * B.s₂) := by
    rw [hw, norm_smul, Real.norm_eq_abs]
    calc |s| * ‖v16 v‖ ≤ (5 / 4 * B.s₂) * (3 * c₀) :=
          mul_le_mul hs hv (norm_nonneg _) (by linarith)
      _ = 15 / 4 * (c₀ * B.s₂) := by ring
  have hmt0 := abx_mt_nonneg I.P
  have hrc := abx_R_lt_rc I.P
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have hmr : Scales.mt I.P * r0 ≤ 9 / 32 := rml_mt_rmin_le I.P _
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith [hB.2.1]
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 1 / 4 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have hcen : bulkProj I.D (bulkCentre I B q) = bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀) :=
    abx_proj_rotB I _ _
  have hm : I.P.R + 2 * ‖w‖ < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) := by
    rw [hcen]
    nlinarith [hB.2.1]
  exact abx_flowDomain I w _ hm hmt

/-- `‖sqBall r v‖ ≤ 3/2 · r` (library) and the squash of radius `2c₀` has `‖v16 ·‖ ≤ 3c₀`. -/
theorem abr_sq_v16 {c₀ : ℝ} (hc : 0 < c₀) (v : E7) : ‖v16 (sqBall (2 * c₀) v)‖ ≤ 3 * c₀ := by
  refine (abx_v16_norm _).trans ((acpt_sqBall_norm_le (by positivity) v).trans (by linarith))

/-- **The globally smooth chart** `Φ₂ v = bulkChartUp c s (sqBall (2c₀) v)`. -/
noncomputable def abrPhi2 (I : ConstructionInput) (c₀ : ℝ) (p₀ : BulkCover I.D) (s : ℝ) : E7 → BulkCover I.D :=
  fun v => bulkChartUp I p₀ s (sqBall (2 * c₀) v)

/-- `Φ₂` is smooth on all of `E7` (for `|s| ≤ (5/4) s₂`, centre `bulkCentre B q`). -/
theorem abr_phi2_smooth (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (abrPhi2 I c₀ (bulkCentre I B q) s) := by
  have hsq : ContDiff ℝ ∞ (fun v : E7 => sqBall (2 * c₀) v) := acpt_sqBall_contDiff _
  intro v
  exact abx_chart_smoothAt I _ s (w := fun v => sqBall (2 * c₀) v) hsq
    (abr_hdom_wide I c₀ B hB q s _ hs (abr_sq_v16 hB.1 v))

/-- On `B(0,2c₀)` (indeed on `closedBall`) `Φ₂` is the raw chart. -/
theorem abr_phi2_eq (I : ConstructionInput) (c₀ : ℝ) (p₀ : BulkCover I.D) (s : ℝ) {v : E7}
    (hc2 : 0 < 2 * c₀) (hv : ‖v‖ ≤ 2 * c₀) : abrPhi2 I c₀ p₀ s v = bulkChartUp I p₀ s v := by
  have hc : 0 < 2 * c₀ := hc2
  unfold abrPhi2
  rw [acpt_sqBall_eq hc hv]

end Approx
end EinsteinSmallDiameter
