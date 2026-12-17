import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux5
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux7

/-!
# Bulk kernel clause, auxiliary 5: scales

* `abk_R_small`: `4R ≤ r_c` for all large members (`R = R₁ g_s`, `g_s = 3L_T/(2π(N+N₁))`).
* `abk_rmin_centre_ge`: `r_c + 5δ ≤ r_min(π centre)`.
* `abk_rmin_chart_centre`: `r_min(π centre) − 2|s|‖v₁₆‖ ≤ r_min(π Φ(v))` on the chart.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- **`4R ≤ r_c` for large members.** -/
theorem abk_R_small (hI : FamilyScales Is) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 4 * (Is N).P.R ≤ Scales.rc (Is N).P := by
  obtain ⟨N₁, hN₁⟩ := hI.L2_sq
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  refine ⟨48 * R₁ / Real.pi + 1, fun N hN => ?_⟩
  have hpi := Real.pi_pos
  set P := (Is N).P with hP
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h23 := hI.L2_eq_L3 N
  have hsq := hN₁ N
  have hgs := hI.gs_eq N
  have hRe := hR N
  have hn : (48 * R₁ / Real.pi + 1 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by
    refine hN.trans ?_
    push_cast
    have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _
    linarith
  set n : ℝ := ((N + N₁ : ℕ) : ℝ) with hn_def
  have hn0 : 0 < n := by
    have : 0 ≤ 48 * R₁ / Real.pi := by positivity
    linarith
  have hmt : Scales.mt P = P.LT / (2 * P.L2 * P.L2) := by
    unfold Scales.mt; rw [← h23]
  have hmt' : Scales.mt P = 3 / (10 * n * P.LT) := by
    rw [hmt]
    have : P.L2 * P.L2 = 5 / 3 * n * P.LT ^ 2 := by rw [← sq]; exact hsq
    rw [mul_assoc 2, this]
    field_simp
    ring
  have hg : P.gs = 3 * P.LT / (2 * Real.pi * n) := by
    rw [hgs, hmt']
    field_simp
    ring
  have hrc : Scales.rc P = P.LT / 8 := rfl
  rw [hrc, hRe, hg]
  have h48 : 48 * R₁ ≤ Real.pi * n := by
    have := mul_le_mul_of_nonneg_left hn hpi.le
    have e : Real.pi * (48 * R₁ / Real.pi + 1) = 48 * R₁ + Real.pi := by field_simp
    linarith
  rw [show 4 * (R₁ * (3 * P.LT / (2 * Real.pi * n))) = (6 * R₁) * P.LT / (Real.pi * n) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_right h48 hT.le]

/-- `r_c + 5δ ≤ r_min (π centre)`. -/
theorem abk_rmin_centre_ge (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) (q : E8) :
    Scales.rc I.P + 5 * B.δ ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) := by
  obtain ⟨-, hrm⟩ := abx_bulk_margin_first I c₀ B hB q
  have hcen : bulkProj I.D (bulkCentre I B q) = bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀) :=
    abx_proj_rotB I _ _
  rw [hcen]
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 (by linarith)
  nlinarith

/-- `r_min` along the chart, relative to the centre. -/
theorem abk_rmin_chart_centre (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂) (v : E7) (hv : ‖v16 v‖ ≤ 2 * c₀) :
    rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) - 2 * (|s| * ‖v16 v‖) ≤
      rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v)) := by
  have hdom := abx_hdom_gen I c₀ B hB q s v hs hv
  have hB' := hB
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB'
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
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith
  have hmt : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have : ‖w‖ ≤ 1 / 6 * r0 := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hmt0]
  have h2 := abx_rmin_along I w (bulkCentre I B q) hmt hdom zero_le_one 1 ⟨zero_le_one, le_rfl⟩
  have hch : bulkProj I.D (bulkChartUp I (bulkCentre I B q) s v) =
      bulkProj I.D (TauCeti.flowOf (hVec I w) 1 (bulkCentre I B q)) := by
    unfold bulkChartUp
    rw [abx_proj_rotB, abx_hFlow_eq]
  rw [hch]
  have : ‖w‖ = |s| * ‖v16 v‖ := by rw [hw, norm_smul, Real.norm_eq_abs]
  rw [this] at h2
  linarith

end Approx
end EinsteinSmallDiameter
