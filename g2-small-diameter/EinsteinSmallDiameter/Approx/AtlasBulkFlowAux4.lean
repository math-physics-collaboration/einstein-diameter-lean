import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux3

/-!
# Bulk atlas, flow auxiliary 4: flow domain for times `|τ| < 3`, smoothness of the chart

The fibre part's `abt_chart_theta` needs `(τ, p₀) ∈ flowDomain (hVec I (s • v16 y))` for `|τ| < 3` and `y` in the chart ball:
rescaling `(1, p) ∈ flowDomain (hVec (τ w)) → (τ, p) ∈ flowDomain (hVec w)` plus the margin of `BulkPieceOK` at three times the
chart radius (needs `m̃ s₂ ≤ 1`, true on `bulkKp` since `ρ ≤ L_b`, and `c₀ ≤ 1/75`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Rescaling of the flow domain of the horizontal field. -/
theorem abx_dom_rescale (I : ConstructionInput) (w : E6) (p : BulkCover I.D) {τ : ℝ}
    (h : ((1 : ℝ), p) ∈ TauCeti.flowDomain (hVec I (τ • w))) : (τ, p) ∈ TauCeti.flowDomain (hVec I w) := by
  by_cases hτ : τ = 0
  · subst hτ
    exact TauCeti.mem_flowDomain_zero (abx_hVec_smooth1 I w) p
  rw [TauCeti.mem_flowDomain] at h ⊢
  obtain ⟨γ, a, b, hγ, hγ0, h0, h1⟩ := h
  have hc := hγ.comp_mul τ⁻¹
  have e : τ⁻¹ • hVec I (τ • w) = hVec I w := by
    rw [abx_hVec_smul, smul_smul, inv_mul_cancel₀ hτ, one_smul]
  rw [e] at hc
  rcases lt_or_gt_of_ne hτ with hneg | hpos
  · refine ⟨fun t => γ (t * τ⁻¹), b * τ, a * τ, hc.mono ?_, by simpa using hγ0, ?_, ?_⟩
    · intro t ht
      have : a < t * τ⁻¹ ∧ t * τ⁻¹ < b := by
        constructor
        · rw [← div_eq_mul_inv, lt_div_iff_of_neg hneg]; exact ht.2
        · rw [← div_eq_mul_inv, div_lt_iff_of_neg hneg]; exact ht.1
      exact this
    · constructor <;> nlinarith [h0.1, h0.2]
    · constructor <;> nlinarith [h1.1, h1.2]
  · refine ⟨fun t => γ (t * τ⁻¹), a * τ, b * τ, hc.mono ?_, by simpa using hγ0, ?_, ?_⟩
    · intro t ht
      have : a < t * τ⁻¹ ∧ t * τ⁻¹ < b := by
        constructor
        · rw [← div_eq_mul_inv, lt_div_iff₀ hpos]; exact ht.1
        · rw [← div_eq_mul_inv, div_lt_iff₀ hpos]; exact ht.2
      exact this
    · constructor <;> nlinarith [h0.1, h0.2]
    · constructor <;> nlinarith [h1.1, h1.2]

/-- `m̃ · L_b ≤ 1/2`. -/
theorem abx_mt_Lb_le (P : Params) : Scales.mt P * Scales.Lb P ≤ 1 / 2 := by
  have h1 := lb_ge_LT P
  have hT := P.LT_pos
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hL : Scales.Lb P ^ 2 = P.L2 * P.L3 := by
    unfold Scales.Lb; rw [Real.sq_sqrt (by positivity)]
  have hLp : 0 < Scales.Lb P := lt_of_lt_of_le hT h1
  have hm : Scales.mt P = P.LT / (2 * P.L2 * P.L3) := rfl
  rw [hm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- On `bulkKp`, `m̃ s₂ ≤ 1`: `s₂ ≤ 2 s₁ ≤ 2 q₇ = 2ρ ≤ 2 L_b`. -/
theorem abx_mt_s2_le (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B) {q : E8}
    (hq : q ∈ bulkKp I c₀ B) : Scales.mt I.P * B.s₂ ≤ 1 := by
  have h7 : q 7 ≤ Scales.Lb I.P := by
    rw [hq.2.2.2]; exact (min_le_right _ _)
  have h12 := hB.2.2.2.2.1
  have hq1 := hq.2.2.1.1
  have hm := abx_mt_nonneg I.P
  have := abx_mt_Lb_le I.P
  nlinarith [mul_le_mul_of_nonneg_left h7 hm, mul_le_mul_of_nonneg_left (show B.s₂ ≤ 2 * Scales.Lb I.P by linarith) hm]

/-- **Flow domain up to time `3`** for the chart at the centre of a parameter. -/
theorem abx_hdom_tau (I : ConstructionInput) (c₀ : ℝ) (B : BulkPiece I) (hB : BulkPieceOK I c₀ B)
    (hc : c₀ ≤ 1 / 75) (hmt : Scales.mt I.P * B.s₂ ≤ 1) (q : E8) (s : ℝ) (hs : |s| ≤ 5 / 4 * B.s₂)
    (v : E7) (hv : ‖v16 v‖ ≤ 2 * c₀) (τ : ℝ) (hτ : |τ| < 3) :
    (τ, bulkCentre I B q) ∈ TauCeti.flowDomain (hVec I (s • v16 v)) := by
  refine abx_dom_rescale I _ _ ?_
  rw [smul_smul]
  have hB' := hB
  obtain ⟨hc0, hδ, hs1, hs12, hs2, hmar⟩ := hB'
  obtain ⟨-, hrm⟩ := abx_bulk_margin_first I c₀ B hB q
  set w := (τ * s) • v16 v with hw
  set r0 := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D B.p₀) with hr0
  have hs2p : 0 < B.s₂ := by linarith
  have hcs : 0 < c₀ * B.s₂ := mul_pos hc0 hs2p
  have hτs : |τ * s| ≤ 15 / 4 * B.s₂ := by
    rw [abs_mul]
    calc |τ| * |s| ≤ 3 * (5 / 4 * B.s₂) := mul_le_mul hτ.le hs (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have hwn : ‖w‖ ≤ 15 / 2 * (c₀ * B.s₂) := by
    rw [hw, norm_smul, Real.norm_eq_abs]
    calc |τ * s| * ‖v16 v‖ ≤ (15 / 4 * B.s₂) * (2 * c₀) :=
          mul_le_mul hτs hv (norm_nonneg _) (by linarith)
      _ = 15 / 2 * (c₀ * B.s₂) := by ring
  have hmt0 := abx_mt_nonneg I.P
  have hrc := abx_R_lt_rc I.P
  have hrc0 : 0 ≤ Scales.rc I.P := by unfold Scales.rc; have := I.P.LT_pos; positivity
  have h8 : 16 * (c₀ * B.s₂) ≤ r0 := by nlinarith [hB.2.1]
  have hmtw : Scales.mt I.P * ‖w‖ ≤ 1 / 10 := by
    have h1 : Scales.mt I.P * ‖w‖ ≤ Scales.mt I.P * (15 / 2 * (c₀ * B.s₂)) :=
      mul_le_mul_of_nonneg_left hwn hmt0
    have h2 : Scales.mt I.P * (c₀ * B.s₂) ≤ c₀ := by
      have := mul_le_mul_of_nonneg_left hmt hc0.le
      nlinarith
    nlinarith
  have hcen : bulkProj I.D (bulkCentre I B q) = bulkProj I.D (hFlow I (sqBall B.δ (q06 q)) B.p₀) :=
    abx_proj_rotB I _ _
  have hm : I.P.R + 2 * ‖w‖ < rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (bulkCentre I B q)) := by
    rw [hcen]
    nlinarith [hB.2.1]
  exact abx_flowDomain I w _ hm hmtw

/-- **Smoothness of a bulk chart** at a point where the flow of its horizontal parameter exists up to time `1`. -/
theorem abx_chart_smoothAt (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) {w : E7 → E7}
    (hw : ContDiff ℝ ∞ w) {v₀ : E7}
    (hdom : ((1 : ℝ), p₀) ∈ TauCeti.flowDomain (hVec I (s • v16 (w v₀)))) :
    ContMDiffAt 𝓘₇ 𝓘₇ ∞ (fun v => bulkChartUp I p₀ s (w v)) v₀ := by
  have hw2 : ContDiff ℝ ∞ (fun v => s • v16 (w v)) :=
    (abx_v16_contDiff.comp hw).const_smul s
  have h1 : ContMDiffAt 𝓘₇ (𝓘(ℝ, E6).prod 𝓘₇) ∞ (fun v => (s • v16 (w v), p₀)) v₀ :=
    hw2.contMDiff.contMDiffAt.prodMk contMDiffAt_const
  have h2 := (abx_hFlow_smoothAt I _ _ hdom).comp v₀ h1
  have h3 : ContMDiffAt 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun v => s * E7.coord 0 (w v) / I.P.gs) v₀ :=
    (ContDiff.div_const (contDiff_const.mul ((E7.coord 0).contDiff.comp hw)) _).contMDiff.contMDiffAt
  exact (abx_rotB_smooth I).contMDiffAt.comp v₀ (h3.prodMk h2)

end Approx
end EinsteinSmallDiameter
