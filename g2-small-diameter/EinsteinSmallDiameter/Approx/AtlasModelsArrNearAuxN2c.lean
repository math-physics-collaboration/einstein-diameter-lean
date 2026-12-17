import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN2b
import EinsteinSmallDiameter.Approx.VolumeBulk

/-!
# Near-plane frame, part c: the frame at a point of a smooth chart `Ψ` of the bulk cover

`nf_frame_point`: for a smooth `Ψ : ℝ⁷ → BulkCover` and a point `p` with `3R ≤ rmin(π Ψ(p)) < r₁`, there are a family,
the end data, the end chart `Φ`, its lift `Λ`, the deck element `h` (from `bulkMap_eq_iff`, in the form
`Ψ p = h • Λ w₀`), the transition `T` (inverse function theorem) with `Ψ = h • Λ ∘ T` on `U ∋ p`, for the scale
`s' = min s (r_p/4)` (`r_p = rmin(π Ψ(p))`), with `(31/32) r_p ≤ g_s|x₀| ≤ r_p`.
(`s' = min s (r_p/4)`, not `r_p/2` as in the plan: `2s' ≤ g_s|x₀|` must survive the inward shift `x₀ = x_p − τκ x̂_p`.)
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N2a

open Construction Existence Nil Models AHEndModel EndDefs

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Copy of `ArrNFrame` (`AtlasModelsArrNear2.lean`; that file imports this one). -/
def NFrameBody (I : ConstructionInput) (Ψup : E7 → BulkCover I.D) (p : E7) (Fm : Fam) (n₀ : E3) (north : Bool)
    (x₀ : E3) (ψ₀ s' : ℝ) (Φ : E7 → CoreCover I.P I.AH) (Λ : E7 → BulkCover I.D) (h : Pihat) (T : E7 → E7)
    (U : Set E7) : Prop :=
  ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ (∀ w ∈ ball (0 : E7) 1, (Φ w).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ s' w) ∧
    GHPt I.P I.AH north x₀ s' (2 * Scales.rc I.P) ∧ 2 * s' ≤ I.P.gs * ‖x₀‖ ∧
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1) ∧
    (∀ w ∈ ball (0 : E7) 1, (Λ w).1 = I.N.lift Fm (ghChartW I.P n₀ north x₀ ψ₀ s' w)) ∧
    (∀ w ∈ ball (0 : E7) 1, coreMap I Fm (Φ w) = bulkMap I (Λ w)) ∧
    IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ T U ∧ (∀ q ∈ U, T q ∈ ball (0 : E7) 1) ∧
    ∀ q ∈ U, Ψup q = h • Λ (T q)

/-- The parameters `τ ∈ [0,1)`, `ε ∈ (0, 1/2]` with `(1 + ε − τ) < a` for `a > 0`. -/
theorem nf_params {a : ℝ} (ha : 0 < a) :
    ∃ τ ε : ℝ, 0 ≤ τ ∧ τ < 1 ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 + ε - τ < a := by
  refine ⟨max 0 (1 - a / 2), min (1 / 2) (a / 4), le_max_left _ _, ?_, lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  · exact max_lt one_pos (by linarith)
  · rcases le_total 0 (1 - a / 2) with h0 | h0
    · rw [max_eq_right h0]
      have := min_le_right (1 / 2 : ℝ) (a / 4)
      linarith
    · rw [max_eq_left h0]
      have := min_le_left (1 / 2 : ℝ) (a / 4)
      linarith

set_option maxHeartbeats 800000 in
theorem nf_frame_point (I : ConstructionInput) (hr1 : I.P.r1 = 2 * Scales.rc I.P) (Ψ : E7 → BulkCover I.D)
    (hΨ : ContMDiff 𝓘₇ 𝓘₇ ∞ Ψ) (p : E7) (s : ℝ) (hs : 0 < s)
    (hlow : 3 * I.P.R ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Ψ p)))
    (hup : rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Ψ p)) < I.P.r1) :
    ∃ (Fm : Fam) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ : ℝ) (Φ : E7 → CoreCover I.P I.AH)
      (Λ : E7 → BulkCover I.D) (h : Pihat) (T : E7 → E7) (U : Set E7),
      NFrameBody I Ψ p Fm n₀ north x₀ ψ₀ (min s (rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Ψ p)) / 4)) Φ Λ h T U ∧
      31 / 32 * rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Ψ p)) ≤ I.P.gs * ‖x₀‖ ∧
      I.P.gs * ‖x₀‖ ≤ rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D (Ψ p)) := by
  set x := Ψ p with hxdef
  set rp := rmin I.P.L2 I.P.L3 I.P.LT (bulkProj I.D x) with hrp
  have hg := I.P.gs_pos
  have hRpos := I.P.R_pos
  have hbr : rBulk I.D (Quotient.mk _ x) = rp := rfl
  obtain ⟨Fm, q, hq, hν⟩ := I.N.ν_surj (Quotient.mk _ x) (by rw [hbr]; exact hup)
  have hrad : I.P.gs * I.AH.r q.1.2 = rp := by
    rw [← hbr, ← hν]; exact (I.N.ν_radius Fm q hq).symm
  have hR1 : I.AH.R₁ < I.AH.r q.1.2 := by
    by_contra hc
    push Not at hc
    have h1 := I.hR
    have h2 : I.P.gs * I.AH.r q.1.2 ≤ I.P.gs * I.AH.R₁ := mul_le_mul_of_nonneg_left hc hg.le
    linarith
  obtain ⟨z, hz1, hz2⟩ := I.AH.endMap_surj q.1.2 hR1
  have hrz : I.AH.r q.1.2 = sqNorm z := by rw [← hz2]; exact I.AH.r_endMap z hz1
  have hzpos : 0 < sqNorm z := by have := I.AH.two_lt_R₁; linarith
  set xp : E3 := ghX0 z with hxp
  set north : Bool := ghN0 z with hnorth
  set ψp : ℝ := ghψ0 z with hψp
  have hzc : ghZ north xp ψp = z := ghZ_centre z hzpos
  have hxpn : ‖xp‖ = sqNorm z := norm_ghX0 z
  have hgxp : I.P.gs * ‖xp‖ = rp := by rw [hxpn, ← hrz, hrad]
  have hxppos : 0 < ‖xp‖ := by rw [hxpn]; exact hzpos
  have hdir : if north then 0 ≤ xp 2 else xp 2 ≤ 0 := ghN0_spec z
  -- scales
  have hrp3 : 0 < rp := by linarith
  set s' : ℝ := min s (rp / 4) with hs'
  have hs'pos : 0 < s' := lt_min hs (by linarith)
  have hs'rp : s' ≤ rp / 4 := min_le_right _ _
  have hκ : ghκ I.P s' = s' / (8 * I.P.gs) := rfl
  have hgκ : I.P.gs * ghκ I.P s' = s' / 8 := by rw [hκ]; field_simp
  have hκpos : 0 < ghκ I.P s' := by rw [hκ]; positivity
  set m : ℝ := s' / 8 with hm
  have hmpos : 0 < m := by positivity
  have hmrp : m ≤ rp / 32 := by rw [hm]; linarith
  have hΔ : 0 < I.P.r1 - rp := by linarith
  obtain ⟨τ, ε, hτ0, hτ1, hε0, hε1, hτε⟩ := nf_params (a := (I.P.r1 - rp) / m) (div_pos hΔ hmpos)
  have hτεm : (1 + ε - τ) * m < I.P.r1 - rp := by
    have := mul_lt_mul_of_pos_right hτε hmpos
    rwa [div_mul_cancel₀ _ hmpos.ne'] at this
  -- κ ≤ ‖xp‖/32
  have hκxp : ghκ I.P s' ≤ ‖xp‖ / 32 := by
    have h1 : I.P.gs * ghκ I.P s' ≤ I.P.gs * (‖xp‖ / 32) := by
      rw [hgκ]; calc s' / 8 = m := rfl
        _ ≤ rp / 32 := hmrp
        _ = I.P.gs * (‖xp‖ / 32) := by rw [← hgxp]; ring
    exact le_of_mul_le_mul_left h1 hg
  have hτκ : τ * ghκ I.P s' / ‖xp‖ < 1 := by
    rw [div_lt_one hxppos]
    calc τ * ghκ I.P s' ≤ 1 * ghκ I.P s' := mul_le_mul_of_nonneg_right hτ1.le hκpos.le
      _ < ‖xp‖ := by linarith
  set c : ℝ := 1 - τ * ghκ I.P s' / ‖xp‖ with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c ≤ 1 := by
    rw [hc]
    have : 0 ≤ τ * ghκ I.P s' / ‖xp‖ := by positivity
    linarith
  set x₀ : E3 := c • xp with hx₀
  have hx₀n : ‖x₀‖ = c * ‖xp‖ := by
    rw [hx₀, norm_smul, Real.norm_of_nonneg hc0.le]
  have hgx₀ : I.P.gs * ‖x₀‖ = rp - τ * m := by
    rw [hx₀n, hc]
    have : I.P.gs * ((1 - τ * ghκ I.P s' / ‖xp‖) * ‖xp‖) = I.P.gs * ‖xp‖ - τ * (I.P.gs * ghκ I.P s') := by
      field_simp
    rw [this, hgxp, hgκ]
  have hτm : τ * m ≤ m := mul_le_of_le_one_left hmpos.le hτ1.le
  have hτm0 : 0 ≤ τ * m := mul_nonneg hτ0 hmpos.le
  have hgx₀lo : 31 / 32 * rp ≤ I.P.gs * ‖x₀‖ := by rw [hgx₀]; linarith
  have hgx₀hi : I.P.gs * ‖x₀‖ ≤ rp := by rw [hgx₀]; linarith
  -- NfPt
  have hdir₀ : if north then 0 ≤ x₀ 2 else x₀ 2 ≤ 0 := by
    have e : x₀ 2 = c * xp 2 := by rw [hx₀]; simp
    rw [e]
    split_ifs at hdir ⊢
    · exact mul_nonneg hc0.le hdir
    · exact mul_nonpos_of_nonneg_of_nonpos hc0.le hdir
  have hnf : NfPt I north x₀ s' ε := by
    refine ⟨hs'pos, ?_, ?_, hdir₀, hε0, by linarith, ?_⟩
    · linarith
    · linarith
    · have : I.P.gs * (‖x₀‖ + (1 + ε) * ghκ I.P s') = I.P.gs * ‖x₀‖ + (1 + ε) * (I.P.gs * ghκ I.P s') := by ring
      rw [this, hgx₀, hgκ]
      show rp - τ * m + (1 + ε) * m < I.P.r1
      have e : (1 + ε - τ) * m = m + ε * m - τ * m := by ring
      linarith
  -- the chart and the lift
  set n₀ : E3 := q.1.1 with hn₀
  set Φ : E7 → CoreCover I.P I.AH := nfPhi I q n₀ north x₀ ψp s' ε with hΦ
  obtain ⟨Λ, hΛs, hΛv, hΛc⟩ := nf_lift_exists (I := I) q Fm hnf n₀ ψp
  -- the point `w₀`
  set v₀ : E3 := τ • (‖xp‖⁻¹ • xp) with hv₀
  set w₀ : E7 := CrudeW3.embW (CrudeW3.embX3 v₀) with hw₀
  have hv₀n : ‖v₀‖ = τ := by
    rw [hv₀, norm_smul, norm_smul, Real.norm_of_nonneg hτ0, Real.norm_of_nonneg (inv_nonneg.2 hxppos.le),
      inv_mul_cancel₀ hxppos.ne', mul_one]
  have hw₀n : ‖w₀‖ < 1 := by
    have := CrudeW3.norm_embW_le (CrudeW3.embX3 v₀)
    rw [CrudeW3.norm_embX3, hv₀n] at this
    linarith
  have hw₀b : w₀ ∈ ball (0 : E7) 1 := by rw [mem_ball_zero_iff]; exact hw₀n
  have htp : tProj w₀ = 0 := CrudeW3.tProj_embW _
  have hwp : wProj w₀ = CrudeW3.embX3 v₀ := CrudeW3.wProj_embW _
  have hgx : ghX3 (wProj w₀) = v₀ := by rw [hwp, CrudeW3.ghX3_embX3]
  have hw0 : (wProj w₀).ofLp 0 = 0 := by rw [hwp]; rfl
  have hx₁ : x₀ + ghκ I.P s' • ghX3 (wProj w₀) = xp := by
    rw [hgx, hv₀, hx₀, hc]
    simp only [smul_smul]
    rw [← add_smul]
    have : (1 - τ * ghκ I.P s' / ‖xp‖) + ghκ I.P s' * (τ * ‖xp‖⁻¹) = 1 := by
      field_simp; ring
    rw [this, one_smul]
  -- `Φ w₀ = q`
  have hΦw₀ : Φ w₀ = q := by
    apply Subtype.ext
    rw [hΦ, nfPhi_val_ball q hnf n₀ ψp hw₀b]
    unfold endChartU rawChart
    refine Prod.ext ?_ ?_
    · show n₀ + chartT I.P n₀ s' w₀ = q.1.1
      have : chartT I.P n₀ s' w₀ = 0 := by unfold chartT; simp [htp]
      rw [this, add_zero]
    · show I.AH.endMap (ghF I.P north x₀ ψp s' (wProj w₀)) = q.1.2
      have : ghF I.P north x₀ ψp s' (wProj w₀) = z := by
        unfold ghF
        rw [hw0, mul_zero, add_zero, hx₁, hzc]
      rw [this, hz2]
  have hbulk : bulkMap I (Λ w₀) = bulkMap I x := by
    have hΦw₀' : nfPhi I q n₀ north x₀ ψp s' ε w₀ = q := hΦw₀
    rw [← hΛc w₀, hΦw₀']
    exact coreMap_bulkMap I Fm q x hq hν
  obtain ⟨h, hh⟩ := bulkMap_eq_iff I (Λ w₀) x hbulk
  -- local diffeomorphism and transition
  have hcen : GHPt I.P I.AH north xp s' (I.P.gs * ‖xp‖) := by
    have hxR : 2 * I.AH.R₁ < ‖xp‖ := by
      by_contra hcon
      push Not at hcon
      have := I.hR
      have h3 : I.P.gs * ‖xp‖ ≤ I.P.gs * (2 * I.AH.R₁) := mul_le_mul_of_nonneg_left hcon hg.le
      have h4 : I.P.gs * (2 * I.AH.R₁) = 2 * (I.P.gs * I.AH.R₁) := by ring
      linarith
    refine ⟨hs'pos, hxR, ?_, le_rfl, hdir⟩
    linarith
  have hld := nf_Lam_ld q Fm hnf n₀ ψp Λ hΛs hΛc w₀ hw₀b htp xp hx₁ hcen
  obtain ⟨T, U, hUo, hpU, hTd, hTb, hTe⟩ := nf_ift Ψ Λ hΨ p w₀ hw₀b h hld hh
  refine ⟨Fm, n₀, north, x₀, ψp, Φ, Λ, h, T, U, ⟨nfPhi_smooth q hnf n₀ ψp, fun w hw => nfPhi_val_ball q hnf n₀ ψp hw,
    ?_, by linarith, hΛs.contMDiffOn, hΛv, fun w _ => hΛc w, hUo, hpU, hTd, hTb, hTe⟩, hgx₀lo, hgx₀hi⟩
  -- `GHPt` at `x₀` with `hi = 2 r_c`
  have h1 := nf_ghpt hnf
  obtain ⟨a, b, c', d', e'⟩ := h1
  exact ⟨a, b, c', by rw [← hr1]; linarith, e'⟩

end N2a
end ArrNear
end Approx
end EinsteinSmallDiameter
