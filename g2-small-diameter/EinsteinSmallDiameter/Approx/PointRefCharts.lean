import EinsteinSmallDiameter.Approx.PointRefChartsAux1

/-!
# Reference chart family (continued): see `PointRefChartsBase.lean` for the definitions and the module doc.
-/

open scoped ContDiff Manifold
open Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)


theorem endδ_pos (P : Params) {s : ℝ} (hs : 0 < s) {z₀ : C2} (hz : 0 < sqNorm z₀) : 0 < endδ P s z₀ := by
  unfold endδ
  have := P.gs_pos
  have : 0 < Real.sqrt (sqNorm z₀) := Real.sqrt_pos.2 hz
  positivity

theorem endδ_le (P : Params) {s : ℝ} {z₀ : C2} (hz : 0 < sqNorm z₀) (hsle : s ≤ P.gs * sqNorm z₀) :
    endδ P s z₀ ≤ Real.sqrt (sqNorm z₀) / 4 := by
  unfold endδ
  have hg := P.gs_pos
  have hρ : 0 < Real.sqrt (sqNorm z₀) := Real.sqrt_pos.2 hz
  have hρ2 : Real.sqrt (sqNorm z₀) ^ 2 = sqNorm z₀ := Real.sq_sqrt hz.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem endChart_props (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (z₀ : C2) {s : ℝ} (hs : 0 < s)
    (hz : 2 * AH.R₁ < sqNorm z₀) (hsle : s ≤ P.gs * sqNorm z₀) :
    endChart P AH n₀ z₀ s 0 = (n₀, AH.endMap z₀) ∧
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ (endChart P AH n₀ z₀ s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (endChart P AH n₀ z₀ s) 0).IsInvertible := by
  have hR := AH.two_lt_R₁
  have hz0 : 0 < sqNorm z₀ := by linarith
  set δ := endδ P s z₀ with hδ
  have hδp : 0 < δ := endδ_pos P hs hz0
  have hδl : δ ≤ Real.sqrt (sqNorm z₀) / 4 := endδ_le P hz0 hsle
  have hρ2 : Real.sqrt (sqNorm z₀) ^ 2 = sqNorm z₀ := Real.sq_sqrt hz0.le
  have hBinj : Function.Injective (δ • w4C : E4 →L[ℝ] C2) := by
    intro x y h
    have h' : δ • w4C x = δ • w4C y := h
    exact w4C_inj (smul_right_injective C2 hδp.ne' h')
  -- the chart stays in the end
  have hend : ∀ v ∈ Metric.ball (0 : E7) 1, AH.R₁ < sqNorm (z₀ + (δ • w4C : E4 →L[ℝ] C2) (wProj v)) := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
    have h1 := prc_sqNorm_add_ge z₀ ((δ • w4C : E4 →L[ℝ] C2) (wProj v))
    have h2 : sqNorm ((δ • w4C : E4 →L[ℝ] C2) (wProj v)) = δ ^ 2 * ‖wProj v‖ ^ 2 := by
      simp [AHEndAux.sqNorm_smul, sqNorm_w4C]
    have h3 : ‖wProj v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (wProj v)]
    have h4 : δ ^ 2 ≤ sqNorm z₀ / 16 := by
      have : δ ^ 2 ≤ (Real.sqrt (sqNorm z₀) / 4) ^ 2 := pow_le_pow_left₀ hδp.le hδl 2
      nlinarith
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 h3)]
  refine ⟨by simp [endChart, rawChart, affF], ?_, ?_⟩
  · intro v hv
    refine (rawChart_contMDiffAt AH n₀ (chartT P n₀ s) _ v ?_).contMDiffWithinAt
    exact affF_contMDiffAt AH.endMap z₀ _ _ (endMap_contMDiffAt' AH (by linarith [hend v hv]))
  · have h0 : (0 : E7) ∈ Metric.ball (0 : E7) 1 := Metric.mem_ball_self one_pos
    have hz1 : AH.R₁ < sqNorm (z₀ + (δ • w4C : E4 →L[ℝ] C2) (wProj 0)) := hend 0 h0
    have hf := affF_contMDiffAt AH.endMap z₀ (δ • w4C : E4 →L[ℝ] C2) (wProj 0) (endMap_contMDiffAt' AH hz1)
    refine rawChart_isInvertible AH n₀ (chartT P n₀ s) _ 0 hf (chartT_inj P n₀ hs.ne') ?_
    exact affF_isInv AH.endMap z₀ _ (wProj 0) (endMap_contMDiffAt' AH hz1) (endMap_injDeriv AH hz1) hBinj

theorem cptChart_props (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (i : AH.Y) {a : E4}
    (ha : a ∈ Metric.ball (atlasC AH i) (atlasρ AH i)) {κ s : ℝ} (hs : 0 < s) (hκ : 0 < κ)
    (hκl : κ ≤ atlasρ AH i / 2) :
    cptChart P AH n₀ i a κ s 0 = (n₀, atlasχ AH i a) ∧
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ (cptChart P AH n₀ i a κ s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (cptChart P AH n₀ i a κ s) 0).IsInvertible := by
  have hρ := atlasρ_pos AH i
  have hB : Function.Injective (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) := by
    intro x y h
    have h' : κ • x = κ • y := h
    exact smul_right_injective E4 hκ.ne' h'
  have hin : ∀ v ∈ Metric.ball (0 : E7) 1,
      a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj v) ∈
        Metric.ball (atlasC AH i) (2 * atlasρ AH i) := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
    rw [Metric.mem_ball] at ha ⊢
    have : dist (a + (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj v)) a ≤ κ := by
      rw [dist_eq_norm]
      simp only [add_sub_cancel_left, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      nlinarith
    calc _ ≤ dist _ a + dist a (atlasC AH i) := dist_triangle _ _ _
      _ < 2 * atlasρ AH i := by linarith
  refine ⟨by simp [cptChart, rawChart, affF], ?_, ?_⟩
  · intro v hv
    refine (rawChart_contMDiffAt AH n₀ (chartT P n₀ s) _ v ?_).contMDiffWithinAt
    refine affF_contMDiffAt _ _ _ _ (((atlas_smooth AH i).contMDiffAt
      (Metric.isOpen_ball.mem_nhds (hin v hv))))
  · have h0 : (0 : E7) ∈ Metric.ball (0 : E7) 1 := Metric.mem_ball_self one_pos
    have hmem := hin 0 h0
    have hg := (atlas_smooth AH i).contMDiffAt (Metric.isOpen_ball.mem_nhds hmem)
    have hf := affF_contMDiffAt (atlasχ AH i) a (κ • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj 0) hg
    refine rawChart_isInvertible AH n₀ (chartT P n₀ s) _ 0 hf (chartT_inj P n₀ hs.ne') ?_
    refine affF_isInv (atlasχ AH i) a _ (wProj 0) hg ?_ hB
    obtain ⟨e, he⟩ := atlas_inv AH i hmem
    rw [← he]; exact e.injective

/-- Chosen centre of the end chart. -/
noncomputable def endPt (AH : AtiyahHitchinData) (y : AH.Y) (h : AH.R₁ < AH.r y) : C2 :=
  (AH.endMap_surj y h).choose

theorem endPt_spec (AH : AtiyahHitchinData) (y : AH.Y) (h : AH.R₁ < AH.r y) :
    AH.R₁ < sqNorm (endPt AH y h) ∧ AH.endMap (endPt AH y h) = y :=
  (AH.endMap_surj y h).choose_spec

theorem sqNorm_endPt (AH : AtiyahHitchinData) (y : AH.Y) (h : AH.R₁ < AH.r y) :
    sqNorm (endPt AH y h) = AH.r y := by
  obtain ⟨h1, h2⟩ := endPt_spec AH y h
  have := AH.r_endMap _ h1
  rw [h2] at this
  exact this.symm

/-- Dilation of the compact-part charts: `κ = ρ0 s / (2 g_s max(1, R))`. -/
noncomputable def cptScale (P : Params) {AH : AtiyahHitchinData} {R : ℝ} (D : CptData AH R) (s : ℝ) : ℝ :=
  D.ρ0 * s / (2 * P.gs * max 1 R)

/-- **The reference chart** at the centre `q ∈ ℝ³ × Y` and scale `s`: the end chart if `r_Y(q) > 2R₁`,
else a compact-part chart. -/
noncomputable def refChart (P : Params) (AH : AtiyahHitchinData) (D : CptData AH (2 * AH.R₁))
    (q : E3 × AH.Y) (s : ℝ) : E7 → E3 × AH.Y :=
  if h : 2 * AH.R₁ < AH.r q.2 then
    endChartU P AH q.1 (ghN0 (endPt AH q.2 (by linarith [AH.two_lt_R₁])))
      (ghX0 (endPt AH q.2 (by linarith [AH.two_lt_R₁]))) (ghψ0 (endPt AH q.2 (by linarith [AH.two_lt_R₁]))) s
  else
    cptChart P AH q.1 (D.cover q.2 (not_lt.1 h)).choose
      (D.cover q.2 (not_lt.1 h)).choose_spec.2.choose (cptScale P D s) s

/-- **(B) Properties of the reference charts.** For `0 < s ≤ g_s max(1, r_Y(q))`: `refChart q s` is centred
at `q`, smooth on the unit ball and has invertible differential at `0`. -/
theorem refChart_props (P : Params) (AH : AtiyahHitchinData) (D : CptData AH (2 * AH.R₁))
    (q : E3 × AH.Y) {s : ℝ} (hs : 0 < s) (hsle : s ≤ P.gs * max 1 (AH.r q.2)) :
    refChart P AH D q s 0 = q ∧ ContMDiffOn 𝓘₇ 𝓘₇ ∞ (refChart P AH D q s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (refChart P AH D q s) 0).IsInvertible := by
  have hR := AH.two_lt_R₁
  by_cases h : 2 * AH.R₁ < AH.r q.2
  · have hr1 : AH.R₁ < AH.r q.2 := by linarith
    have hz := sqNorm_endPt AH q.2 hr1
    set z₀ := endPt AH q.2 hr1 with hz₀
    have hx : ‖ghX0 z₀‖ = AH.r q.2 := by rw [norm_ghX0, hz]
    have hs2 : s ≤ P.gs * ‖ghX0 z₀‖ := by
      rw [hx]; rwa [max_eq_right (by linarith)] at hsle
    have hG : GHPt P AH (ghN0 z₀) (ghX0 z₀) s (P.gs * ‖ghX0 z₀‖) :=
      ⟨hs, by rw [hx]; exact h, hs2, le_rfl, ghN0_spec z₀⟩
    obtain ⟨h1, h2, h3⟩ := endChartU_props P AH q.1 (ghN0 z₀) (ghX0 z₀) (ghψ0 z₀) hG
    have e : refChart P AH D q s = endChartU P AH q.1 (ghN0 z₀) (ghX0 z₀) (ghψ0 z₀) s := by
      unfold refChart; rw [dif_pos h]
    rw [e]
    refine ⟨?_, h2, h3⟩
    rw [h1, ghZ_centre z₀ (by rw [hz]; linarith), (endPt_spec AH q.2 hr1).2]
  · have hq := D.cover q.2 (not_lt.1 h)
    set i := hq.choose with hi
    have hia := hq.choose_spec.2.choose_spec
    set a := hq.choose_spec.2.choose with ha
    have hiS := hq.choose_spec.1
    have hgs := P.gs_pos
    have hmax : 0 < max 1 (2 * AH.R₁) := lt_max_of_lt_left one_pos
    have hκ : 0 < cptScale P D s := by unfold cptScale; have := D.ρ0_pos; positivity
    have hκl : cptScale P D s ≤ atlasρ AH i / 2 := by
      unfold cptScale
      have h1 : s ≤ P.gs * max 1 (2 * AH.R₁) :=
        hsle.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (not_lt.1 h)) hgs.le)
      have h2 := D.ρ0_le i hiS
      rw [div_le_iff₀ (by positivity)]
      nlinarith [D.ρ0_pos, mul_le_mul_of_nonneg_left h1 D.ρ0_pos.le]
    obtain ⟨h1, h2, h3⟩ := cptChart_props P AH q.1 i hia.1 hs hκ hκl
    have e : refChart P AH D q s = cptChart P AH q.1 i a (cptScale P D s) s := by
      unfold refChart; rw [dif_neg h]
    rw [e]
    refine ⟨?_, h2, h3⟩
    rw [h1, hia.2]

/-- A fixed (chosen) finite atlas of `{r_Y ≤ 2R₁}`. -/
noncomputable def atlasOf (AH : AtiyahHitchinData) : CptData AH (2 * AH.R₁) :=
  Classical.choice (exists_cptData AH _)

/-- **The reference chart** `refChart P AH (atlasOf AH)`: the chart used by all three `*_pointRef` lemmas. -/
noncomputable def refChart' (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) (s : ℝ) :
    E7 → E3 × AH.Y := refChart P AH (atlasOf AH) q s

theorem refChart'_props (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) {s : ℝ} (hs : 0 < s)
    (hsle : s ≤ max P.gs (P.gs * AH.r q.2)) :
    refChart' P AH q s 0 = q ∧ ContMDiffOn 𝓘₇ 𝓘₇ ∞ (refChart' P AH q s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (refChart' P AH q s) 0).IsInvertible := by
  refine refChart_props P AH (atlasOf AH) q hs ?_
  rwa [mul_max_of_nonneg _ _ P.gs_pos.le, mul_one]

/-- For an END centre (`r_Y(q) > 2R₁`) the reference chart is the unwrapped end chart `endChartU` at a centre `(x₀, ψ₀)` with
`|x₀| = r_Y(q)`, `endMap (ghZ x₀ ψ₀) = q.2` and the region hypotheses `GHPt … hi`. -/
theorem refChart'_endU (P : Params) (AH : AtiyahHitchinData) (q : E3 × AH.Y) {s hi : ℝ} (hs : 0 < s)
    (h : 2 * AH.R₁ < AH.r q.2) (hsle : s ≤ max P.gs (P.gs * AH.r q.2)) (hhi : P.gs * AH.r q.2 ≤ hi) :
    ∃ (north : Bool) (x₀ : E3) (ψ₀ : ℝ), refChart' P AH q s = endChartU P AH q.1 north x₀ ψ₀ s ∧
      GHPt P AH north x₀ s hi ∧ ‖x₀‖ = AH.r q.2 ∧ AH.endMap (ghZ north x₀ ψ₀) = q.2 := by
  have hR := AH.two_lt_R₁
  have hr1 : AH.R₁ < AH.r q.2 := by linarith
  have hz := sqNorm_endPt AH q.2 hr1
  set z₀ := endPt AH q.2 hr1 with hz₀
  have hx : ‖ghX0 z₀‖ = AH.r q.2 := by rw [norm_ghX0, hz]
  have hg1 : P.gs ≤ P.gs * AH.r q.2 := by nlinarith [P.gs_pos]
  refine ⟨ghN0 z₀, ghX0 z₀, ghψ0 z₀, ?_, ⟨hs, by rw [hx]; exact h, ?_, by rw [hx]; exact hhi, ghN0_spec z₀⟩, hx,
    by rw [ghZ_centre z₀ (by rw [hz]; linarith), (endPt_spec AH q.2 hr1).2]⟩
  · unfold refChart' refChart; rw [dif_pos h]
  · rw [hx]; rwa [max_eq_right hg1] at hsle

end Approx
end EinsteinSmallDiameter
