import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAux0
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E14

/-!
# AtlasModelsCoreReadingCrudeAuxW4: lemma CR3a `crC_endRef`, end readings at the lower radius `R₁ + 1`

`AtlasModelsCoreReadingCrudeAuxW4E1–E14` copy the `GHPtG`-dependent part of `AtlasEndRawAux1–14` for the centres `GHPtW4`
(`R₁ + 1 ≤ |x₀|`, `s ≤ g_s|x₀|/(8(R₁+2))`). The ONLY mathematical changes against the `…G` chain: the lower radius is
used through `R₁ + 1/2 ≤ |z|²` on the `2`-ball (`w4_sqNorm`, from the small scale: `|x − x₀| ≤ 2ghκ ≤ |x₀|/(32(R₁+2))`)
instead of `R₁ < 7|x₀|/8`; the compact shell of `end_metric_lowerW4` starts at `R₁ + 1/2` instead of `35R₁/32`
(`pullMetric_lower_compact` takes any lower end `> R₁`); `V ≥ 1/12` needs only `|z|² ≥ 35/16` (`R₁ > 2`). Every other
bound (Hopf jets, exponential errors, `V`, the connection) was already uniform in the lower radius.
This file: the `CrEndPt → GHPtW4` conversion, smoothness of `crEnd` on `ℝ⁷` (region facts on the `2`-ball), the `close3`
region conditions, the reading transfer `crEnd`/`phiProd` ↔ `endChartU`/`phiProdX` on `B(0,1)`, and `crC_endRef'`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CrudeW4

open Construction Existence Nil Models Construction.AHEndModel

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem crw4_theta_le (AH : AtiyahHitchinData) : crTheta AH ≤ 1 / 32 := by
  have hR := AH.two_lt_R₁
  unfold crTheta
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

theorem crw4_ghpt {I : ConstructionInput} {north : Bool} {x₀ : E3} {se : ℝ} (h : CrEndPt I north x₀ se)
    {hi : ℝ} (hhi : I.P.gs * ‖x₀‖ ≤ hi) : GHPtW4 I.P I.AH north x₀ se hi := by
  obtain ⟨hs, hθ, hR, -, -, hdir⟩ := h
  have hg := I.P.gs_pos
  have hθle := crw4_theta_le I.AH
  refine ⟨hs, ⟨hR, hθ⟩, ?_, hhi, hdir⟩
  have hX : 0 ≤ I.P.gs * ‖x₀‖ := by positivity
  calc se ≤ crTheta I.AH * (I.P.gs * ‖x₀‖) := hθ
    _ ≤ 1 * (I.P.gs * ‖x₀‖) := mul_le_mul_of_nonneg_right (by linarith) hX
    _ = I.P.gs * ‖x₀‖ := one_mul _

theorem crw4_ghF_contDiffAt {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ} (ψ₀ : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 2) :
    ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) w := by
  have hc := w4_hc h w hw
  have hH : ContDiffAt ℝ ∞ (fun w : E4 => ghHopf north (x₀ + ghκ P s • ghX3 w)) w :=
    (u1_contDiffAt_hopfG north _ hc).comp w
      ((contDiffAt_const.add ((ghX3.contDiff.const_smul (ghκ P s)).contDiffAt)))
  have hp : ContDiff ℝ ∞ (fun w : E4 => Complex.exp (Complex.I * (((ψ₀ + ghκ P s * w.ofLp 0) / 4 : ℝ) : ℂ))) := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.add (contDiff_const.mul (u1_contDiff_coord4G 0))).div_const 4
  exact hp.contDiffAt.smul hH

theorem crw4_endChartU_at {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ} (n₀ : E3)
    (ψ₀ : ℝ) (h : GHPtW4 P AH north x₀ s hi) (v : E7) (hv : ‖v‖ ≤ 2) :
    ContMDiffAt 𝓘₇ 𝓘₇ ∞ (endChartU P AH n₀ north x₀ ψ₀ s) v := by
  have hw : ‖wProj v‖ ≤ 2 := (prc_wProj_norm_le v).trans hv
  have hz := (w4_sqNorm ψ₀ h (wProj v) hw).1
  have hR := AH.two_lt_R₁
  exact rawChart_contMDiffAt AH n₀ (chartT P n₀ s) _ v
    ((endMap_contMDiffAt' AH (by linarith)).comp (wProj v) (crw4_ghF_contDiffAt ψ₀ h _ hw).contMDiffAt)

/-- Radius of the end chart on the `2`-ball. -/
theorem crw4_rad {P : Params} {AH : AtiyahHitchinData} {north : Bool} {x₀ : E3} {s hi : ℝ} (n₀ : E3)
    (ψ₀ : ℝ) (h : GHPtW4 P AH north x₀ s hi) (v : E7) (hv : ‖v‖ ≤ 2) :
    AH.R₁ + 1 / 2 ≤ AH.r (endChartU P AH n₀ north x₀ ψ₀ s v).2 ∧
      AH.r (endChartU P AH n₀ north x₀ ψ₀ s v).2 ≤ 9 / 8 * ‖x₀‖ ∧
      7 / 8 * ‖x₀‖ ≤ AH.r (endChartU P AH n₀ north x₀ ψ₀ s v).2 := by
  have hw : ‖wProj v‖ ≤ 2 := (prc_wProj_norm_le v).trans hv
  have hz := w4_sqNorm ψ₀ h (wProj v) hw
  have hR := AH.two_lt_R₁
  have hrad : AH.r (endChartU P AH n₀ north x₀ ψ₀ s v).2 = sqNorm (ghF P north x₀ ψ₀ s (wProj v)) :=
    AH.r_endMap _ (by linarith [hz.1])
  rw [hrad]
  exact hz

theorem crw4_sq_le (v : E7) : ‖sqBall 1 v‖ ≤ 2 := by
  have := acpt_sqBall_norm_le (r := 1) one_pos v
  linarith

theorem crw4_rad' {I : ConstructionInput} {north : Bool} {x₀ : E3} {se : ℝ} (h : CrEndPt I north x₀ se)
    (n₀ : E3) (ψ₀ : ℝ) (v : E7) :
    I.AH.R₁ + 1 / 2 ≤ I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v)).2 ∧
      I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v)).2 ≤ 9 / 8 * ‖x₀‖ ∧
      7 / 8 * ‖x₀‖ ≤ I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v)).2 :=
  crw4_rad n₀ ψ₀ (crw4_ghpt h le_rfl) _ (crw4_sq_le v)

theorem crw4_mem {I : ConstructionInput} {north : Bool} {x₀ : E3} {se : ℝ} (h : CrEndPt I north x₀ se)
    (n₀ : E3) (ψ₀ : ℝ) (v : E7) :
    endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v) ∈ coreCoverOpens I.P I.AH := by
  obtain ⟨-, h2, -⟩ := crw4_rad' h n₀ ψ₀ v
  have hg := I.P.gs_pos
  have h1 := h.2.2.2.1
  show I.P.gs * I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v)).2 < I.P.r1
  have hx : 0 ≤ ‖x₀‖ := norm_nonneg _
  have : I.P.gs * I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v)).2 ≤ I.P.gs * (9 / 8 * ‖x₀‖) :=
    mul_le_mul_of_nonneg_left h2 hg.le
  nlinarith [mul_nonneg hg.le hx]

theorem crw4_val {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {se : ℝ}
    (h : CrEndPt I north x₀ se) (n₀ : E3) (ψ₀ : ℝ) (v : E7) :
    (crEnd I d n₀ north x₀ ψ₀ se v).1 = endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v) := by
  unfold crEnd toCoreCover
  rw [dif_pos (crw4_mem h n₀ ψ₀ v)]

theorem crw4_smooth {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {se : ℝ}
    (h : CrEndPt I north x₀ se) (n₀ : E3) (ψ₀ : ℝ) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (crEnd I d n₀ north x₀ ψ₀ se) := by
  have hG := crw4_ghpt h (le_refl (I.P.gs * ‖x₀‖))
  have hσ : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => sqBall 1 w) :=
    (acpt_sqBall_contDiff (E := E7) 1).contMDiff
  have hy : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 w)) := by
    intro w
    exact (crw4_endChartU_at n₀ ψ₀ hG _ (crw4_sq_le w)).comp w (hσ w)
  have hf : ContMDiff 𝓘₇ 𝓘₇ ∞ (fun w : E7 => (⟨endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 w),
      crw4_mem h n₀ ψ₀ w⟩ : CoreCover I.P I.AH)) :=
    (ContMDiff.subtypeVal_comp_iff (coreCoverOpens I.P I.AH) _).1 hy
  have : crEnd I d n₀ north x₀ ψ₀ se = fun w : E7 => (⟨endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 w),
      crw4_mem h n₀ ψ₀ w⟩ : CoreCover I.P I.AH) := by
    funext w
    exact Subtype.ext (crw4_val d h n₀ ψ₀ w)
  rw [this]; exact hf

theorem crw4_region {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {se : ℝ}
    (h : CrEndPt I north x₀ se) (n₀ : E3) (ψ₀ : ℝ) (v : E7) :
    I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2 ≤ 2 * Scales.rc I.P ∧
      se ≤ I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2 := by
  rw [crw4_val d h n₀ ψ₀ v]
  obtain ⟨-, h2, h3⟩ := crw4_rad' h n₀ ψ₀ v
  obtain ⟨hs, hθ, -, -, hrc, -⟩ := h
  have hg := I.P.gs_pos
  have hx : 0 ≤ ‖x₀‖ := norm_nonneg _
  have hθle := crw4_theta_le I.AH
  have hrc0 : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  set r := I.AH.r (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v)).2
  have m2 : I.P.gs * r ≤ I.P.gs * (9 / 8 * ‖x₀‖) := mul_le_mul_of_nonneg_left h2 hg.le
  have m3 : I.P.gs * (7 / 8 * ‖x₀‖) ≤ I.P.gs * r := mul_le_mul_of_nonneg_left h3 hg.le
  have hX : 0 ≤ I.P.gs * ‖x₀‖ := by positivity
  have m4 : crTheta I.AH * (I.P.gs * ‖x₀‖) ≤ 1 / 32 * (I.P.gs * ‖x₀‖) := mul_le_mul_of_nonneg_right hθle hX
  constructor <;> nlinarith

/-- The reading of `φ_prod` in the squashed chart is the reading of `phiProdX` in the raw chart, on `B(0,1)`. -/
theorem crw4_read {I : ConstructionInput} (d : CoreCover I.P I.AH) {north : Bool} {x₀ : E3} {se : ℝ}
    (h : CrEndPt I north x₀ se) (n₀ : E3) (ψ₀ : ℝ) {p : E7} (hp : p ∈ ball (0 : E7) 1) :
    chartReading (crEnd I d n₀ north x₀ ψ₀ se) (phiProd I.P I.AH) p =
      chartReading (endChartU I.P I.AH n₀ north x₀ ψ₀ se) (phiProdX I.P I.AH) p := by
  have hΦ := crw4_smooth d h n₀ ψ₀
  have h1 : phiProd I.P I.AH = fun q : CoreCover I.P I.AH => phiProdX I.P I.AH q.1 := funext (phiProd_eq_X _ _)
  rw [h1, ← chartReading_val (coreCoverOpens I.P I.AH) _ _ hΦ p]
  have hev : (Subtype.val ∘ crEnd I d n₀ north x₀ ψ₀ se) =ᶠ[nhds p] endChartU I.P I.AH n₀ north x₀ ψ₀ se := by
    filter_upwards [isOpen_ball.mem_nhds hp] with y hy
    show (crEnd I d n₀ north x₀ ψ₀ se y).1 = _
    rw [crw4_val d h n₀ ψ₀ y, acpt_sqBall_eq one_pos (mem_ball_zero_iff.1 hy).le]
  unfold chartReading
  rw [hev.mfderiv_eq]
  have hp' := hev.eq_of_nhds
  rw [hp']
  rfl

theorem crw4_main (Yc : CoreY) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (I : ConstructionInput), I.AH = Yc.ah → ∀ (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPtW4 I.P I.AH north x₀ s (2 * Scales.rc I.P) →
      RefPhi (phiProdX I.P I.AH) (endChartU I.P I.AH n₀ north x₀ ψ₀ s) s A₀ := by
  obtain ⟨A₀, hA, hmain⟩ := Phi1RR2.phiProdX_end_mainW4 Yc.ah
  have hgen : ∀ (AH : AtiyahHitchinData), AH = Yc.ah → ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3)
      (ψ₀ s : ℝ), GHPtW4 P AH north x₀ s (2 * Scales.rc P) →
        RefPhi (phiProdX P AH) (endChartU P AH n₀ north x₀ ψ₀ s) s A₀ := by
    intro AH hAH
    subst hAH
    exact hmain
  exact ⟨A₀, hA, fun I hI ↦ hgen I.AH hI I.P⟩

/-- **CR3a `crC_endRef`** (same statement as the lemma in `AtlasModelsCoreReadingCrudeAux2`). -/
theorem crC_endRef' (Yc : CoreY) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (I : ConstructionInput), I.AH = Yc.ah →
      ∀ (d : CoreCover I.P I.AH) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ se : ℝ), CrEndPt I north x₀ se →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (crEnd I d n₀ north x₀ ψ₀ se) ∧
        (∀ v, I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2 ≤ 2 * Scales.rc I.P ∧
          se ≤ I.P.gs * I.AH.r (crEnd I d n₀ north x₀ ψ₀ se v).1.2) ∧
        RefPhi (phiProd I.P I.AH) (crEnd I d n₀ north x₀ ψ₀ se) se A₀ := by
  obtain ⟨A₀, hA, hmain⟩ := crw4_main Yc
  refine ⟨A₀, hA, fun I hI d n₀ north x₀ ψ₀ se h ↦ ⟨crw4_smooth d h n₀ ψ₀, crw4_region d h n₀ ψ₀, ?_⟩⟩
  have hrc0 : 0 < Scales.rc I.P := by unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have hG : GHPtW4 I.P I.AH north x₀ se (2 * Scales.rc I.P) := crw4_ghpt h (by linarith [h.2.2.2.2.1])
  obtain ⟨hC, hH, hP⟩ := hmain I hI n₀ north x₀ ψ₀ se hG
  have hread : ∀ p ∈ ball (0 : E7) 1, se⁻¹ ^ 3 • chartReading (crEnd I d n₀ north x₀ ψ₀ se) (phiProd I.P I.AH) p =
      se⁻¹ ^ 3 • chartReading (endChartU I.P I.AH n₀ north x₀ ψ₀ se) (phiProdX I.P I.AH) p := fun p hp ↦ by
    rw [crw4_read d h n₀ ψ₀ hp]
  refine ⟨hC.congr (fun p hp ↦ hread p hp), ?_, fun p hp ↦ ?_⟩
  · rw [holderENormOn_congr_open 3 0 isOpen_ball hread]
    exact hH
  · rw [hread p hp]
    exact hP p hp

end CrudeW4
end Approx
end EinsteinSmallDiameter
