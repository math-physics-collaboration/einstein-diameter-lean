import EinsteinSmallDiameter.Approx.AtlasEndRawAux14
import EinsteinSmallDiameter.Approx.AtlasFamilyDefs

/-!
# AtlasEndRawAux15: `atlasEnd_refPhi'` (the lemma `AtlasFamilyLeavesEnd.atlasEnd_refPhi`, same statement)

`AtlasEndRawAux1–14` are copies (every declaration renamed `…G`) of `PointRefChartsAux1–2` and `Phi1RefReadingEnd1, 3–13`
with `GHPt` replaced by `GHPtG` (`AtlasEndRawAux1`): lower radius `5R₁/4 < |x₀|` instead of `2R₁ < |x₀|`, Dirac margin
`|x₀| ± x₀³ ≥ |x₀|/2` instead of `0 ≤ ±x₀³`. Changes against the originals: `u1_region` (margin `1/4`), `u1K` (`1/4`),
`u1_G0`, `u1_Gscaled` (margin hypothesis), `quad_lb`, `Vfun_bounds` (`V ≥ 1/12` for `|z|² ≥ 35/16`), `QG_upper` (`35/16`, `192`),
`end_gtn_lower`, `end_metric_lower` (compact shell from `35R₁/32`).
-/

open scoped ContDiff Manifold
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem aend_ghpt {I : ConstructionInput} {north : Bool} {x₀ : E3} {s : ℝ} (h : AEndPt I north x₀ s) :
    GHPtG I.P I.AH north x₀ s (2 * Scales.rc I.P) := by
  obtain ⟨hs, hsle, hlow, hhi, hR1, hdir⟩ := h
  have hg := I.P.gs_pos
  have hrc : 0 < Scales.rc I.P := by
    unfold Scales.rc; exact div_pos I.P.LT_pos (by norm_num)
  have hR := I.hR
  refine ⟨hs, ?_, hsle, by linarith, hdir⟩
  have h1 : I.P.gs * (5 / 4 * I.AH.R₁) < I.P.gs * ‖x₀‖ := by nlinarith
  exact lt_of_mul_lt_mul_left h1 hg.le

theorem atlasEnd_refPhi' {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      AEndPt (Is N) north x₀ s →
      RefPhi (phiProdX (Is N).P (Is N).AH) (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s) s A₀ := by
  obtain ⟨A₀, hA, hmain⟩ := Phi1RR2.phiProdX_end_mainG Yc.ah
  have hgen : ∀ (AH : AtiyahHitchinData), AH = Yc.ah → ∀ (P : Params) (n₀ : E3) (north : Bool) (x₀ : E3)
      (ψ₀ s : ℝ), GHPtG P AH north x₀ s (2 * Scales.rc P) →
        RefPhi (phiProdX P AH) (endChartU P AH n₀ north x₀ ψ₀ s) s A₀ := by
    intro AH hAH
    subst hAH
    exact hmain
  exact ⟨A₀, hA, fun N n₀ north x₀ ψ₀ s h ↦ hgen (Is N).AH (hY N) (Is N).P n₀ north x₀ ψ₀ s (aend_ghpt h)⟩

end Approx
end EinsteinSmallDiameter
