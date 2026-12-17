import EinsteinSmallDiameter.Approx.VolumeCoreAux3

/-! Helpers for `VolumeCore` (V4): the chart parametrisation `f x = (tProj x, κ (wProj x))` of the core cover. -/

open MeasureTheory Set Filter Bundle
open scoped ENNReal Manifold Topology ContDiff

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The parametrisation `x ↦ (x_N, κ(x_Y))` of the core cover (junk `q0` where `g_s r_Y(κ x_Y) ≥ r₁`). -/
noncomputable def vcaf (P : Params) (AH : AtiyahHitchinData) (κ : E4 → AH.Y) (q0 : CoreCover P AH) (x : E7) :
    CoreCover P AH := by
  classical
  exact if h : P.gs * AH.r (κ (wProj x)) < P.r1 then ⟨rawChart AH 0 tProj κ x, h⟩ else q0

theorem vcaf_val (P : Params) (AH : AtiyahHitchinData) (κ : E4 → AH.Y) (q0 : CoreCover P AH) (x : E7)
    (h : P.gs * AH.r (κ (wProj x)) < P.r1) : ((vcaf P AH κ q0 x : CoreCover P AH) : E3 × AH.Y) =
      rawChart AH 0 tProj κ x := by
  simp only [vcaf, dif_pos h]

theorem vcaf_eventually (P : Params) (AH : AtiyahHitchinData) (κ : E4 → AH.Y) (q0 : CoreCover P AH) (x : E7)
    (hκ : ContMDiffAt 𝓘₄ 𝓘₄ ∞ κ (wProj x)) (h : P.gs * AH.r (κ (wProj x)) < P.r1) :
    ∀ᶠ y in 𝓝 x, ((vcaf P AH κ q0 y : CoreCover P AH) : E3 × AH.Y) = rawChart AH 0 tProj κ y := by
  have hc : ContinuousAt (fun y : E7 => P.gs * AH.r (κ (wProj y))) x :=
    continuousAt_const.mul (AH.r_continuous.continuousAt.comp
      (hκ.continuousAt.comp (wProj.continuous.continuousAt)))
  filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
  exact vcaf_val P AH κ q0 y hy

theorem vcaf_contMDiffAt (P : Params) (AH : AtiyahHitchinData) (κ : E4 → AH.Y) (q0 : CoreCover P AH) (x : E7)
    (hκ : ContMDiffAt 𝓘₄ 𝓘₄ ∞ κ (wProj x)) (h : P.gs * AH.r (κ (wProj x)) < P.r1) :
    ContMDiffAt 𝓘₇ 𝓘₇ ∞ (vcaf P AH κ q0) x := by
  rw [← ContMDiffAt.subtypeVal_comp_iff (coreCoverOpens P AH)]
  refine ContMDiffAt.congr_of_eventuallyEq (rawChart_contMDiffAt AH 0 tProj κ x hκ) ?_
  exact (vcaf_eventually P AH κ q0 x hκ h).mono fun y hy => hy

theorem vcaf_mfderiv (P : Params) (AH : AtiyahHitchinData) (κ : E4 → AH.Y) (q0 : CoreCover P AH) (x : E7)
    (hκ : ContMDiffAt 𝓘₄ 𝓘₄ ∞ κ (wProj x)) (h : P.gs * AH.r (κ (wProj x)) < P.r1) (v : E7) :
    mfderiv 𝓘₇ 𝓘₇ (vcaf P AH κ q0) x v =
      e37 (tProj v, (show E4 →L[ℝ] E4 from mfderiv 𝓘₄ 𝓘₄ κ (wProj x)) (wProj v)) := by
  have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply (J := 𝓘₇) (I := 𝓘₇)
    (U := coreCoverOpens P AH) (f := vcaf P AH κ q0) (x := x) v
  have h2 : mfderiv 𝓘₇ 𝓘₇ ((Subtype.val : CoreCover P AH → E3 × AH.Y) ∘ vcaf P AH κ q0) x =
      mfderiv 𝓘₇ 𝓘₇ (rawChart AH 0 tProj κ) x :=
    Filter.EventuallyEq.mfderiv_eq (vcaf_eventually P AH κ q0 x hκ h)
  have h3 := rawChart_mfderiv AH 0 tProj κ x v hκ
  rw [← h1, h2]
  exact h3

end Approx
end EinsteinSmallDiameter
