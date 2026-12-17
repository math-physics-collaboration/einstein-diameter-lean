import EinsteinSmallDiameter.Approx.PointRefCharts

/-!
# The compact-part reference charts stay in a bounded region of `r_Y`

`sblcx_cpt_bound`: for the finite atlas used by `refChart'`, the compact-part charts `cptChart` at any centre of
`{r_Y ≤ 2R₁}` and any admissible scale take values in `{r_Y ≤ R}`, `R = R(AH)`.
-/

open scoped ContDiff Manifold
open Set Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil AHEndModel Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem sblcx_cpt_bound (AH : AtiyahHitchinData) : ∃ R : ℝ, ∀ (P : Params) (q : E3 × AH.Y) (s : ℝ), 0 < s →
    ¬ (2 * AH.R₁ < AH.r q.2) → s ≤ P.gs * max 1 (AH.r q.2) →
    ∀ v ∈ ball (0 : E7) 1, AH.r (refChart' P AH q s v).2 ≤ R := by
  have h1 : ∀ i : AH.Y, ∃ B : ℝ, ∀ a ∈ closedBall (atlasC AH i) (3 * atlasρ AH i / 2),
      ‖AH.r (atlasχ AH i a)‖ ≤ B := by
    intro i
    have hρ := atlasρ_pos AH i
    have hsub : closedBall (atlasC AH i) (3 * atlasρ AH i / 2) ⊆ ball (atlasC AH i) (2 * atlasρ AH i) :=
      closedBall_subset_ball (by linarith)
    refine (isCompact_closedBall _ _).exists_bound_of_continuousOn ?_
    exact (AH.r_continuous.comp_continuousOn (atlas_smooth AH i).continuousOn).mono hsub
  choose B hB using h1
  set D := atlasOf AH with hD
  refine ⟨∑ i ∈ D.S, |B i|, fun P q s hs h hsle v hv ↦ ?_⟩
  have hgs := P.gs_pos
  have hq := D.cover q.2 (not_lt.1 h)
  set i := hq.choose with hi
  have hia := hq.choose_spec.2.choose_spec
  set a := hq.choose_spec.2.choose with ha
  have hiS := hq.choose_spec.1
  have hmax : 0 < max 1 (2 * AH.R₁) := lt_max_of_lt_left one_pos
  have hκ : 0 < cptScale P D s := by unfold cptScale; have := D.ρ0_pos; positivity
  have hκl : cptScale P D s ≤ atlasρ AH i / 2 := by
    unfold cptScale
    have h1 : s ≤ P.gs * max 1 (2 * AH.R₁) :=
      hsle.trans (mul_le_mul_of_nonneg_left (max_le_max le_rfl (not_lt.1 h)) hgs.le)
    have h2 := D.ρ0_le i hiS
    rw [div_le_iff₀ (by positivity)]
    nlinarith [D.ρ0_pos, mul_le_mul_of_nonneg_left h1 D.ρ0_pos.le]
  have e : refChart' P AH q s = cptChart P AH q.1 i a (cptScale P D s) s := by
    unfold refChart' refChart; rw [dif_neg h]
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
  have hmem : a + (cptScale P D s • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj v) ∈
      closedBall (atlasC AH i) (3 * atlasρ AH i / 2) := by
    rw [mem_closedBall]
    have ha' := mem_ball.1 hia.1
    have : dist (a + (cptScale P D s • ContinuousLinearMap.id ℝ E4 : E4 →L[ℝ] E4) (wProj v)) a ≤
        cptScale P D s := by
      rw [dist_eq_norm]
      simp only [add_sub_cancel_left, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply,
        norm_smul, Real.norm_eq_abs, abs_of_pos hκ]
      nlinarith
    calc _ ≤ dist _ a + dist a (atlasC AH i) := dist_triangle _ _ _
      _ ≤ 3 * atlasρ AH i / 2 := by linarith
  have hr : (refChart' P AH q s v).2 = atlasχ AH i (a + (cptScale P D s • ContinuousLinearMap.id ℝ E4 :
      E4 →L[ℝ] E4) (wProj v)) := by
    rw [e]; rfl
  rw [hr]
  have := hB i _ hmem
  rw [Real.norm_eq_abs] at this
  refine (le_abs_self _).trans (this.trans ((le_abs_self _).trans ?_))
  exact Finset.single_le_sum (f := fun i ↦ |B i|) (fun j _ ↦ abs_nonneg _) hiS

end SblcAux
end Approx
end EinsteinSmallDiameter
