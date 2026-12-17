import EinsteinSmallDiameter.Approx.AtlasCptAux7

/-!
# Core compact pieces: a good normalised chart around every point of `Y`

`acpt_point_chart`: around `y ∈ Y` (in the source of `extChartAt yc`) there is a normaliser `A` and a radius `δ` such that on `B̄(0, δ)`
the chart `z ↦ (extChartAt yc).symm (zc + A z)` stays in the chart target, moves `r_Y` by less than `η`, has metric in `[½, 2]` and
`C³`-bounded readings of the triple `W`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Phi1RR2

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_point_chart (AH : AtiyahHitchinData) (yc y : AH.Y) (hy : y ∈ (extChartAt 𝓘₄ yc).source)
    {η : ℝ} (hη : 0 < η) :
    ∃ A : E4 ≃L[ℝ] E4, ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      (extChartAt 𝓘₄ yc).symm (extChartAt 𝓘₄ yc y + A 0) = y ∧
      ∀ z ∈ closedBall (0 : E4) δ,
        extChartAt 𝓘₄ yc y + A z ∈ (extChartAt 𝓘₄ yc).target ∧
        |AH.r ((extChartAt 𝓘₄ yc).symm (extChartAt 𝓘₄ yc y + A z)) - AH.r y| < η ∧
        (∀ w : E4, (1 / 2) * ‖w‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄
            (fun z : E4 => (extChartAt 𝓘₄ yc).symm (extChartAt 𝓘₄ yc y + A z)) z w‖ ^ 2 ∧
          ‖mfderiv 𝓘₄ 𝓘₄ (fun z : E4 => (extChartAt 𝓘₄ yc).symm (extChartAt 𝓘₄ yc y + A z)) z w‖ ^ 2 ≤
            2 * ‖w‖ ^ 2) ∧
        ∀ i : Fin 3, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (cptWReadG AH
          (fun z : E4 => (extChartAt 𝓘₄ yc).symm (extChartAt 𝓘₄ yc y + A z)) i) z‖ ≤ C := by
  set zc := extChartAt 𝓘₄ yc y with hzc
  have hz : zc ∈ (extChartAt 𝓘₄ yc).target := (extChartAt 𝓘₄ yc).map_source hy
  obtain ⟨A, hA⟩ := acpt_normaliser AH yc zc hz
  set f : E4 → AH.Y := fun z => (extChartAt 𝓘₄ yc).symm (zc + A z) with hf
  set U : Set E4 := {z | zc + A z ∈ (extChartAt 𝓘₄ yc).target} with hU
  have hUo : IsOpen U :=
    (isOpen_extChartAt_target (I := 𝓘₄) yc).preimage (continuous_const.add A.continuous)
  have h0U : (0 : E4) ∈ U := by simpa [hU] using hz
  have hsm : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U :=
    (contMDiffOn_extChartAt_symm yc).comp
      (contDiff_const.add A.contDiff).contMDiff.contMDiffOn (fun z hz => hz)
  have hf0 : f 0 = y := by
    simp only [hf, map_zero, add_zero, hzc]
    exact (extChartAt 𝓘₄ yc).left_inv hy
  obtain ⟨δ1, hδ1, hsub1, hmet⟩ := acpt_metric_near AH f hUo hsm h0U (by
    intro w; exact hA w)
  -- control of r_Y
  have hrc : ContinuousAt (fun z => AH.r (f z)) 0 :=
    AH.r_continuous.continuousAt.comp ((hsm.continuousOn.continuousAt (hUo.mem_nhds h0U)))
  obtain ⟨δ2, hδ2, hr2⟩ := Metric.continuousAt_iff.1 hrc η hη
  refine ⟨A, min δ1 (δ2 / 2), lt_min hδ1 (by linarith), ?_⟩
  have hsubm : closedBall (0 : E4) (min δ1 (δ2 / 2)) ⊆ U :=
    (closedBall_subset_closedBall (min_le_left _ _)).trans hsub1
  obtain ⟨C, hC0, hC⟩ := acpt_wread_bound AH f hUo hsm hsubm
  refine ⟨C, hC0, hf0, fun z hzb => ?_⟩
  have hzU : z ∈ U := hsubm hzb
  refine ⟨hzU, ?_, hmet z ((closedBall_subset_closedBall (min_le_left _ _)) hzb), fun i j hj => hC i z hzb j hj⟩
  have hd : dist z 0 < δ2 := by
    rw [dist_zero_right]
    exact lt_of_le_of_lt ((mem_closedBall_zero_iff.1 hzb).trans (min_le_right _ _)) (by linarith)
  have := hr2 hd
  rw [Real.dist_eq, hf0] at this
  exact this

end Approx
end EinsteinSmallDiameter
