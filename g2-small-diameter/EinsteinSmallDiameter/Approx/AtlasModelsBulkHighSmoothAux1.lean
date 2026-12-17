import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux4

/-!
# Helpers for `AtlasModelsBulkHighSmooth.lean`, part 1: planes outside the cluster are
far (`msm_infDist_all`), and the generic smoothness of the chart family `mdlPsi`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **Planes outside the cluster are far**: `dist(p, L_all) ≥ min(dist(p, L_cl), W − ‖p‖)`. -/
theorem msm_infDist_all (P : Params) (y : H) (s W : ℝ) (p : E7) :
    min (infDist p (⋃ Q ∈ mdlLcl P y s W, (Q : Set E7))) (W - ‖p‖) ≤
      infDist p (⋃ Q ∈ mdlLall P y s, (Q : Set E7)) := by
  have hne : (⋃ Q ∈ mdlLall P y s, (Q : Set E7)).Nonempty := by
    have := whx_L_nonempty P y s
    simpa [whL] using this
  rw [Metric.le_infDist hne]
  intro z hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨Q, hQ, hzQ⟩ := hz
  by_cases hc : ((Q : Set E7) ∩ closedBall 0 W).Nonempty
  · have hz' : z ∈ ⋃ Q ∈ mdlLcl P y s W, (Q : Set E7) := by
      simp only [Set.mem_iUnion]
      exact ⟨Q, ⟨hQ, hc⟩, hzQ⟩
    exact (min_le_left _ _).trans (Metric.infDist_le_dist_of_mem hz')
  · have hzW : W < ‖z‖ := by
      by_contra h
      push_neg at h
      exact hc ⟨z, hzQ, by simpa using h⟩
    refine (min_le_right _ _).trans ?_
    rw [dist_eq_norm]
    have := norm_sub_norm_le z p
    rw [norm_sub_rev] at this
    linarith

/-- **Generic smoothness of the model charts.** If every admissible centre has a flow margin `c > R_P` on its chart ball
(`‖y‖ ≤ 3/2 · rad v`: `s · dist(v + y, L_all) ≥ c`), then every `Ψ_v` is smooth. -/
theorem msm_psi_smooth (I : ConstructionInput) (p₀ : BulkCover I.D) {s : ℝ} (hs : 0 < s) (m : FlatModel) {R : ℝ}
    (hR : 0 < R)
    (hmar : ∀ v ∈ m.Adm R, ∃ c : ℝ, I.P.R < c ∧ ∀ y : E7, ‖y‖ ≤ 3 / 2 * m.rad v →
      c ≤ s * infDist (v + y) (whL I.P (bulkProj I.D p₀) s)) (v : E7) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (mdlPsi I p₀ s m R v) := by
  by_cases hv : v ∈ m.Adm R
  · intro p
    obtain ⟨c, hcR, hc⟩ := hmar v hv
    have hdpos : 0 < infDist v m.L := lt_of_lt_of_le (one_div_pos.2 hR) hv.2
    have hrad : 0 < m.rad v := by
      unfold FlatModel.rad; exact lt_min one_pos (by linarith)
    have hw : ContDiff ℝ ∞ (fun p : E7 => sqBall (m.rad v) (p - v)) :=
      (acpt_sqBall_contDiff _).comp (contDiff_id.sub contDiff_const)
    have hdom : ((1 : ℝ), mdlCentre I p₀ s v) ∈
        TauCeti.flowDomain (hVec I (s • v16 (sqBall (m.rad v) (p - v)))) := by
      have h := (whx_chart_base I p₀ s hs v (v + sqBall (m.rad v) (p - v)) c hcR (fun t ht => by
        refine hc _ ?_
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        calc t * ‖sqBall (m.rad v) (p - v)‖ ≤ 1 * ‖sqBall (m.rad v) (p - v)‖ := by
              gcongr; exact ht.2
          _ ≤ 3 / 2 * m.rad v := by rw [one_mul]; exact acpt_sqBall_norm_le hrad _)).1
      rwa [add_sub_cancel_left] at h
    have hsm := abx_chart_smoothAt I (mdlCentre I p₀ s v) s hw hdom
    have hfun : mdlPsi I p₀ s m R v =
        fun p => bulkMap I (bulkChartUp I (mdlCentre I p₀ s v) s (sqBall (m.rad v) (p - v))) := by
      funext q; simp only [mdlPsi, if_pos hv]
    rw [hfun]
    exact ((bulkMap_smooth (I := I)).contMDiffAt).comp p hsm
  · have hfun : mdlPsi I p₀ s m R v = fun _ => bulkMap I p₀ := by
      funext q; simp only [mdlPsi, if_neg hv]
    rw [hfun]
    exact contMDiff_const

end Approx
end EinsteinSmallDiameter
