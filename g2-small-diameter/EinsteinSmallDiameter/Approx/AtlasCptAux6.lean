import EinsteinSmallDiameter.Approx.AtlasCptAux5
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux3

/-!
# Core compact pieces: continuity of the metric and of the `W`-readings in a general chart

Generalisations of `Phi1RR2.tangent_cont`, `ynorm_cont`, `ycoef_contDiffOn` from the atlas charts `atlasχ` to an arbitrary chart
`f : E4 → Y` that is smooth on an open set `U`, and the uniform metric clause near the centre of a normalised chart.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Phi1RR2

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_tangent_cont (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) :
    ContinuousOn (fun x : E4 × E4 ↦
      (⟨f x.1, (mfderiv 𝓘₄ 𝓘₄ f x.1) x.2⟩ : TotalSpace E4 (TangentSpace 𝓘₄ : AH.Y → Type _)))
      (U ×ˢ Set.univ) := by
  have H := hf.continuousOn_tangentMapWithin (n := ∞) (by simp) hU.uniqueMDiffOn
  have hg : Continuous (fun x : E4 × E4 ↦ ((tangentBundleModelSpaceHomeomorph 𝓘₄).symm (x.1, x.2) :
      TangentBundle 𝓘₄ E4)) := (tangentBundleModelSpaceHomeomorph 𝓘₄).symm.continuous
  have := H.comp hg.continuousOn (fun x (hx : x ∈ U ×ˢ Set.univ) ↦ hx.1)
  refine this.congr (fun x (hx : x ∈ U ×ˢ Set.univ) ↦ ?_)
  have h1 := mfderivWithin_of_isOpen (I := 𝓘₄) (I' := 𝓘₄) (f := f) hU hx.1
  show _ = (⟨f x.1, (mfderivWithin 𝓘₄ 𝓘₄ f U x.1) x.2⟩ : TotalSpace E4 (TangentSpace 𝓘₄ : AH.Y → Type _))
  rw [h1]

theorem acpt_ynorm_cont (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) :
    ContinuousOn (fun x : E4 × E4 ↦ ‖(mfderiv 𝓘₄ 𝓘₄ f x.1) x.2‖ ^ 2) (U ×ˢ Set.univ) := by
  have h := ContinuousOn.inner_bundle (F := E4) (E := (TangentSpace 𝓘₄ : AH.Y → Type _))
    (b := fun x : E4 × E4 ↦ f x.1)
    (v := fun x ↦ (mfderiv 𝓘₄ 𝓘₄ f x.1) x.2) (w := fun x ↦ (mfderiv 𝓘₄ 𝓘₄ f x.1) x.2)
    (acpt_tangent_cont AH f hU hf) (acpt_tangent_cont AH f hU hf)
  refine h.congr (fun x _ ↦ ?_)
  exact (real_inner_self_eq_norm_sq _).symm

/-- Uniform `[½, 2]` metric clause near the centre of a chart that is an isometry at `0`. -/
theorem acpt_metric_near (AH : AtiyahHitchinData) (f : E4 → AH.Y) {U : Set E4} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘₄ 𝓘₄ ∞ f U) (h0 : (0 : E4) ∈ U)
    (hn : ∀ w : E4, ‖mfderiv 𝓘₄ 𝓘₄ f 0 w‖ = ‖w‖) :
    ∃ δ > 0, closedBall (0 : E4) δ ⊆ U ∧ ∀ z ∈ closedBall (0 : E4) δ, ∀ w : E4,
      (1 / 2) * ‖w‖ ^ 2 ≤ ‖mfderiv 𝓘₄ 𝓘₄ f z w‖ ^ 2 ∧ ‖mfderiv 𝓘₄ 𝓘₄ f z w‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
  obtain ⟨δ0, hδ0, hsub⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hsub' : closedBall (0 : E4) (δ0 / 2) ⊆ U := (closedBall_subset_ball (by linarith)).trans hsub
  have hK : IsCompact (closedBall (0 : E4) (δ0 / 2) ×ˢ sphere (0 : E4) 1) :=
    (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hc := (acpt_ynorm_cont AH f hU hf).mono
    (fun x (hx : x ∈ closedBall (0 : E4) (δ0 / 2) ×ˢ sphere (0 : E4) 1) => (⟨hsub' hx.1, trivial⟩ : x ∈ U ×ˢ Set.univ))
  have hu := hK.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ', hδ', hδ''⟩ := hu (1 / 2) (by norm_num)
  refine ⟨min (δ0 / 2) (δ' / 2), lt_min (by linarith) (by linarith), ?_, fun z hz w => ?_⟩
  · exact (closedBall_subset_closedBall (min_le_left _ _)).trans hsub'
  · have hz1 : ‖z‖ ≤ δ0 / 2 := (mem_closedBall_zero_iff.1 hz).trans (min_le_left _ _)
    have hz2 : ‖z‖ ≤ δ' / 2 := (mem_closedBall_zero_iff.1 hz).trans (min_le_right _ _)
    by_cases hw : w = 0
    · subst hw
      have h0' : (mfderiv 𝓘₄ 𝓘₄ f z) (0 : E4) = 0 := (mfderiv 𝓘₄ 𝓘₄ f z).map_zero
      rw [h0']
      simp
    have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw
    set u : E4 := ‖w‖⁻¹ • w with hu_def
    have hus : u ∈ sphere (0 : E4) 1 := by
      rw [mem_sphere_zero_iff_norm, hu_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnw.ne']
    have hd := hδ'' (z, u) ⟨mem_closedBall_zero_iff.2 hz1, hus⟩ (0, u)
      ⟨mem_closedBall_self (by linarith), hus⟩ (by
        show max (dist z 0) (dist u u) < δ'
        rw [dist_self, dist_zero_right]
        exact lt_of_le_of_lt (max_le hz2 (by linarith)) (by linarith))
    have hq : |‖mfderiv 𝓘₄ 𝓘₄ f z u‖ ^ 2 - 1| < 1 / 2 := by
      have h1 := hd
      simp only [Real.dist_eq] at h1
      rwa [hn u, mem_sphere_zero_iff_norm.1 hus, one_pow] at h1
    have hwu : w = ‖w‖ • u := by rw [hu_def, smul_smul, mul_inv_cancel₀ hnw.ne', one_smul]
    have hm : ‖mfderiv 𝓘₄ 𝓘₄ f z w‖ ^ 2 = ‖w‖ ^ 2 * ‖mfderiv 𝓘₄ 𝓘₄ f z u‖ ^ 2 := by
      have hs : (mfderiv 𝓘₄ 𝓘₄ f z) w = ‖w‖ • (mfderiv 𝓘₄ 𝓘₄ f z) u := by
        conv_lhs => rw [hwu]
        exact (mfderiv 𝓘₄ 𝓘₄ f z).map_smul _ _
      rw [hs, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos hnw]
    rw [hm]
    have := abs_lt.1 hq
    constructor <;> nlinarith [sq_nonneg ‖w‖]

end Approx
end EinsteinSmallDiameter
