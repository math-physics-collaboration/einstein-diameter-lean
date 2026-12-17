import EinsteinSmallDiameter.Approx.VolumeAux1
import EinsteinSmallDiameter.Approx.VolumeDefs

/-!
# Proof of `kernel_volume_of_parts` (named `kernel_volume_of_parts_proof`, imported by `ReducedSplit`).
`ReducedSplit.kernel_volume_of_parts` is a one-line reference.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil
variable {Is : ℕ → ConstructionInput}

theorem kernel_volume_of_parts_proof (hI : FamilyScales Is) (Sf : SolFamily Is) (h1 : VolLowerSpec hI Sf)
    (h2 : VolCoreSpec hI Sf) (h3 : VolBulkSpec hI Sf) :
    ∃ C : ℝ, ∀ k, ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      Models.normVol (Sf.datum hI k) {z | (Sf.datum hI k).ρ z.ofWithMetric ≤ σ * (Sf.datum hI k).Lb} ≤
        ENNReal.ofReal (C * σ ^ 2) := by
  obtain ⟨c, k₁, hc, hv1⟩ := h1
  obtain ⟨C2, k₂, hv2⟩ := h2
  obtain ⟨C3, k₃, hv3⟩ := h3
  have hsc := (fam_scales hI Sf).gs_LT
  obtain ⟨k₄, hk₄⟩ := (hsc.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 4 by norm_num))).exists_forall_of_atTop
  set k₀ := max (max k₁ k₂) (max k₃ k₄) with hk₀
  set A := max C2 0
  set B := max C3 0
  refine ⟨max 1 ((A + B) / c) + ∑ k ∈ Finset.range k₀, ((Sf.datum hI k).Lb / (Sf.datum hI k).gs) ^ 2, ?_⟩
  intro k σ hσ
  have hS : 0 ≤ ∑ k ∈ Finset.range k₀, ((Sf.datum hI k).Lb / (Sf.datum hI k).gs) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  set D := Sf.datum hI k with hD
  have hn : ∀ S, Models.normVol D S = (rvol D Set.univ)⁻¹ * rvol D S := by
    intro S; simp [Models.normVol, rvol, Measure.smul_apply]
  rw [hn]
  have hgs := D.gs_pos
  have LTp : 0 < D.LT := lt_trans hgs D.gs_lt
  have hLb : D.gs < D.Lb := lt_trans D.gs_lt D.LT_lt
  by_cases hk : k₀ ≤ k
  · have hk1 : k₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
    have hk2 : k₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
    have hk3 : k₃ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk4 : k₄ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hq := hk₄ k hk4
    have h4 : 4 * D.gs ≤ D.LT := by
      have hLT : 0 < D.LT := lt_trans hgs D.gs_lt
      rw [div_lt_iff₀ hLT] at hq
      linarith
    have := vol1_late (TauCeti.riemannianVolume 𝓘(ℝ, E7) (TauCeti.WithMetric (Assembly.formMetric D))) (fun z : TauCeti.WithMetric (Assembly.formMetric D) ↦ D.r z.ofWithMetric)
      D.gs D.LT D.Lb c A B hgs h4 D.LT_lt hc (le_max_right _ _) (le_max_right _ _)
      (by have h := hv1 k hk1; unfold volRef at h; exact h)
      (fun t ht1 ht2 ↦ by
        refine (hv2 k hk2 t ht1 ht2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hq : 0 ≤ D.gs * t ^ 3 * D.LT * D.Lb ^ 2 := by
          have : 0 < t := lt_of_lt_of_le hgs ht1
          have := LTp; positivity
        calc C2 * D.gs * t ^ 3 * D.LT * D.Lb ^ 2 = C2 * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2) := by ring
          _ ≤ A * (D.gs * t ^ 3 * D.LT * D.Lb ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq
          _ = _ := by ring)
      (fun t ht1 ht2 ↦ by
        refine (hv3 k hk3 t ht1 ht2).trans (ENNReal.ofReal_le_ofReal ?_)
        have hq : 0 ≤ (t / D.Lb) ^ 2 * volRef D := by
          have := LTp; have := D.gs_pos; unfold volRef; positivity
        calc C3 * (t / D.Lb) ^ 2 * volRef D = C3 * ((t / D.Lb) ^ 2 * volRef D) := by ring
          _ ≤ B * ((t / D.Lb) ^ 2 * volRef D) := mul_le_mul_of_nonneg_right (le_max_left _ _) hq
          _ = _ := by unfold volRef; ring)
      σ hσ
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [sq_nonneg σ]
  · push_neg at hk
    have := vol1_early (TauCeti.riemannianVolume 𝓘(ℝ, E7) (TauCeti.WithMetric (Assembly.formMetric D))) (fun z : TauCeti.WithMetric (Assembly.formMetric D) ↦ D.r z.ofWithMetric)
      D.gs D.Lb hgs hLb σ hσ
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    have hm : k ∈ Finset.range k₀ := Finset.mem_range.mpr hk
    have := Finset.single_le_sum (f := fun k ↦ ((Sf.datum hI k).Lb / (Sf.datum hI k).gs) ^ 2)
      (fun _ _ ↦ by positivity) hm
    nlinarith [sq_nonneg σ, le_max_left 1 ((A + B) / c)]

end Approx
end EinsteinSmallDiameter
