import EinsteinSmallDiameter.Existence.BlowupFlatAuxA1
import EinsteinSmallDiameter.Existence.ThetaSmooth

open scoped ContDiff Manifold Topology
open Metric

/-!
# Helpers for `ShellBoundsLeavesLoc.lean`, part 1: `sblo_pos_close` (flat)

`sblo_pos_close_aux` is the statement of the lemma `sblo_pos_close`: positive forms near `stdPhi` (tube lemma over the
unit sphere of `Alt k` and continuity of `formNorm`, `bfA_continuousOn_formNorm`), transported by `GL(7)`-naturality.
-/

namespace EinsteinSmallDiameter
namespace Approx
open Existence

theorem sblo_aux_stdPhi_pos : IsPositive stdPhi :=
  ⟨ContinuousLinearEquiv.refl ℝ E7, by ext v; rfl⟩

/-- tube lemma step -/
theorem sblo_aux_near_std (k : ℕ) :
    ∃ δ > 0, ∀ w : Alt 3, ‖w - stdPhi‖ < δ → IsPositive w ∧ ∀ ζ : Alt k, formNorm w ζ ≤ 2 * ‖ζ‖ := by
  have : FiniteDimensional ℝ (Alt k) := Module.Finite.equiv (TauCeti.alternatingFormEquiv E7 k)
  have hcont : ContinuousOn (fun p : Alt 3 × Alt k => formNorm p.1 p.2) {p | IsPositive p.1} := by
    have := (bfA_continuousOn_formNorm (k := k)).comp (f := fun p : Alt 3 × Alt k => (p.1, p.2, p.2))
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).continuousOn (s := {p : Alt 3 × Alt k | IsPositive p.1})
      (fun p (hp : IsPositive p.1) => (hp : IsPositive (p.1, p.2, p.2).1))
    exact this
  have hopen : IsOpen {p : Alt 3 × Alt k | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  set n : Set (Alt 3 × Alt k) := {p | IsPositive p.1} ∩ {p | formNorm p.1 p.2 < 2} with hn
  have hn_open : IsOpen n := hcont.isOpen_inter_preimage hopen isOpen_Iio
  have hsub : ({stdPhi} : Set (Alt 3)) ×ˢ (sphere (0 : Alt k) 1) ⊆ n := by
    rintro ⟨w, ζ⟩ ⟨hw, hζ⟩
    simp only [Set.mem_singleton_iff] at hw
    subst hw
    refine ⟨sblo_aux_stdPhi_pos, ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [bfA_formNorm_std]
    simp at hζ ⊢; rw [hζ]; norm_num
  obtain ⟨u, v, hu, hv, hsu, htv, huv⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : Alt k) 1) hn_open hsub
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu stdPhi (hsu rfl)
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.1 isOpen_setOf_isPositive stdPhi sblo_aux_stdPhi_pos
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun w hw => ?_⟩
  have hw1 : ‖w - stdPhi‖ < δ := lt_of_lt_of_le hw (min_le_left _ _)
  have hw2 : ‖w - stdPhi‖ < δ₁ := lt_of_lt_of_le hw (min_le_right _ _)
  have hwu : w ∈ u := hball (by simpa [dist_eq_norm] using hw1)
  have hmem : ∀ ζ ∈ sphere (0 : Alt k) 1, (w, ζ) ∈ n := fun ζ hζ => huv ⟨hwu, htv hζ⟩
  have hpos : IsPositive w := hball₁ (by simpa [dist_eq_norm] using hw2)
  refine ⟨hpos, fun ζ => ?_⟩
  by_cases hz : ζ = 0
  · subst hz
    have : formNorm w (0 : Alt k) = 0 := by
      have := bfA_formNorm_smul_right (k := k) w 0 0
      simpa using this
    rw [this]; simp
  · have hn0 : 0 < ‖ζ‖ := norm_pos_iff.2 hz
    have hs : ‖ζ‖⁻¹ • ζ ∈ sphere (0 : Alt k) 1 := by
      simp [norm_smul, inv_mul_cancel₀ hn0.ne']
    have h2 := (hmem _ hs).2
    simp only [Set.mem_ofPred_eq] at h2
    have e : ζ = ‖ζ‖ • (‖ζ‖⁻¹ • ζ) := by rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
    have h3 : formNorm w ζ = ‖ζ‖ * formNorm w (‖ζ‖⁻¹ • ζ) := by
      conv_lhs => rw [e]
      rw [bfA_formNorm_smul_right, abs_of_pos hn0]
    rw [h3]
    nlinarith

theorem sblo_aux_pullAlt_add {k : ℕ} (A : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt A (a + b) = pullAlt A a + pullAlt A b := by
  ext v; simp

theorem sblo_pos_close_aux : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (w η : Alt 3), IsPositive w → formNorm w η ≤ δ₀ →
    IsPositive (w + η) ∧ (∀ ζ : Alt 3, formNorm (w + η) ζ ≤ 2 * formNorm w ζ) ∧
      ∀ ζ : Alt 4, formNorm (w + η) ζ ≤ 2 * formNorm w ζ := by
  obtain ⟨δ3, h3, H3⟩ := sblo_aux_near_std 3
  obtain ⟨δ4, h4, H4⟩ := sblo_aux_near_std 4
  refine ⟨min δ3 δ4 / 2, by positivity, fun w η hw hη => ?_⟩
  obtain ⟨A, rfl⟩ := hw
  have hη' : ‖pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η‖ ≤ min δ3 δ4 / 2 := by
    rwa [formNorm_eq] at hη
  set η' := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η with hη'def
  have hlt : ‖stdPhi + η' - stdPhi‖ < min δ3 δ4 := by
    rw [add_sub_cancel_left]; have := lt_min h3 h4; linarith
  have hb3 := H3 _ (lt_of_lt_of_le hlt (min_le_left _ _))
  have hb4 := H4 _ (lt_of_lt_of_le hlt (min_le_right _ _))
  have e1 : pullAlt (A : E7 →L[ℝ] E7) η' = η := by
    rw [hη'def, ← pullAlt_comp]
    have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
      ext v; simp
    rw [this, pullAlt_id]
  have e2 : pullAlt (A : E7 →L[ℝ] E7) stdPhi + η = pullAlt (A : E7 →L[ℝ] E7) (stdPhi + η') := by
    rw [sblo_aux_pullAlt_add, e1]
  have hpos' : IsPositive (stdPhi + η') := hb3.1
  have key : ∀ {k : ℕ} (ζ : Alt k), (∀ ξ : Alt k, formNorm (stdPhi + η') ξ ≤ 2 * ‖ξ‖) →
      formNorm (pullAlt (A : E7 →L[ℝ] E7) stdPhi + η) ζ ≤ 2 * formNorm (pullAlt (A : E7 →L[ℝ] E7) stdPhi) ζ := by
    intro k ζ hb
    have hζ : ζ = pullAlt (A : E7 →L[ℝ] E7) (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ) := by
      rw [← pullAlt_comp]
      have : ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7).comp (A : E7 →L[ℝ] E7) = ContinuousLinearMap.id ℝ E7 := by
        ext v; simp
      rw [this, pullAlt_id]
    rw [e2, formNorm_eq]
    conv_lhs => rw [hζ]
    rw [bfA_formNorm_natural hpos' A]
    exact hb _
  refine ⟨?_, fun ζ => key ζ hb3.2, fun ζ => key ζ hb4.2⟩
  rw [e2]
  exact isPositive_pullAlt hpos' A

end Approx
end EinsteinSmallDiameter
