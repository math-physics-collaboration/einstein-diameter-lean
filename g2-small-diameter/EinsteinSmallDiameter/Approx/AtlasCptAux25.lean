import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Existence.SpacesLeavesAux2
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Admissible forms are stable under small perturbations

`adm_thicken`: for every `C` there are `ε > 0` and `C' > 0` such that `w + η` is admissible with constant `C'` whenever `w` is admissible
with constant `C` and `‖η‖ ≤ ε`. (Compactness of `apa5Adm C`, a closed thickening inside the open set of positive forms, and the
joint continuity of the metric `slvMet`.) Used for the positivity and the lower metric bound of `φ_app` in the late members.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace AtlasCpt25

open Existence Existence.AtlasPartsAux5

theorem slvMet_self (w : Alt 3) (v : E7) : slvMet w v v = ‖frame w v‖ ^ 2 := by
  unfold slvMet
  exact real_inner_self_eq_norm_sq _

theorem adm_thicken (C : ℝ) : ∃ ε > 0, ∃ C' : ℝ, 0 < C' ∧ ∀ w ∈ apa5Adm C, ∀ η : Alt 3, ‖η‖ ≤ ε →
    w + η ∈ apa5Adm C' := by
  have hK : IsCompact (apa5Adm C) := isCompact_admissible C
  have hP : IsOpen {w : Alt 3 | IsPositive w} := isOpen_setOf_isPositive
  have hKP : apa5Adm C ⊆ {w : Alt 3 | IsPositive w} := fun w hw ↦ hw.1
  obtain ⟨δ, hδ, hth⟩ := hK.exists_cthickening_subset_open hP hKP
  have hK' : IsCompact (cthickening δ (apa5Adm C)) := hK.cthickening
  -- continuity of the metric on `K' × sphere`
  have hcont : ContinuousOn (fun p : Alt 3 × E7 => ‖frame p.1 p.2‖ ^ 2)
      (cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1) := by
    have h1 : ContinuousOn (fun p : Alt 3 × (E7 × E7) => slvMet p.1 p.2.1 p.2.2) {p | IsPositive p.1} :=
      slv_contDiffOn_met.continuousOn
    have h2 : ContinuousOn (fun p : Alt 3 × E7 => slvMet p.1 p.2 p.2)
        (cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1) := by
      refine h1.comp (f := fun p : Alt 3 × E7 => (p.1, (p.2, p.2))) (by fun_prop) ?_
      intro p hp
      exact hth hp.1
    refine h2.congr fun p _ ↦ ?_
    exact (slvMet_self p.1 p.2).symm
  have hS : IsCompact (cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1) := hK'.prod (isCompact_sphere _ _)
  have hpos1 : ∀ p ∈ cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1, 0 < ‖frame p.1 p.2‖ ^ 2 := by
    intro p hp
    have hn : p.2 ≠ 0 := by
      intro h0
      have := hp.2
      rw [h0] at this
      simp at this
    have : 0 < ‖frame p.1 p.2‖ := norm_pos_iff.mpr (by
      intro h0; exact hn ((frame p.1).injective (by simpa using h0)))
    positivity
  rcases (cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1).eq_empty_or_nonempty with hE | hne
  · refine ⟨δ, hδ, 1, one_pos, fun w hw η hη ↦ ?_⟩
    exfalso
    have hwK : w + η ∈ cthickening δ (apa5Adm C) := by
      refine mem_cthickening_of_dist_le (w + η) w δ (apa5Adm C) hw ?_
      rw [dist_eq_norm, add_sub_cancel_left]; exact hη
    obtain ⟨v, hv⟩ : ∃ v : E7, v ∈ sphere (0 : E7) 1 :=
      ⟨E7.e 0, by
        rw [mem_sphere_zero_iff_norm]
        have := E7.norm_sq_eq (E7.e 0)
        have h1 : ∑ j, E7.coord j (E7.e 0) * E7.coord j (E7.e 0) = 1 := by simp
        rw [h1] at this
        nlinarith [norm_nonneg (E7.e 0)]⟩
    have : (w + η, v) ∈ cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1 := ⟨hwK, hv⟩
    rw [hE] at this
    exact this
  obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn hne hcont
  obtain ⟨p₁, hp₁, hmax⟩ := hS.exists_isMaxOn hne hcont
  set m := ‖frame p₀.1 p₀.2‖ ^ 2 with hm
  set M := ‖frame p₁.1 p₁.2‖ ^ 2 with hM
  have hm0 : 0 < m := hpos1 p₀ hp₀
  have hM0 : 0 < M := hpos1 p₁ hp₁
  have hbd : ∀ w ∈ cthickening δ (apa5Adm C), ∀ v : E7, m * ‖v‖ ^ 2 ≤ ‖frame w v‖ ^ 2 ∧ ‖frame w v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
    intro w hw v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ sphere (0 : E7) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']
    have hmem : (w, ‖v‖⁻¹ • v) ∈ cthickening δ (apa5Adm C) ×ˢ sphere (0 : E7) 1 := ⟨hw, hu⟩
    have h1 := hmin hmem
    have h2 := hmax hmem
    have e : ‖frame w (‖v‖⁻¹ • v)‖ ^ 2 = ‖v‖⁻¹ ^ 2 * ‖frame w v‖ ^ 2 := by
      rw [map_smul, norm_smul, mul_pow, norm_inv, norm_norm]
    simp only [mem_setOf_eq] at h1 h2
    rw [e] at h1 h2
    have hv2 : 0 < ‖v‖ ^ 2 := by positivity
    constructor
    · have : m ≤ ‖v‖⁻¹ ^ 2 * ‖frame w v‖ ^ 2 := h1
      rw [inv_pow] at this
      rw [← div_eq_inv_mul, le_div_iff₀ hv2] at this
      exact this
    · have : ‖v‖⁻¹ ^ 2 * ‖frame w v‖ ^ 2 ≤ M := h2
      rw [inv_pow] at this
      rw [← div_eq_inv_mul, div_le_iff₀ hv2] at this
      exact this
  refine ⟨δ, hδ, max m⁻¹ M, lt_max_of_lt_left (by positivity), fun w hw η hη ↦ ?_⟩
  have hwK : w + η ∈ cthickening δ (apa5Adm C) := by
    refine mem_cthickening_of_dist_le (w + η) w δ (apa5Adm C) hw ?_
    rw [dist_eq_norm, add_sub_cancel_left]; exact hη
  refine ⟨hth hwK, fun v ↦ ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (hbd _ hwK v).1
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have : (max m⁻¹ M)⁻¹ ≤ m := by simpa using inv_anti₀ (inv_pos.2 hm0) (le_max_left m⁻¹ M)
    exact this
  · exact (hbd _ hwK v).2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end AtlasCpt25
end Approx
end EinsteinSmallDiameter
