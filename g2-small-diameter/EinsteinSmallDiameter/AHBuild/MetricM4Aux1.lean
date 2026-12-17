import EinsteinSmallDiameter.AHBuild.Defs

/-!
# Lemma M4: the unit ball of a positive definite form on `E4` is bounded
-/

open scoped Manifold
open Bornology Bundle
open EinsteinSmallDiameter.Construction

namespace EinsteinSmallDiameter.AHBuild.MetricM4

/-- A positive definite bilinear form on `E4` is coercive (compactness of the unit sphere). -/
theorem exists_coercive (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) (hpos : ∀ v : E4, v ≠ 0 → 0 < B v v) :
    ∃ m : ℝ, 0 < m ∧ ∀ v : E4, m * ‖v‖ ^ 2 ≤ B v v := by
  have : Nontrivial E4 := inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 4)))
  have hne : (Metric.sphere (0 : E4) 1).Nonempty := by
    obtain ⟨w, hw⟩ := exists_ne (0 : E4)
    refine ⟨‖w‖⁻¹ • w, ?_⟩
    have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  have hcont : Continuous fun v : E4 => B v v :=
    Continuous.clm_apply B.continuous continuous_id
  obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : E4) 1).exists_isMinOn hne hcont.continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hu0 : u ≠ 0 := by
    intro h
    rw [h] at hu1
    simp at hu1
  refine ⟨B u u, hpos u hu0, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw : ‖(‖v‖⁻¹ • v)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hmin' : B u u ≤ B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      hmin (by simpa using hw)
    have hv' : B v v = ‖v‖ ^ 2 * B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
      simp only [map_smul, smul_apply,smul_eq_mul]
      field_simp
    rw [hv']
    nlinarith [sq_nonneg ‖v‖]

theorem isVonNBounded_of_pos (B : E4 →L[ℝ] E4 →L[ℝ] ℝ) (hpos : ∀ v : E4, v ≠ 0 → 0 < B v v) :
    IsVonNBounded ℝ {v : E4 | B v v < 1} := by
  obtain ⟨m, hm, h⟩ := exists_coercive B hpos
  refine (NormedSpace.isVonNBounded_ball ℝ E4 (Real.sqrt (1 / m))).subset ?_
  intro v hv
  replace hv : B v v < 1 := hv
  rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hm]
  linarith [h v]

/-- The form used for `bilY`, with positivity as hypothesis (M3). -/
theorem restrict_isVonNBounded (y : ↥Yset)
    (hpos : ∀ v : TangentSpace 𝓘(ℝ, E4) y, v ≠ 0 →
      0 < TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E4)) (fun x => gField x)
        Yset y v v) :
    IsVonNBounded ℝ {v : TangentSpace 𝓘(ℝ, E4) y |
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (I := 𝓘(ℝ, E4)) (fun x => gField x)
        Yset y v v < 1} :=
  isVonNBounded_of_pos (gField (y : E4)) (fun v hv => hpos v hv)

end EinsteinSmallDiameter.AHBuild.MetricM4
