import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.ShellSplit

/-!
# AtlasMemberAux2: local comparison of two positive smooth 3-form metrics (generic)

`mem_local_compare`: for smooth pointwise positive 3-forms `u`, `w` on a manifold modelled on `E7` and a point `q₀`,
there are a neighbourhood `U` and `c > 0` with `c g_u(v,v) ≤ g_w(v,v)` on `U` (all tangent vectors `v : E7`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem amem_fi_lower (x : Alt 3) : ∃ m : ℝ, 0 < m ∧ ∀ v : E7, m * ‖v‖ ^ 2 ≤ formInner x v v := by
  set N : ℝ := ‖(((frame x).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ + 1 with hN
  have hN0 : 0 < N := by positivity
  refine ⟨(N ^ 2)⁻¹, by positivity, fun v => ?_⟩
  have h1 : ‖v‖ ≤ N * ‖(frame x) v‖ := by
    calc ‖v‖ = ‖((frame x).symm : E7 →L[ℝ] E7) ((frame x) v)‖ := by simp
      _ ≤ ‖(((frame x).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)‖ * ‖(frame x) v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ N * ‖(frame x) v‖ := by gcongr; linarith
  rw [formInner_apply, real_inner_self_eq_norm_sq, inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg v, norm_nonneg ((frame x) v)]

theorem amem_inChart_eq {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (w : TauCeti.RoughForm 𝓘₇ M ℝ 3) (q₀ : M) (z : E7) (B : E7 ≃L[ℝ] E7)
    (hB : (B : E7 →L[ℝ] E7) = mfderivWithin 𝓘₇ 𝓘₇ (extChartAt 𝓘₇ q₀).symm (Set.range 𝓘₇) z) :
    w.inChartAt q₀ z = pullAlt (B : E7 →L[ℝ] E7) (w ((extChartAt 𝓘₇ q₀).symm z)) := by
  ext v
  rw [TauCeti.RoughForm.inChartAt_apply]
  unfold pullAlt
  rw [hB]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem mem_local_compare {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]
    (u w : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hup : ∀ x, IsPositive (u x)) (hwp : ∀ x, IsPositive (w x))
    (q₀ : M) :
    ∃ U ∈ 𝓝 q₀, ∃ c : ℝ, 0 < c ∧ ∀ q ∈ U, ∀ v : E7, c * formInner (u q) v v ≤ formInner (w q) v v := by
  set e := extChartAt 𝓘₇ q₀ with he
  set z₀ := e q₀ with hz₀
  have hcont : ∀ f : TauCeti.RoughForm 𝓘₇ M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ f →
      ContinuousAt (f.inChartAt q₀) z₀ := by
    intro f hf
    have h := hf.contDiffWithinAt_inChartAt_self q₀
    have h2 : ContDiffAt ℝ ∞ (f.inChartAt q₀) z₀ := by
      have := h
      simp only [ModelWithCorners.range_eq_univ, contDiffWithinAt_univ] at this
      exact this
    exact h2.continuousAt
  have hinv : ∀ z ∈ e.target, ∃ B : E7 ≃L[ℝ] E7,
      (B : E7 →L[ℝ] E7) = mfderivWithin 𝓘₇ 𝓘₇ e.symm (Set.range 𝓘₇) z := by
    intro z hz
    obtain ⟨B0, hB⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘₇) (x := q₀) hz
    exact ⟨B0, hB⟩
  have hz0t : z₀ ∈ e.target := mem_extChartAt_target q₀
  have hψz0 : e.symm z₀ = q₀ := extChartAt_to_inv q₀
  -- the formInner of the coordinate forms
  have hpos_in : ∀ (f : TauCeti.RoughForm 𝓘₇ M ℝ 3), (∀ x, IsPositive (f x)) → ∀ z ∈ e.target,
      IsPositive (f.inChartAt q₀ z) := by
    intro f hf z hz
    obtain ⟨B, hB⟩ := hinv z hz
    rw [amem_inChart_eq f q₀ z B hB]
    exact csAux_isPositive_pullAlt (hf _) B
  have hfi : ∀ (f : TauCeti.RoughForm 𝓘₇ M ℝ 3), TauCeti.IsSmoothForm 𝓘₇ ∞ f → (∀ x, IsPositive (f x)) →
      ∀ ε > 0, ∃ δ > 0, ∀ z, dist z z₀ < δ →
        ‖formInner (f.inChartAt q₀ z) - formInner (f.inChartAt q₀ z₀)‖ < ε := by
    intro f hf hfp ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1
      (((contDiffAt_formInner (hpos_in f hfp z₀ hz0t)).continuousAt).comp (hcont f hf)) ε hε
    refine ⟨δ, hδ, fun z hz => ?_⟩
    have := h hz
    rw [dist_eq_norm] at this
    exact this
  obtain ⟨m, hm0, hm⟩ := amem_fi_lower (w.inChartAt q₀ z₀)
  set C : ℝ := ‖formInner (u.inChartAt q₀ z₀)‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨δa, hδa, ha⟩ := hfi w hw hwp (m / 2) (by positivity)
  obtain ⟨δb, hδb, hb'⟩ := hfi u hu hup 1 one_pos
  set N : Set E7 := ball z₀ (min δa δb) ∩ e.target with hNdef
  have hN : N ∈ 𝓝 z₀ := Filter.inter_mem (ball_mem_nhds _ (lt_min hδa hδb)) (extChartAt_target_mem_nhds q₀)
  have hNp : ∀ z ∈ N, ‖formInner (w.inChartAt q₀ z) - formInner (w.inChartAt q₀ z₀)‖ < m / 2 ∧
      ‖formInner (u.inChartAt q₀ z) - formInner (u.inChartAt q₀ z₀)‖ < 1 ∧ z ∈ e.target := by
    intro z hz
    have hz1 := mem_ball.1 hz.1
    have e1 := ha z (lt_of_lt_of_le hz1 (min_le_left _ _))
    have e2 := hb' z (lt_of_lt_of_le hz1 (min_le_right _ _))
    exact ⟨e1, e2, hz.2⟩
  refine ⟨e.source ∩ e ⁻¹' N, ?_, (m / 2) / C, by positivity, fun q hq v => ?_⟩
  · refine Filter.inter_mem (extChartAt_source_mem_nhds q₀) ?_
    exact (continuousAt_extChartAt q₀).preimage_mem_nhds hN
  obtain ⟨hqs, hqN⟩ := hq
  obtain ⟨hd1, hd2, hdt⟩ := hNp _ hqN
  have hback : e.symm (e q) = q := (e.left_inv hqs)
  obtain ⟨B, hB⟩ := hinv _ hdt
  set z := e q with hz
  set y : E7 := B.symm v with hy
  have hvB : v = B y := by simp [hy]
  have eu : formInner (u q) v v = formInner (u.inChartAt q₀ z) y y := by
    rw [amem_inChart_eq u q₀ z B hB, formInner_pullAlt (hup _) B, hback, hvB]
  have ew : formInner (w q) v v = formInner (w.inChartAt q₀ z) y y := by
    rw [amem_inChart_eq w q₀ z B hB, formInner_pullAlt (hwp _) B, hback, hvB]
  rw [eu, ew]
  have bound : ∀ (T T0 : E7 →L[ℝ] E7 →L[ℝ] ℝ) (y : E7), |T y y - T0 y y| ≤ ‖T - T0‖ * ‖y‖ ^ 2 := by
    intro T T0 y
    have := (T - T0).le_opNorm₂ y y
    simpa [sq, mul_assoc] using this
  have b1 := bound (formInner (u.inChartAt q₀ z)) (formInner (u.inChartAt q₀ z₀)) y
  have b2 := bound (formInner (w.inChartAt q₀ z)) (formInner (w.inChartAt q₀ z₀)) y
  have hd1' := hd1
  have hd2' := hd2
  have c1 : formInner (u.inChartAt q₀ z₀) y y ≤ ‖formInner (u.inChartAt q₀ z₀)‖ * ‖y‖ ^ 2 := by
    have := (formInner (u.inChartAt q₀ z₀)).le_opNorm₂ y y
    have h' := le_abs_self (formInner (u.inChartAt q₀ z₀) y y)
    simpa [sq, mul_assoc] using h'.trans this
  have hy2 : 0 ≤ ‖y‖ ^ 2 := by positivity
  have hup' : formInner (u.inChartAt q₀ z) y y ≤ C * ‖y‖ ^ 2 := by
    have := (abs_le.1 b1).2
    nlinarith [mul_le_mul_of_nonneg_right hd2'.le hy2]
  have hlow : (m / 2) * ‖y‖ ^ 2 ≤ formInner (w.inChartAt q₀ z) y y := by
    have := (abs_le.1 b2).1
    nlinarith [mul_le_mul_of_nonneg_right hd1'.le hy2, hm y]
  calc (m / 2) / C * formInner (u.inChartAt q₀ z) y y ≤ (m / 2) / C * (C * ‖y‖ ^ 2) := by gcongr
    _ = (m / 2) * ‖y‖ ^ 2 := by field_simp
    _ ≤ _ := hlow

end Approx
end EinsteinSmallDiameter
