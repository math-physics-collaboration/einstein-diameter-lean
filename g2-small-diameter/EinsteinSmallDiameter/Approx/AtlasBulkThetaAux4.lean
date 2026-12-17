import EinsteinSmallDiameter.Approx.AtlasBulkThetaAux2
import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.Operators

/-!
# Bulk atlas, fibre part: radial decomposition of the reading of a smooth `1`-form (generic manifold)

For a map `Φ : ℝ⁷ → M`, smooth on `B(0, r)`, and a smooth `1`-form `u` on `M` with `u(dΦ_y y) = ℓ(y)` on the ball,
`Φ^*u = ℓ + ∫₀¹ t ι_x (Φ^* du)_{tx} dt`.
-/

open scoped ContDiff Manifold Topology
open Set Filter MeasureTheory intervalIntegral Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx

open Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

theorem abt_reading_contDiffAt (Φ : E7 → M) {z : E7} (hΦ : ContMDiffAt 𝓘₇ 𝓘₇ 2 Φ z)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ 1) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) :
    ContDiffAt ℝ 1 (chartReading Φ u) z := by
  have hsec := (hu.contMDiff (Φ z))
  have hpull := ContMDiffAt.mpullback_form hsec hΦ (by norm_num)
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u = chartReading Φ u := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  rw [hmp] at hpull
  haveI : IsManifold 𝓘₇ 1 E7 := inferInstance
  have h := TauCeti.RoughForm.contDiffWithinAt_range_inChartAt_of_contMDiffAt (I := 𝓘₇) (M := E7) (φ := (chartReading Φ u : TauCeti.RoughForm 𝓘₇ E7 ℝ 1)) hpull
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := 1)
      (chartReading Φ u) z = chartReading Φ u := by
    funext w; exact model_inChartAt_k (chartReading Φ u) z w
  rw [this] at h
  simp at h
  exact contDiffWithinAt_univ.1 h


theorem abt_reading_extDeriv (Φ : E7 → M) {z : E7} (hΦ : ContMDiffAt 𝓘₇ 𝓘₇ 2 Φ z)
    (u : TauCeti.RoughForm 𝓘₇ M ℝ 1) (hu : TauCeti.IsSmoothForm 𝓘₇ 1 u) :
    chartReading Φ (TauCeti.mextDeriv u) z = extDeriv (chartReading Φ u) z := by
  have h1 := TauCeti.mpullback_mextDeriv_at (I := 𝓘₇) (I' := 𝓘₇) hΦ
    ((TauCeti.isSmoothForm_def 1 u).mp hu (Φ z))
  have h2 : chartReading Φ u = TauCeti.mpullback 𝓘₇ 𝓘₇ Φ u := by
    funext q; ext v; exact (TauCeti.mpullback_apply Φ u q v).symm
  have h3 : chartReading Φ (TauCeti.mextDeriv u) z =
      TauCeti.mpullback 𝓘₇ 𝓘₇ Φ (TauCeti.mextDeriv u) z := by
    ext v; exact (TauCeti.mpullback_apply Φ _ z v).symm
  rw [h3, h1, h2, TauCeti.mextDeriv_eq_extDeriv]

/-- **Radial decomposition of the reading of a `1`-form.** -/
theorem abt_reading_decomp (Φ : E7 → M) {r : ℝ} (hΦ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Φ (ball 0 r))
    (u : TauCeti.RoughForm 𝓘₇ M ℝ 1) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) (ℓ : E7 →L[ℝ] ℝ)
    (hrad : ∀ y ∈ ball (0 : E7) r, u (Φ y) ![mfderiv 𝓘₇ 𝓘₇ Φ y y] = ℓ y) {x : E7} (hx : x ∈ ball (0 : E7) r)
    (ξ : E7) :
    chartReading Φ u x ![ξ] = ℓ ξ +
      (abtBeta abtIota (chartReading Φ (TauCeti.mextDeriv u)) x) ![ξ] := by
  have hstar : ∀ x ∈ ball (0 : E7) r, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ ball (0 : E7) r := by
    intro x hx t ht
    rw [mem_ball_zero_iff] at *
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    nlinarith [norm_nonneg x, ht.2]
  have hu1 : TauCeti.IsSmoothForm 𝓘₇ 1 u := hu.of_le (by simp)
  have hc2 : ∀ y ∈ ball (0 : E7) r, ContMDiffAt 𝓘₇ 𝓘₇ 2 Φ y := fun y hy =>
    ((hΦ y hy).contMDiffAt (isOpen_ball.mem_nhds hy)).of_le (by simp)
  have hα : ContDiffOn ℝ 1 (chartReading Φ u) (ball 0 r) := fun y hy =>
    (abt_reading_contDiffAt Φ (hc2 y hy) u hu1).contDiffWithinAt
  have hrad' : ∀ y ∈ ball (0 : E7) r, chartReading Φ u y ![y] = ℓ y := by
    intro y hy
    rw [← hrad y hy]
    unfold chartReading
    show (u (Φ y)) (fun i => mfderiv 𝓘₇ 𝓘₇ Φ y (![y] i)) = _
    congr 1
    funext i; fin_cases i; rfl
  have key := abt_radial_alt isOpen_ball hstar hα ℓ hrad' hx ξ
  have hG : ∀ y ∈ ball (0 : E7) r, chartReading Φ (TauCeti.mextDeriv u) y = extDeriv (chartReading Φ u) y :=
    fun y hy => abt_reading_extDeriv Φ (hc2 y hy) u hu1
  have hGc : ContinuousOn (fun y => extDeriv (chartReading Φ u) y) (ball 0 r) := by
    have h1 : ContinuousOn (fderiv ℝ (chartReading Φ u)) (ball 0 r) :=
      hα.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ).continuous.comp_continuousOn h1
  have e1 := abtBeta_apply hstar hGc hx ξ
  have e2 : abtBeta abtIota (chartReading Φ (TauCeti.mextDeriv u)) x =
      abtBeta abtIota (fun y => extDeriv (chartReading Φ u) y) x := by
    unfold abtBeta
    refine integral_congr (fun t ht => ?_)
    rw [uIcc_of_le zero_le_one] at ht
    simp only
    rw [hG _ (hstar x hx t ht)]
  rw [e2, e1, key]

end

end Approx
end EinsteinSmallDiameter
