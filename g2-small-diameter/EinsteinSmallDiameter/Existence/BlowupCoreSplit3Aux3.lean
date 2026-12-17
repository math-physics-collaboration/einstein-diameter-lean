import EinsteinSmallDiameter.Existence.BlowupCoreSplit3Aux1
import EinsteinSmallDiameter.Existence.BlowupEquationAux2
import EinsteinSmallDiameter.Existence.BlowupEquationAux

/-!
# Helpers of `BlowupCoreSplit3.lean` (3): convergence of the background readings in a fixed core chart
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open Models Construction ContinuousAlternatingMap
local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

/-- Convergence of the background readings in a fixed core chart: see `bcs3_bg_conv`. -/
theorem bcs3c_bg_conv (H : L2Hyps D α δ) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    {x : ∀ n, (D (i n)).M} (S : CoreSeq H i x) {φs : ℕ → ℕ} (hφs : StrictMono φs) {κl : ℝ}
    (hκ : Tendsto (fun n => (S.m (φs n)).κ) atTop (𝓝 κl)) (t₀ : EuclideanSpace ℝ (Fin 3))
    (y : H.Yc.ah.Y) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ p ∈ ball (0 : E7) (1 / 4),
      ‖((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (D (i (φs n))).φ p -
        chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl) p‖ ≤ ε ∧
      ‖fderiv ℝ (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading
          (fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))) (D (i (φs n))).φ q) p -
        fderiv ℝ (chartReading (coreChart H.models.chartY t₀ y) (phiNκ H.Yc κl)) p‖ ≤ ε := by
  intro ε hε
  set c := coreChart H.models.chartY t₀ y with hc
  have hcs : ContMDiff 𝓘₇ 𝓘₇ ∞ c := bcs1_coreChart_smooth S t₀ y
  have hcd : ∀ κ : ℝ, ContDiff ℝ 1 (chartReading c (phiNκ H.Yc κ)) := fun κ =>
    contDiff_chartReading c hcs _ ((bcs3a_smooth H.Yc κ).of_le (by simp))
  set u : E7 → Alt 3 := fun p => chartReading c (phiNκ H.Yc 1) p - chartReading c (phiNκ H.Yc 0) p
    with hu
  have hud : ContDiff ℝ 1 u := (hcd 1).sub (hcd 0)
  have hform : ∀ κ : ℝ, phiNκ H.Yc κ = phiNκ H.Yc 0 + (κ ^ 2) • (phiNκ H.Yc 1 - phiNκ H.Yc 0) :=
    fun κ => funext fun p => bcs3a_eq H.Yc κ p
  have hlin : ∀ κ p, chartReading c (phiNκ H.Yc κ) p = chartReading c (phiNκ H.Yc 0) p + κ ^ 2 • u p := by
    intro κ p
    rw [hform κ, chartReading_add, chartReading_smul, chartReading_sub]
  have hdiff : ∀ κ κ' p, chartReading c (phiNκ H.Yc κ) p - chartReading c (phiNκ H.Yc κ') p =
      (κ ^ 2 - κ' ^ 2) • u p := by
    intro κ κ' p
    rw [hlin κ, hlin κ']
    module
  -- bounds of `u`
  obtain ⟨K1, hK1⟩ := (isCompact_closedBall (0 : E7) (1 / 4)).exists_bound_of_continuousOn
    hud.continuous.continuousOn
  obtain ⟨K2, hK2⟩ := (isCompact_closedBall (0 : E7) (1 / 4)).exists_bound_of_continuousOn
    (hud.continuous_fderiv one_ne_zero).continuousOn
  set K : ℝ := max (max K1 K2) 0 with hK
  have hK0 : 0 ≤ K := le_max_right _ _
  have hKu : ∀ p ∈ ball (0 : E7) (1 / 4), ‖u p‖ ≤ K := fun p hp =>
    (hK1 p (ball_subset_closedBall hp)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hKd : ∀ p ∈ ball (0 : E7) (1 / 4), ‖fderiv ℝ u p‖ ≤ K := fun p hp =>
    (hK2 p (ball_subset_closedBall hp)).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- eventual smallness
  have hεn : Tendsto (fun n => max (H.models.ε (i (φs n))) 0) atTop (𝓝 0) := by
    have := (H.models.hε.comp (hi.comp hφs.tendsto_atTop)).max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using this
  have hκn : Tendsto (fun n => |(S.m (φs n)).κ ^ 2 - κl ^ 2| * K) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => (S.m (φs n)).κ ^ 2 - κl ^ 2) atTop (𝓝 (κl ^ 2 - κl ^ 2)) :=
      (hκ.pow 2).sub_const _
    have := (h1.abs).mul_const K
    simpa using this
  filter_upwards [hεn.eventually (Iio_mem_nhds (half_pos hε)),
    hκn.eventually (Iio_mem_nhds (half_pos hε)),
    hφs.tendsto_atTop.eventually (bcs1_eventually_inside H hi S t₀ y)] with n hn1 hn2 hn3
  obtain ⟨ht₀, hy, -⟩ := hn3
  have hY : (S.m (φs n)).chartY = H.models.chartY := S.hY (φs n)
  obtain ⟨-, -, h3⟩ := S.charts (φs n)
  obtain ⟨hΦ, hHold, -⟩ := h3 t₀ ht₀ y hy
  rw [hY] at hΦ hHold
  have hbr : coreReading (S.m (φs n)) y = chartReading c (phiNκ H.Yc (S.m (φs n)).κ) := by
    funext p
    have := bcsb_core_bridge H.Yc (S.m (φs n)) t₀ y p
    rw [hY] at this
    exact this
  rw [hbr] at hHold
  set Φ : E7 → (D (i (φs n))).M := fun q => S.Ψ (φs n) (t₀ + tProj q) (H.models.chartY y (wProj q))
    with hΦdef
  have hfd : ContDiff ℝ 1 (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading Φ (D (i (φs n))).φ q) :=
    (contDiff_chartReading Φ hΦ _ (((D (i (φs n))).smooth).of_le (by simp))).const_smul _
  intro p hp
  have hp2 : p ∈ ball (0 : E7) (1 / 2) := ball_subset_ball (by norm_num) hp
  have hE := hHold
  set e : E7 → Alt 3 := fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading Φ (D (i (φs n))).φ q -
    chartReading c (phiNκ H.Yc (S.m (φs n)).κ) q with he
  have e0 : ‖e p‖ ≤ max (H.models.ε (i (φs n))) 0 :=
    be_ofReal_le_max ((be_norm_le_holderENormOn_one (α := α) e hp2).trans hE)
  have e1 : ‖fderiv ℝ e p‖ ≤ max (H.models.ε (i (φs n))) 0 :=
    be_ofReal_le_max ((be_norm_fderiv_le_holderENormOn_one (α := α) e hp2).trans hE)
  have hκu : ‖((S.m (φs n)).κ ^ 2 - κl ^ 2) • u p‖ ≤ |(S.m (φs n)).κ ^ 2 - κl ^ 2| * K := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hKu p hp) (abs_nonneg _)
  have hκd : ‖fderiv ℝ (fun q => ((S.m (φs n)).κ ^ 2 - κl ^ 2) • u q) p‖ ≤
      |(S.m (φs n)).κ ^ 2 - κl ^ 2| * K := by
    rw [fderiv_fun_const_smul (hud.differentiable one_ne_zero p)]
    refine (ContinuousLinearMap.opNorm_smul_le (((S.m (φs n)).κ ^ 2 - κl ^ 2)) (fderiv ℝ u p)).trans ?_
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hKd p hp) (abs_nonneg _)
  constructor
  · have : ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading Φ (D (i (φs n))).φ p -
        chartReading c (phiNκ H.Yc κl) p = e p +
        ((S.m (φs n)).κ ^ 2 - κl ^ 2) • u p := by
      rw [he, ← hdiff (S.m (φs n)).κ κl p]
      simp only
      abel
    rw [this]
    calc _ ≤ ‖e p‖ + ‖((S.m (φs n)).κ ^ 2 - κl ^ 2) • u p‖ := norm_add_le _ _
      _ ≤ _ := by linarith
  · have hgd : ∀ κ, DifferentiableAt ℝ (chartReading c (phiNκ H.Yc κ)) p := fun κ =>
      ((hcd κ).differentiable one_ne_zero) p
    have h1 : fderiv ℝ e p = fderiv ℝ (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 •
        chartReading Φ (D (i (φs n))).φ q) p - fderiv ℝ (chartReading c (phiNκ H.Yc (S.m (φs n)).κ)) p :=
      fderiv_sub ((hfd.differentiable one_ne_zero) p) (hgd _)
    have h2 : fderiv ℝ (fun q => ((S.m (φs n)).κ ^ 2 - κl ^ 2) • u q) p =
        fderiv ℝ (chartReading c (phiNκ H.Yc (S.m (φs n)).κ)) p -
          fderiv ℝ (chartReading c (phiNκ H.Yc κl)) p := by
      rw [← fderiv_sub (hgd _) (hgd _)]
      congr 1
      funext q
      exact (hdiff _ _ q).symm
    have h3 := norm_sub_le_norm_sub_add_norm_sub
      (fderiv ℝ (fun q => ((D (i (φs n))).ρ (x (φs n)))⁻¹ ^ 3 • chartReading Φ (D (i (φs n))).φ q) p)
      (fderiv ℝ (chartReading c (phiNκ H.Yc (S.m (φs n)).κ)) p)
      (fderiv ℝ (chartReading c (phiNκ H.Yc κl)) p)
    rw [← h1, ← h2] at h3
    linarith

end Existence
end EinsteinSmallDiameter
