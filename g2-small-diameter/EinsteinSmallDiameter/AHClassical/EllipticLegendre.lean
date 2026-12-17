import EinsteinSmallDiameter.AHClassical.EllipticLeaves1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace EinsteinSmallDiameter.AHClassical

open Real
open scoped ContDiff

theorem ellLeg_pos {k : ℝ} (hk : |k| < 1) (θ : ℝ) : 0 < 1 - k ^ 2 * sin θ ^ 2 := by
  have h1 : k ^ 2 < 1 := by
    have := sq_lt_one_iff_abs_lt_one k |>.mpr hk; exact this
  have h2 : sin θ ^ 2 ≤ 1 := sin_sq_le_one θ
  nlinarith [sq_nonneg k, sq_nonneg (sin θ)]

theorem ellLeg_cont {k : ℝ} (hk : |k| < 1) :
    Continuous fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2) := by fun_prop

theorem ellLeg_sqrt_pos {k : ℝ} (hk : |k| < 1) (θ : ℝ) : 0 < Real.sqrt (1 - k ^ 2 * sin θ ^ 2) :=
  Real.sqrt_pos.mpr (ellLeg_pos hk θ)

theorem ellLeg_ii_inv {k : ℝ} (hk : |k| < 1) :
    IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) MeasureTheory.volume 0 (π / 2) := by
  apply Continuous.intervalIntegrable
  exact continuous_const.div (ellLeg_cont hk) (fun θ => (ellLeg_sqrt_pos hk θ).ne')

theorem ellLeg_ii_id {k : ℝ} (hk : |k| < 1) :
    IntervalIntegrable (fun θ : ℝ => Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) MeasureTheory.volume 0 (π / 2) :=
  (ellLeg_cont hk).intervalIntegrable _ _

theorem ellLeg_ii_cube {k : ℝ} (hk : |k| < 1) :
    IntervalIntegrable (fun θ : ℝ => 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3) MeasureTheory.volume 0 (π / 2) := by
  apply Continuous.intervalIntegrable
  exact continuous_const.div ((ellLeg_cont hk).pow 3) (fun θ => (pow_pos (ellLeg_sqrt_pos hk θ) 3).ne')

theorem ellLeg_sq {k : ℝ} (hk : |k| < 1) (θ : ℝ) :
    Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 2 = 1 - k ^ 2 * sin θ ^ 2 :=
  Real.sq_sqrt (ellLeg_pos hk θ).le

theorem ellK_hasDerivAt' {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    HasDerivAt ellipticK
      ((ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2))) k := by
  have hk : |k| < 1 := by rw [abs_of_pos h0]; exact h1
  have h := ellK_hasDerivAt_integral hk
  convert h using 1
  have hpt : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2),
      k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3
        = k⁻¹ * (1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2) ^ 3 - 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) := by
    intro θ _
    have hp := ellLeg_sqrt_pos hk θ
    have hs := ellLeg_sq hk θ
    field_simp
    nlinarith [hs]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ellLeg_ii_cube hk) (ellLeg_ii_inv hk), ellK_integral_inv_cube hk]
  have hq : (1 - k ^ 2) ≠ 0 := by nlinarith
  unfold ellipticK
  field_simp

theorem ellE_hasDerivAt' {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    HasDerivAt ellipticE ((ellipticE k - ellipticK k) / k) k := by
  have hk : |k| < 1 := by rw [abs_of_pos h0]; exact h1
  have h := ellE_hasDerivAt_integral hk
  convert h using 1
  have hpt : ∀ θ ∈ Set.uIcc (0:ℝ) (π / 2),
      -(k * sin θ ^ 2 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2))
        = k⁻¹ * (Real.sqrt (1 - k ^ 2 * sin θ ^ 2) - 1 / Real.sqrt (1 - k ^ 2 * sin θ ^ 2)) := by
    intro θ _
    have hp := ellLeg_sqrt_pos hk θ
    have hs := ellLeg_sq hk θ
    field_simp
    nlinarith [hs]
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (ellLeg_ii_id hk) (ellLeg_ii_inv hk)]
  unfold ellipticK ellipticE
  field_simp

theorem ellKE_contDiffOn' :
    ContDiffOn ℝ ∞ ellipticK (Set.Ioo 0 1) ∧ ContDiffOn ℝ ∞ ellipticE (Set.Ioo 0 1) := by
  have key : ∀ n : ℕ, ContDiffOn ℝ n ellipticK (Set.Ioo 0 1) ∧ ContDiffOn ℝ n ellipticE (Set.Ioo 0 1) := by
    intro n
    induction n with
    | zero =>
      have hc : ∀ f : ℝ → ℝ, (∀ k ∈ Set.Ioo (0:ℝ) 1, HasDerivAt f (deriv f k) k) →
          ContDiffOn ℝ ((0:ℕ):WithTop ℕ∞) f (Set.Ioo 0 1) := by
        intro f hf
        simp only [Nat.cast_zero]
        rw [contDiffOn_zero]
        exact fun k hk => (hf k hk).continuousAt.continuousWithinAt
      exact ⟨hc _ fun k hk => (ellK_hasDerivAt' hk.1 hk.2).differentiableAt.hasDerivAt,
        hc _ fun k hk => (ellE_hasDerivAt' hk.1 hk.2).differentiableAt.hasDerivAt⟩
    | succ n ih =>
      obtain ⟨ihK, ihE⟩ := ih
      have dK : ∀ k ∈ Set.Ioo (0:ℝ) 1, deriv ellipticK k
          = (ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2)) :=
        fun k hk => (ellK_hasDerivAt' hk.1 hk.2).deriv
      have dE : ∀ k ∈ Set.Ioo (0:ℝ) 1, deriv ellipticE k = (ellipticE k - ellipticK k) / k :=
        fun k hk => (ellE_hasDerivAt' hk.1 hk.2).deriv
      have hne : ∀ k ∈ Set.Ioo (0:ℝ) 1, k ≠ 0 := fun k hk => hk.1.ne'
      have hne2 : ∀ k ∈ Set.Ioo (0:ℝ) 1, k * (1 - k ^ 2) ≠ 0 := fun k hk => by
        have := hk.1; have := hk.2
        have : 0 < 1 - k ^ 2 := by nlinarith
        positivity
      have hdK : ContDiffOn ℝ n (deriv ellipticK) (Set.Ioo 0 1) := by
        have : ContDiffOn ℝ n (fun k : ℝ => (ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2))) (Set.Ioo 0 1) :=
          (ihE.sub ((contDiffOn_const.sub (contDiffOn_id.pow 2)).mul ihK)).div
            (contDiffOn_id.mul (contDiffOn_const.sub (contDiffOn_id.pow 2))) hne2
        exact this.congr dK
      have hdE : ContDiffOn ℝ n (deriv ellipticE) (Set.Ioo 0 1) := by
        have : ContDiffOn ℝ n (fun k : ℝ => (ellipticE k - ellipticK k) / k) (Set.Ioo 0 1) :=
          (ihE.sub ihK).div contDiffOn_id hne
        exact this.congr dE
      constructor
      · rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        exact ⟨fun k hk => (ellK_hasDerivAt' hk.1 hk.2).differentiableAt.differentiableWithinAt,
          by simp, hdK⟩
      · rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        exact ⟨fun k hk => (ellE_hasDerivAt' hk.1 hk.2).differentiableAt.differentiableWithinAt,
          by simp, hdE⟩
  exact ⟨contDiffOn_infty.mpr fun n => (key n).1, contDiffOn_infty.mpr fun n => (key n).2⟩

end EinsteinSmallDiameter.AHClassical
