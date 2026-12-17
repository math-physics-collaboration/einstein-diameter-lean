import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Uniform Gårding inequality along an affine path of operators (abstract)

If `Q_s = A + s B` satisfies `‖v‖ ≤ C_s (‖Q_s v‖ + ‖ι v‖)` for every `s ∈ [0,1]`, then one constant
works for all `s ∈ [0,1]` (perturbation on small intervals, compactness of `[0,1]`).
Used by `step1_v`.
-/

open Set Metric

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracGardAux

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Local stability of the Gårding inequality under perturbation of the parameter. -/
theorem garding_local (A B : X →L[ℝ] Y) (ι : X →L[ℝ] Z) {s : ℝ} {C : ℝ}
    (hC : ∀ v, ‖v‖ ≤ C * (‖A v + s • B v‖ + ‖ι v‖)) :
    ∃ r > 0, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s', |s' - s| < r → ∀ v,
      ‖v‖ ≤ C' * (‖A v + s' • B v‖ + ‖ι v‖) := by
  set N := ‖B‖
  have hN : 0 ≤ N := norm_nonneg _
  set C0 := max C 1 with hC0
  have hC0pos : 0 < C0 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨1 / (2 * C0 * (N + 1)), by positivity, 2 * C0, by positivity, fun s' hs' v => ?_⟩
  have h1 := hC v
  have hCle : C ≤ C0 := le_max_left _ _
  have hdec : A v + s • B v = (A v + s' • B v) + (s - s') • B v := by
    simp [sub_smul]
  have h2 : ‖A v + s • B v‖ ≤ ‖A v + s' • B v‖ + |s' - s| * (N * ‖v‖) := by
    rw [hdec]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    gcongr
    exact B.le_opNorm v
  have hr : C0 * (|s' - s| * N) ≤ 1 / 2 := by
    have : |s' - s| * N ≤ 1 / (2 * C0 * (N + 1)) * N := by gcongr
    calc C0 * (|s' - s| * N) ≤ C0 * (1 / (2 * C0 * (N + 1)) * N) := by gcongr
      _ = (1 / 2) * (N / (N + 1)) := by field_simp
      _ ≤ 1 / 2 := by
        have : N / (N + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        nlinarith
  have hn0 : 0 ≤ ‖A v + s' • B v‖ + ‖ι v‖ := by positivity
  have hv0 : 0 ≤ ‖v‖ := norm_nonneg _
  have h3 : ‖v‖ ≤ C0 * (‖A v + s' • B v‖ + ‖ι v‖) + C0 * (|s' - s| * N) * ‖v‖ := by
    calc ‖v‖ ≤ C * (‖A v + s • B v‖ + ‖ι v‖) := h1
      _ ≤ C0 * (‖A v + s • B v‖ + ‖ι v‖) := by gcongr
      _ ≤ C0 * (‖A v + s' • B v‖ + |s' - s| * (N * ‖v‖) + ‖ι v‖) := by gcongr
      _ = _ := by ring
  nlinarith [mul_nonneg hv0 (sub_nonneg.2 hr)]

/-- **Uniform Gårding on `[0,1]`.** -/
theorem garding_uniform (A B : X →L[ℝ] Y) (ι : X →L[ℝ] Z)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ C : ℝ, ∀ v, ‖v‖ ≤ C * (‖A v + s • B v‖ + ‖ι v‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, ‖v‖ ≤ C * (‖A v + s • B v‖ + ‖ι v‖) := by
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∃ C' : ℝ, 0 ≤ C' ∧ ∀ s', |s' - s| < r → ∀ v,
      ‖v‖ ≤ C' * (‖A v + s' • B v‖ + ‖ι v‖) := fun s hs => by
    obtain ⟨C, hC⟩ := h s hs
    exact garding_local A B ι hC
  choose! r hr C' hC'0 hC' using hl
  obtain ⟨t, htS, hcov⟩ := isCompact_Icc.elim_nhds_subcover (fun s => Metric.ball s (r s))
    (fun s hs => Metric.ball_mem_nhds s (hr s hs))
  refine ⟨∑ x ∈ t, C' x, Finset.sum_nonneg fun x hx => hC'0 x (htS x hx), fun s hs v => ?_⟩
  have := hcov hs
  simp only [mem_iUnion] at this
  obtain ⟨x, hx, hsx⟩ := this
  have hb := hC' x (htS x hx) s (by simpa [Metric.mem_ball, Real.dist_eq] using hsx) v
  have hle : C' x ≤ ∑ x ∈ t, C' x :=
    Finset.single_le_sum (f := C') (fun y hy => hC'0 y (htS y hy)) hx
  exact hb.trans (by gcongr)

end DiracGardAux
end Existence
end EinsteinSmallDiameter
