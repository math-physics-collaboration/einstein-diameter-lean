import EinsteinSmallDiameter.Approx.ShellReduceAux7
import EinsteinSmallDiameter.Approx.ShellReduce

/-!
# Generic jet bounds for `sblc_rY_chart`

* `sblcx_jet_norm`: the derivatives of order `≤ 4` of the Euclidean norm of `ℝ³` are bounded on the annulus
  `7/8 ≤ |x| ≤ 9/8` (compactness).
* `sblcx_T`: a fixed smooth step `T` (`0` on `(−∞, 1/16]`, `1` on `[1/4, ∞)`) with globally bounded jets.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx
namespace SblcAux

open Construction Existence Nil

/-- Derivatives of order `≤ 4` of the norm of `ℝ³` are bounded on the annulus `7/8 ≤ |x| ≤ 9/8`. -/
theorem sblcx_jet_norm : ∃ M : ℝ, 0 ≤ M ∧ ∀ i ≤ 4, ∀ x : E3, 7 / 8 ≤ ‖x‖ → ‖x‖ ≤ 9 / 8 →
    ‖iteratedFDeriv ℝ i (fun y : E3 ↦ ‖y‖) x‖ ≤ M := by
  have hK : IsCompact {x : E3 | 7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 8} := by
    have : {x : E3 | 7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 8} = closedBall 0 (9 / 8) ∩ {x : E3 | 7 / 8 ≤ ‖x‖} := by
      ext x; simp [mem_closedBall_zero_iff, and_comm]
    rw [this]
    exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have h1 : ∀ i : ℕ, ∃ M : ℝ, ∀ x ∈ {x : E3 | 7 / 8 ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 8},
      ‖iteratedFDeriv ℝ i (fun y : E3 ↦ ‖y‖) x‖ ≤ M := by
    intro i
    refine hK.exists_bound_of_continuousOn ?_
    have hcd : ContDiffOn ℝ ∞ (fun y : E3 ↦ ‖y‖) {x : E3 | x ≠ 0} := fun x hx ↦
      (contDiffAt_norm ℝ hx).contDiffWithinAt
    have hop : IsOpen {x : E3 | x ≠ 0} := isOpen_ne
    refine (ContinuousOn.continuousOn_iteratedFDeriv hcd hop (k := i) (by exact_mod_cast le_top)).mono ?_
    intro x hx
    show x ≠ 0
    intro h0; rw [h0] at hx; simp at hx; linarith [hx.1]
  choose M hM using h1
  refine ⟨∑ i ∈ Finset.range 5, |M i|, Finset.sum_nonneg fun i _ ↦ abs_nonneg _, fun i hi x hx1 hx2 ↦ ?_⟩
  refine (hM i x ⟨hx1, hx2⟩).trans ?_
  refine (le_abs_self _).trans ?_
  exact Finset.single_le_sum (f := fun i ↦ |M i|) (fun j _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))

/-- The fixed step: `0` on `(−∞, 1/16]`, `1` on `[1/4, ∞)`. -/
noncomputable def T (u : ℝ) : ℝ := Real.smoothTransition ((u - 1 / 16) * (16 / 3))

theorem T_contDiff : ContDiff ℝ ∞ T := by
  unfold T
  exact Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)

theorem T_zero {u : ℝ} (h : u ≤ 1 / 16) : T u = 0 := by
  unfold T
  exact Real.smoothTransition.zero_of_nonpos (by nlinarith)

theorem T_one {u : ℝ} (h : 1 / 4 ≤ u) : T u = 1 := by
  unfold T
  exact Real.smoothTransition.one_of_one_le (by nlinarith)

theorem T_mem (u : ℝ) : 0 ≤ T u ∧ T u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem T_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ 3, ∀ x : ℝ, ‖iteratedFDeriv ℝ i T x‖ ≤ C := by
  have hK : IsCompact (Icc (1 / 16 : ℝ) (1 / 4)) := isCompact_Icc
  have h1 : ∀ i : ℕ, ∃ M : ℝ, ∀ x ∈ Icc (1 / 16 : ℝ) (1 / 4), ‖iteratedFDeriv ℝ i T x‖ ≤ M := by
    intro i
    exact hK.exists_bound_of_continuousOn
      ((T_contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn)
  choose M hM using h1
  refine ⟨∑ i ∈ Finset.range 4, |M i| + 1, by positivity, fun i hi x ↦ ?_⟩
  have hs : |M i| ≤ ∑ i ∈ Finset.range 4, |M i| :=
    Finset.single_le_sum (f := fun i ↦ |M i|) (fun j _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_nonneg (T_mem x).1]
    have := (T_mem x).2
    have : 0 ≤ ∑ i ∈ Finset.range 4, |M i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    linarith [(T_mem x).2]
  · by_cases hx : x ∈ Icc (1 / 16 : ℝ) (1 / 4)
    · linarith [(hM i x hx).trans (le_abs_self _), hs]
    · have hz : iteratedFDeriv ℝ i T x = 0 := by
        have hx' : x < 1 / 16 ∨ 1 / 4 < x := by
          by_contra hc
          push Not at hc
          exact hx ⟨hc.1, hc.2⟩
        rcases hx' with h | h
        · have hev : T =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
            filter_upwards [Iio_mem_nhds h] with y hy using T_zero (le_of_lt hy)
          have := (hev.iteratedFDeriv ℝ i).eq_of_nhds
          rw [this, iteratedFDeriv_const_of_ne hpos.ne']; rfl
        · have hev : T =ᶠ[nhds x] fun _ ↦ (1 : ℝ) := by
            filter_upwards [Ioi_mem_nhds h] with y hy using T_one (le_of_lt hy)
          have := (hev.iteratedFDeriv ℝ i).eq_of_nhds
          rw [this, iteratedFDeriv_const_of_ne hpos.ne']; rfl
      rw [hz]; simp only [norm_zero]; positivity

end SblcAux
end Approx
end EinsteinSmallDiameter
