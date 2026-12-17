import EinsteinSmallDiameter.AHClassical.EllipticLeaves2
import EinsteinSmallDiameter.AHClassical.EllipticLeaves3
import EinsteinSmallDiameter.AHClassical.EllipticLeaves4
import EinsteinSmallDiameter.AHClassical.EllipticInvDef
import EinsteinSmallDiameter.AHClassical.EllipticInverse
import EinsteinSmallDiameter.AHClassical.EllipticRange
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Order.IntermediateValue

/-!
# Block B, lemma group 5: `K` is a bijection `[0,1) → [π/2, ∞)`; the smooth inverse `k(t)`

* `K` is continuous on `[0, 1)` (from lemma L1a) and strictly increasing there (from
  L2a, L3b: `K' = (E − qK)/(kq) > 0`);
* `K → ∞` as `k → 1⁻` (lemma L5a, from L4b);
* for `t > π` there is `k ∈ (0,1)` with `2K(k) = t` (lemma L5b, intermediate value theorem on
  `[0, k₁]` with `2K(k₁) > t`), so `kOfB` satisfies its specification;
* `kOfB` is `C^∞` on `(π, ∞)` (lemma L5c, inverse function theorem);
* `kOfB t → 0` as `t → π⁺` (lemma L5d).
-/

namespace EinsteinSmallDiameter.AHClassical

open Real Filter Topology
open scoped ContDiff

/-- `K` is continuous on `(−1, 1)` (from differentiability under the integral sign, lemma L1a). -/
theorem ellK_continuousOn_Ioo : ContinuousOn ellipticK (Set.Ioo (-1) 1) := fun k hk =>
  (ellK_hasDerivAt_integral (abs_lt.2 hk)).continuousAt.continuousWithinAt

/-- `E` is continuous on `(−1, 1)` (from lemma L1b). -/
theorem ellE_continuousOn_Ioo : ContinuousOn ellipticE (Set.Ioo (-1) 1) := fun k hk =>
  (ellE_hasDerivAt_integral (abs_lt.2 hk)).continuousAt.continuousWithinAt

/-- `K` is continuous on `[0, 1)`. -/
theorem ellK_continuousOn_Ico : ContinuousOn ellipticK (Set.Ico 0 1) :=
  ellK_continuousOn_Ioo.mono fun _ hk => ⟨by linarith [hk.1], hk.2⟩

/-- `K` is strictly increasing on `[0, 1)`: its derivative `(E − qK)/(kq)` is positive on `(0,1)`. -/
theorem ellK_strictMonoOn : StrictMonoOn ellipticK (Set.Ico 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 1) ellK_continuousOn_Ico ?_
  intro k hk
  rw [interior_Ico] at hk
  obtain ⟨h0, h1⟩ := hk
  rw [(ellK_hasDerivAt h0 h1).deriv]
  have hq : 0 < 1 - k ^ 2 := by nlinarith
  have hE := ellE_sub_mul_ellK_ge h0.le h1
  have : 0 < k ^ 2 * π / 4 := by positivity
  exact div_pos (by linarith) (mul_pos h0 hq)

/-- **Lemma L5a.** `K(k) → ∞` as `k → 1⁻` (from the lower bound `K ≥ ½ log(1/q)`, lemma L4b). -/
theorem ellK_tendsto_atTop : Tendsto ellipticK (𝓝[<] 1) atTop := by
  exact ellRange_tendsto_atTop

/-- **Lemma L5b.** For `t > π` there is `k ∈ (0, 1)` with `2 K(k) = t` (intermediate value theorem on
`[0, k₁]`, using `K(0) = π/2`, continuity on `[0,1)` and lemma L5a). -/
theorem ellK_exists_two_mul_eq {t : ℝ} (ht : π < t) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, 2 * ellipticK k = t := by
  exact ellRange_exists_two_mul_eq ellK_continuousOn_Ico ht

/-- For `t > π`, `kOfB t ∈ (0, 1)` and `2 K(kOfB t) = t`. -/
theorem kOfB_spec {t : ℝ} (ht : π < t) : kOfB t ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * ellipticK (kOfB t) = t := by
  obtain ⟨k, hk, hkt⟩ := ellK_exists_two_mul_eq ht
  have h : ∃ k : ℝ, 0 < k ∧ k < 1 ∧ 2 * ellipticK k = t := ⟨k, hk.1, hk.2, hkt⟩
  have hs := h.choose_spec
  unfold kOfB
  rw [dif_pos h]
  exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩

/-- Uniqueness: if `k ∈ (0,1)` and `2 K(k) = t` then `kOfB t = k`. -/
theorem kOfB_eq_of {t k : ℝ} (hk : k ∈ Set.Ioo (0 : ℝ) 1) (hkt : 2 * ellipticK k = t) : kOfB t = k := by
  have ht : π < t := by
    rw [← hkt]
    have h := ellK_strictMonoOn (a := 0) (b := k) ⟨le_rfl, by norm_num⟩ ⟨hk.1.le, hk.2⟩ hk.1
    have h0 : ellipticK 0 = π / 2 := by simp [ellipticK]
    rw [h0] at h
    linarith
  obtain ⟨hm, he⟩ := kOfB_spec ht
  exact ellK_strictMonoOn.injOn ⟨hm.1.le, hm.2⟩ ⟨hk.1.le, hk.2⟩ (by linarith)

/-- **Lemma L5c.** The inverse `kOfB` is `C^∞` on `(π, ∞)` (inverse function theorem
`ContDiffAt.to_localInverse`, with `K' > 0` and smoothness of `K` from lemma L2c, plus uniqueness
`kOfB_eq_of` to identify the local inverse with `kOfB`). -/
theorem kOfB_contDiffOn : ContDiffOn ℝ ∞ kOfB (Set.Ioi π) := by
  exact ellInv_contDiffOn (fun _ ht => kOfB_spec ht) (fun _ _ hk hkt => kOfB_eq_of hk hkt)

/-- **Lemma L5d.** `kOfB t → 0` as `t → π⁺` (continuity of `K` at `0`, `K(0) = π/2`, strict monotonicity). -/
theorem kOfB_tendsto_zero : Tendsto kOfB (𝓝[>] π) (𝓝 0) := by
  exact ellRange_kOfB_tendsto_zero (fun ht => kOfB_spec ht) ellK_strictMonoOn

end EinsteinSmallDiameter.AHClassical
