import EinsteinSmallDiameter.AHClassical.EllipticLeaves6
import EinsteinSmallDiameter.AHClassical.EllipticLeaves7

/-!
# Block B: interface for the complete elliptic integrals `K`, `E` (statements (B1)–(B7))

This is the file the other blocks import. Everything here is proved from the lemmas in
`EllipticLeaves1.lean` … `EllipticLeaves7.lean`.

Notation: `q = 1 − k²`; for `t > π`: `k = kOfB t` with `2K(k) = t`, `qT t = 1 − k²`, `ET t = E(k)`.
Mathematics: the Atiyah–Hitchin ODE system; DLMF 19.4.1–19.4.2.

Statements also available under their lemma names (not repeated here):
`kOfB_spec`, `kOfB_eq_of`, `kOfB_contDiffOn`, `kOfB_hasDerivAt`, `qT_hasDerivAt`, `ET_hasDerivAt`
(the Atiyah–Hitchin ODE system), `qT_le_exp`, `exp_neg_le_qT`, `ET_sub_qT_ge_quarter`,
`ellK_continuousOn_Ioo`, `ellE_continuousOn_Ioo`.

For block C (rational expressions in `t, ET, qT` with denominators `2ET`, `2ET − qT t`, `t − 2ET`):
smoothness `qT_contDiffOn`, `ET_contDiffOn`; positivity `ET_pos`, `two_ET_sub_qT_mul_pos`,
`t_sub_two_ET_pos`, `ET_sub_qT_pos`; decay `qT_ET_decay`, `qT_ET_decay_half`.
-/

namespace EinsteinSmallDiameter.AHClassical

open Real Filter Topology
open scoped ContDiff

/-! ## (B1) smoothness and Legendre's derivative formulas -/

/-- (B1) `K` is `C^∞` on `(0, 1)`. -/
theorem ellipticK_contDiffOn : ContDiffOn ℝ ∞ ellipticK (Set.Ioo 0 1) := ellKE_contDiffOn.1

/-- (B1) `E` is `C^∞` on `(0, 1)`. -/
theorem ellipticE_contDiffOn : ContDiffOn ℝ ∞ ellipticE (Set.Ioo 0 1) := ellKE_contDiffOn.2

/-- (B1) `K'(k) = (E − qK)/(kq)` for `0 < k < 1` (DLMF 19.4.1). -/
theorem hasDerivAt_ellipticK {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    HasDerivAt ellipticK
      ((ellipticE k - (1 - k ^ 2) * ellipticK k) / (k * (1 - k ^ 2))) k :=
  ellK_hasDerivAt h0 h1

/-- (B1) `E'(k) = (E − K)/k` for `0 < k < 1` (DLMF 19.4.2). -/
theorem hasDerivAt_ellipticE {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    HasDerivAt ellipticE ((ellipticE k - ellipticK k) / k) k :=
  ellE_hasDerivAt h0 h1

/-! ## (B2) inequalities -/

/-- `K(0) = π/2`. -/
theorem ellipticK_zero : ellipticK 0 = π / 2 := by simp [ellipticK]

/-- `E(0) = π/2`. -/
theorem ellipticE_zero : ellipticE 0 = π / 2 := by simp [ellipticE]

/-- (B2) `E < K` on `(0, 1)`. -/
theorem ellipticE_lt_ellipticK {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : ellipticE k < ellipticK k :=
  ellE_lt_ellK h0 h1

/-- (B2) `qK < E` on `(0, 1)`. -/
theorem mul_ellipticK_lt_ellipticE {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    (1 - k ^ 2) * ellipticK k < ellipticE k := by
  have h := ellE_sub_mul_ellK_ge h0.le h1
  have : 0 < k ^ 2 * π / 4 := by positivity
  linarith

/-- (B2) `π/2 < K` on `(0, 1)`. -/
theorem pi_div_two_lt_ellipticK {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : π / 2 < ellipticK k := by
  have h := ellK_strictMonoOn (a := 0) (b := k) ⟨le_rfl, by norm_num⟩ ⟨h0.le, h1⟩ h0
  rwa [ellipticK_zero] at h

/-- (B2) `0 < K` on `(0, 1)`. -/
theorem ellipticK_pos {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : 0 < ellipticK k := by
  have := pi_div_two_lt_ellipticK h0 h1
  have : 0 < π / 2 := by positivity
  linarith

/-- (B2) `1 ≤ E` on `(0, 1)`. -/
theorem one_le_ellipticE {k : ℝ} (h0 : 0 < k) (h1 : k < 1) : 1 ≤ ellipticE k :=
  one_le_ellE (by nlinarith)

/-! ## (B3) values at `0`, continuity, monotonicity, limit, inverse -/

/-- (B3) `K` is continuous on `[0, 1)`. -/
theorem ellipticK_continuousOn : ContinuousOn ellipticK (Set.Ico 0 1) := ellK_continuousOn_Ico

/-- (B3) `K` is strictly increasing on `[0, 1)`. -/
theorem ellipticK_strictMonoOn : StrictMonoOn ellipticK (Set.Ico 0 1) := ellK_strictMonoOn

/-- (B3) `K(k) → ∞` as `k → 1⁻`. -/
theorem ellipticK_tendsto_one : Tendsto ellipticK (𝓝[<] 1) atTop := ellK_tendsto_atTop

/-- (B3) For every `t > π` there is a unique `k ∈ (0, 1)` with `2K(k) = t`. -/
theorem existsUnique_two_mul_ellipticK_eq {t : ℝ} (ht : π < t) :
    ∃! k, k ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * ellipticK k = t :=
  ⟨kOfB t, kOfB_spec ht, fun _ hk => (kOfB_eq_of hk.1 hk.2).symm⟩

/-! ## (B4) the two elementary bounds -/

/-- (B4) `E − 1 ≤ qK` on `(0, 1)`. -/
theorem ellipticE_sub_one_le {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ellipticE k - 1 ≤ (1 - k ^ 2) * ellipticK k :=
  ellE_sub_one_le h0.le h1

/-- (B4) `K ≤ ½ log(1/q) + 4` on `(0, 1)`. -/
theorem ellipticK_le_log {k : ℝ} (h0 : 0 < k) (h1 : k < 1) :
    ellipticK k ≤ Real.log (1 / (1 - k ^ 2)) / 2 + 4 :=
  ellK_le_half_log h0 h1

/-! ## (B5) the inverse `kOfB` and the Atiyah–Hitchin ODE system -/

/-- (B5) `kOfB t ∈ (0, 1)` for `t > π`. -/
theorem kOfB_mem {t : ℝ} (ht : π < t) : kOfB t ∈ Set.Ioo (0 : ℝ) 1 := (kOfB_spec ht).1

/-- (B5) `2 K(kOfB t) = t` for `t > π`. -/
theorem two_mul_ellipticK_kOf {t : ℝ} (ht : π < t) : 2 * ellipticK (kOfB t) = t := (kOfB_spec ht).2

/-- `K(kOfB t) = t/2` for `t > π`. -/
theorem ellipticK_kOf {t : ℝ} (ht : π < t) : ellipticK (kOfB t) = t / 2 := by
  have := two_mul_ellipticK_kOf ht
  linarith

/-- (B5) `q(t)` is `C^∞` on `(π, ∞)`. -/
theorem qT_contDiffOn : ContDiffOn ℝ ∞ qT (Set.Ioi π) :=
  contDiffOn_const.sub (kOfB_contDiffOn.pow 2)

/-- (B5) `E(t)` is `C^∞` on `(π, ∞)`. -/
theorem ET_contDiffOn : ContDiffOn ℝ ∞ ET (Set.Ioi π) :=
  ellKE_contDiffOn.2.comp kOfB_contDiffOn (fun _ ht => kOfB_mem ht)

/-- `0 < q(t) < 1` for `t > π`. -/
theorem qT_pos {t : ℝ} (ht : π < t) : 0 < qT t := by
  have h := kOfB_mem ht
  unfold qT
  nlinarith [h.1, h.2]

/-- `q(t) < 1` for `t > π`. -/
theorem qT_lt_one {t : ℝ} (ht : π < t) : qT t < 1 := by
  have h := kOfB_mem ht
  unfold qT
  nlinarith [h.1]

/-- `1 ≤ E(t)` for `t > π`. -/
theorem one_le_ET {t : ℝ} (ht : π < t) : 1 ≤ ET t := by
  have h := kOfB_mem ht
  exact one_le_ellipticE h.1 h.2

/-- `0 < E(t)` for `t > π` (denominator `2ET` of block C). -/
theorem ET_pos {t : ℝ} (ht : π < t) : 0 < ET t := by
  have := one_le_ET ht
  linarith

/-- (B5) The denominator of the Atiyah–Hitchin ODE system is positive: `0 < E(t) − q(t) t/2` for `t > π`. -/
theorem ET_sub_qT_pos {t : ℝ} (ht : π < t) : 0 < ET t - qT t * t / 2 := by
  have h := kOfB_mem ht
  have h1 := mul_ellipticK_lt_ellipticE h.1 h.2
  rw [ellipticK_kOf ht] at h1
  unfold ET qT
  linarith

/-- (B2 in `t`) `0 < 2E(t) − q(t) t` for `t > π` (denominator of block C). -/
theorem two_ET_sub_qT_mul_pos {t : ℝ} (ht : π < t) : 0 < 2 * ET t - qT t * t := by
  have := ET_sub_qT_pos ht
  linarith

/-- (B2 in `t`) `0 < t − 2E(t)` for `t > π` (denominator of block C). -/
theorem t_sub_two_ET_pos {t : ℝ} (ht : π < t) : 0 < t - 2 * ET t := by
  have h := kOfB_mem ht
  have h1 := ellipticE_lt_ellipticK h.1 h.2
  rw [ellipticK_kOf ht] at h1
  unfold ET
  linarith

/-- (B4 in `t`) `0 ≤ E(t) − 1 ≤ q(t) t/2` for `t > π`. -/
theorem ET_sub_one_le {t : ℝ} (ht : π < t) : ET t - 1 ≤ qT t * t / 2 := by
  have h := kOfB_mem ht
  have h1 := ellipticE_sub_one_le h.1 h.2
  rw [ellipticK_kOf ht] at h1
  unfold ET qT
  linarith

/-! ## (B6) decay of all derivatives -/

/-- (B6) For every `j` there are `C`, `N` with
`|q^{(j)}(t)| + |(E − 1)^{(j)}(t)| ≤ C (1 + t)^N e^{−t}` for all `t ≥ 4`. -/
theorem qT_ET_decay (j : ℕ) : ∃ C : ℝ, ∃ N : ℕ, ∀ t, 4 ≤ t →
    |iteratedDeriv j qT t| + |iteratedDeriv j (fun s => ET s - 1) t|
      ≤ C * (1 + t) ^ N * Real.exp (-t) := by
  have hpi : π < 4 := by linarith [Real.pi_lt_d2]
  refine ellDecay_of_ode (q := qT) (E := ET) qT_contDiffOn ET_contDiffOn
    (fun t ht => ET_sub_qT_pos ht) (fun t ht => qT_hasDerivAt ht) (fun t ht => ET_hasDerivAt ht)
    (fun t ht => ET_sub_qT_ge_quarter ht) (C₀ := Real.exp 8) ?_ ?_ j
  · intro t ht
    have htp : π < t := by linarith
    rw [abs_of_pos (qT_pos htp)]
    exact qT_le_exp htp
  · intro t ht
    have htp : π < t := by linarith
    have h1 := one_le_ET htp
    have h2 := ET_sub_one_le htp
    have h3 := qT_le_exp htp
    have h4 : 0 < Real.exp 8 * Real.exp (-t) := by positivity
    rw [abs_of_nonneg (by linarith)]
    have h5 : qT t * t ≤ Real.exp 8 * Real.exp (-t) * t := by
      apply mul_le_mul_of_nonneg_right h3 (by linarith)
    nlinarith

/-- (B6, corollary) For every `j` there is `C` with
`|q^{(j)}(t)| + |(E − 1)^{(j)}(t)| ≤ C e^{−t/2}` for all `t ≥ 4`. -/
theorem qT_ET_decay_half (j : ℕ) : ∃ C : ℝ, ∀ t, 4 ≤ t →
    |iteratedDeriv j qT t| + |iteratedDeriv j (fun s => ET s - 1) t| ≤ C * Real.exp (-t / 2) := by
  obtain ⟨C, N, h⟩ := qT_ET_decay j
  obtain ⟨C', h'⟩ := ellDecay_half C N
  exact ⟨C', fun t ht => (h t ht).trans (h' t (by linarith))⟩

/-! ## (B7) the exceptional orbit `t → π⁺` -/

/-- (B7) `kOfB t → 0` as `t → π⁺`. -/
theorem kOfB_tendsto_pi : Tendsto kOfB (𝓝[>] π) (𝓝 0) := kOfB_tendsto_zero

/-- (B7) `q(t) → 1` as `t → π⁺`. -/
theorem qT_tendsto_pi : Tendsto qT (𝓝[>] π) (𝓝 1) := by
  have h : Tendsto (fun x => 1 - kOfB x ^ 2) (𝓝[>] π) (𝓝 1) := by
    simpa using (kOfB_tendsto_zero.pow 2).const_sub 1
  exact h

/-- (B7) `E(t) → π/2` as `t → π⁺`. -/
theorem ET_tendsto_pi : Tendsto ET (𝓝[>] π) (𝓝 (π / 2)) := by
  have hc : ContinuousAt ellipticE 0 :=
    (ellE_hasDerivAt_integral (k := 0) (by norm_num)).continuousAt
  have h := hc.tendsto.comp kOfB_tendsto_zero
  rw [ellipticE_zero] at h
  exact h

end EinsteinSmallDiameter.AHClassical
