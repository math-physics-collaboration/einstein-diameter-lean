import EinsteinSmallDiameter.AHClassical.EllipticLeaves2
import EinsteinSmallDiameter.AHClassical.EllipticLeaves3
import EinsteinSmallDiameter.AHClassical.EllipticLeaves4
import EinsteinSmallDiameter.AHClassical.EllipticInvDef
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! Proofs of lemmas L5a, L5b, L5d. Helper names prefixed `ellRange_`. -/

namespace EinsteinSmallDiameter.AHClassical

open Real Filter Topology

theorem ellRange_tendsto_atTop : Tendsto ellipticK (𝓝[<] 1) atTop := by
  have h1 : Tendsto (fun k : ℝ => 1 - k ^ 2) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun k : ℝ => 1 - k ^ 2) (𝓝 1) (𝓝 (1 - 1 ^ 2)) :=
        (continuous_const.sub (continuous_id.pow 2)).tendsto 1
      simpa using this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with k hk
      show 0 < 1 - k ^ 2
      nlinarith [hk.1, hk.2]
  have h2 : Tendsto (fun k : ℝ => (1 - k ^ 2)⁻¹) (𝓝[<] 1) atTop :=
    tendsto_inv_nhdsGT_zero.comp h1
  have h3 : Tendsto (fun k : ℝ => Real.log (1 / (1 - k ^ 2)) / 2) (𝓝[<] 1) atTop := by
    have := (Real.tendsto_log_atTop.comp h2).atTop_div_const (show (0:ℝ) < 2 by norm_num)
    simpa [Function.comp_def, one_div] using this
  refine tendsto_atTop_mono' _ ?_ h3
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with k hk
  exact ellK_ge_half_log (by linarith [hk.1]) hk.2

theorem ellRange_exists_two_mul_eq (hcont : ContinuousOn ellipticK (Set.Ico 0 1)) {t : ℝ}
    (ht : π < t) : ∃ k ∈ Set.Ioo (0 : ℝ) 1, 2 * ellipticK k = t := by
  have hev : ∀ᶠ k in 𝓝[<] (1:ℝ), t / 2 < ellipticK k :=
    ellRange_tendsto_atTop.eventually_gt_atTop _
  have hev2 : ∀ᶠ k in 𝓝[<] (1:ℝ), k ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨k₁, h1, h2⟩ := (hev.and hev2).exists
  have hc : ContinuousOn (fun k => 2 * ellipticK k) (Set.Icc 0 k₁) :=
    (continuousOn_const.mul hcont).mono (fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 h2.2⟩)
  have h0 : ellipticK 0 = π / 2 := by simp [ellipticK]
  have hmem : t ∈ Set.Icc (2 * ellipticK 0) (2 * ellipticK k₁) := by
    rw [h0]; constructor <;> linarith
  obtain ⟨k, hk, hkt⟩ := intermediate_value_Icc h2.1.le hc hmem
  refine ⟨k, ⟨?_, lt_of_le_of_lt hk.2 h2.2⟩, hkt⟩
  rcases hk.1.eq_or_lt with h | h
  · subst h
    have : 2 * ellipticK 0 = t := hkt
    rw [h0] at this; linarith
  · exact h

theorem ellRange_kOfB_tendsto_zero
    (hspec : ∀ {t : ℝ}, π < t → kOfB t ∈ Set.Ioo (0 : ℝ) 1 ∧ 2 * ellipticK (kOfB t) = t)
    (hmono : StrictMonoOn ellipticK (Set.Ico 0 1)) :
    Tendsto kOfB (𝓝[>] π) (𝓝 0) := by
  have h0 : ellipticK 0 = π / 2 := by simp [ellipticK]
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans (hspec ht).1.1
  · set ε := min a (1 / 2) with hε
    have hε0 : 0 < ε := lt_min ha (by norm_num)
    have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hK : π / 2 < ellipticK ε := by
      have := hmono (a := 0) (b := ε) ⟨le_rfl, by norm_num⟩ ⟨hε0.le, hε1⟩ hε0
      rwa [h0] at this
    have hI : Set.Iio (2 * ellipticK ε) ∈ 𝓝 π := Iio_mem_nhds (by linarith)
    filter_upwards [nhdsWithin_le_nhds hI, self_mem_nhdsWithin] with t ht1 ht2
    obtain ⟨hm, he⟩ := hspec ht2
    have : kOfB t < ε := by
      have := (hmono.lt_iff_lt (a := kOfB t) (b := ε) ⟨hm.1.le, hm.2⟩ ⟨hε0.le, hε1⟩).1
      exact this (by simp only [Set.mem_Iio] at ht1; linarith)
    exact lt_of_lt_of_le this (min_le_left _ _)

end EinsteinSmallDiameter.AHClassical
