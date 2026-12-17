import EinsteinSmallDiameter.Existence.PackageFields
import EinsteinSmallDiameter.Existence.SolvInstCore
import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.AbstractLinear

open scoped Manifold ContDiff NNReal
open Filter Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {D : ℕ → G2Datum} {α : ℝ≥0} {δ : ℝ}

theorem aux_eventually_injOnSmooth (H : L2Hyps D α δ) : ∀ᶠ i in atTop, InjOnSmooth (D i) := by
  obtain ⟨Cμ, Ck, hCμ, hCk, hmu⟩ := exists_mu H
  obtain ⟨CB, hCB, εN, hεN, hnoe⟩ := exists_noether H
  obtain ⟨Ce, hCe, hcor⟩ := hcor_of_ED H
  obtain ⟨Cg, hCg, hEg⟩ := hEg_of_Eg H
  have hs1 : ∀ᶠ i in atTop, Cg * εN i < 1 / 2 := by
    have := hεN.const_mul Cg
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  have hs2 : ∀ᶠ i in atTop, 2 * Ce * (Cμ + Ck) * Cg * εN i < 1 / 2 := by
    have := hεN.const_mul (2 * Ce * (Cμ + Ck) * Cg)
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hmu, hnoe, hcor, hEg, hs1, hs2] with i hmui hnoei hcori hEgi hs1i hs2i
  intro η V u hη hV hu hsl hadm hP
  obtain ⟨S⟩ := exists_spaces (D i) (H.G.atlas i) (H.smoothFinite i) H.G.c₀_pos H.hα H.hα1 δ (H.κ i)
    (H.kernel.smooth i)
  obtain ⟨P, hP1, hP2⟩ := exists_P H i S
  obtain ⟨μ, hμ1, hμ2, hμ3⟩ := hmui S
  obtain ⟨B, 𝔻, hB1, hD1, hB2, hB3, hB4⟩ := hnoei S P μ hP1 hμ1
  have hc := hcori S P hP1 hP2
  have hg := hEgi S 𝔻 hD1
  obtain ⟨x, hx⟩ := S.memX η hη hsl
  obtain ⟨v, hv1, hv2⟩ := S.memV V u hV hu hadm.1 hadm.2
  have hf : P x - μ v = 0 := S.inj4 (by
    rw [map_sub, hP1, hμ1, hx, hv1, hv2, map_zero]
    exact hP)
  have h := apriori_abstract P μ B 𝔻 S.πK hCe hCg hCB hCμ hCk hc hg hB2 hB3 hB4 hμ2 hμ3 hs1i.le hs2i.le x v
  rw [hf] at h
  simp only [norm_zero, map_zero, add_zero, mul_zero] at h
  have hx0 : ‖x‖ = 0 := le_antisymm (by linarith [norm_nonneg v]) (norm_nonneg _)
  have hv0 : ‖v‖ = 0 := le_antisymm (by linarith [norm_nonneg x]) (norm_nonneg _)
  rw [norm_eq_zero] at hx0 hv0
  refine ⟨?_, ?_, ?_⟩
  · rw [← hx, hx0, map_zero]
  · rw [← hv1, hv0, map_zero]
  · rw [← hv2, hv0, map_zero]

theorem aux_eventually_diracInj (H : L2Hyps D α δ) : ∀ᶠ i in atTop, DiracInj (D i) := by
  obtain ⟨Cμ, Ck, hCμ, hCk, hmud⟩ := mu_data H
  obtain ⟨Cμ', Ck', -, -, hmu⟩ := exists_mu H
  obtain ⟨CB, hCB, εN, hεN, hnoe⟩ := exists_noether H
  obtain ⟨Cg, hCg, hEg⟩ := hEg_of_Eg H
  have hs : ∀ᶠ i in atTop, Cg * εN i < 1 := by
    have := hεN.const_mul Cg
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hmud, hmu, hnoe, hEg, hs] with i hmudi hmui hnoei hEgi hsi
  intro V u hV hu hadm hD
  unfold diracS at hD
  obtain ⟨S⟩ := exists_spaces (D i) (H.G.atlas i) (H.smoothFinite i) H.G.c₀_pos H.hα H.hα1 δ (H.κ i)
    (H.kernel.smooth i)
  obtain ⟨P, hP1, hP2⟩ := exists_P H i S
  obtain ⟨μ, hμ1, hμ2, hμ3⟩ := hmui S
  obtain ⟨B, 𝔻, hB1, hD1, hB2, hB3, hB4⟩ := hnoei S P μ hP1 hμ1
  have hg := hEgi S 𝔻 hD1
  obtain ⟨v, hv1, hv2⟩ := S.memV V u hV hu hadm.1 hadm.2
  obtain ⟨hfin, hweak, -, -⟩ := (hmudi S).2.2 v
  have hw0 : (H.G.atlas i).weightedNorm 0 δ 1 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5) = 0 := by
    have := (H.G.atlas i).weightedNorm_zero_smul δ 1 0 (0 : TauCeti.RoughForm 𝓘₇ (D i).M ℝ 5)
    simpa using this
  obtain ⟨y, hy1, hy2⟩ := S.memY' _ _ hfin (by rw [hw0]; exact ENNReal.zero_ne_top) hweak
  have hy : μ v = y := S.inj4 (by rw [hμ1, hy1])
  have hdY : S.dY (μ v) = 0 := by rw [hy, hy2]
  have hn : noetherForm (D i).φ (D i).τ₀ (muGen (D i).φ V u) 0 = 0 := by
    simpa using hD
  have hB0 : B (μ v) = 0 := S.inj1 (by
    rw [hB1, hdY, hμ1, hv1, hv2, hn, map_zero])
  have h : ‖𝔻 v‖ ≤ εN i * ‖v‖ := by
    have := hB3 v
    rwa [hB0, zero_sub, norm_neg] at this
  have hv0 : v = 0 := eq_zero_of_small_dirac 𝔻 hCg hg hsi v h
  refine ⟨?_, ?_⟩
  · rw [← hv1, hv0, map_zero]
  · rw [← hv2, hv0, map_zero]

end Existence
end EinsteinSmallDiameter
