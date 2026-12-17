import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux1

/-!
Helpers for `AtlasModelsArrScales.lean`: the `HiGen` lemmas NS9, NS10, NS11.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- NS11. -/
theorem ars_hiGen_of_high (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      hiErr Sf k ^ 2 ≤ hiErr Sf k ∧ ∀ R, R ≤ hiRX Sf k → HiGen hI Sf k p₀ (hiErr Sf k ^ 2) R := by
  obtain ⟨N₁, h⟩ := hsa_hiRX_ge hI 2
  refine ⟨N₁, fun Sf hN k p₀ hx => ?_⟩
  have hu2 : 2 ≤ hiRX Sf k := h Sf hN k
  have he := ars_err_u hI Sf k
  have he0 := hiErr_nonneg Sf k
  have hLb := ars_Lb hI Sf k
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hx' : Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀ := hx
  generalize hiRX Sf k = u at *
  generalize hiErr Sf k = e at *
  have hu0 : 0 < u := by linarith
  have h16 := ars_pow_big hu2
  have he16 : e ≤ 1 / 16 := by nlinarith [mul_le_mul_of_nonneg_left h16 he0]
  have he2 : e ^ 2 ≤ e := by nlinarith
  have hsq : Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) =
      (Is (k + Sf.N₀)).P.LT * u ^ 8 := by
    rw [hLb]
    have : (Is (k + Sf.N₀)).P.LT * ((Is (k + Sf.N₀)).P.LT * u ^ 16) = ((Is (k + Sf.N₀)).P.LT * u ^ 8) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  rw [hsq] at hx'
  have he8 : e ^ 2 * u ^ 8 = 1 := by
    have : e ^ 2 * u ^ 8 = (e * u ^ 4) ^ 2 := by ring
    rw [this, he]; norm_num
  have hp8 := ars_pow8 hu2
  refine ⟨he2, fun R hR => ⟨?_, ?_, ?_⟩⟩
  · have h1 : (Is (k + Sf.N₀)).P.LT = e ^ 2 * ((Is (k + Sf.N₀)).P.LT * u ^ 8) := by
      calc (Is (k + Sf.N₀)).P.LT = (e ^ 2 * u ^ 8) * (Is (k + Sf.N₀)).P.LT := by rw [he8]; ring
        _ = _ := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left hx'.le (by positivity)
  · nlinarith
  · have h1 : e ^ 2 * R ≤ e ^ 2 * u := mul_le_mul_of_nonneg_left hR (by positivity)
    have h4u : 4 * u ≤ u ^ 8 := by
      have h7 : (2 : ℝ) ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ (by norm_num) hu2 7
      have h8 : u ^ 8 = u * u ^ 7 := by ring
      nlinarith
    have h2 : e ^ 2 * (4 * u) ≤ e ^ 2 * u ^ 8 := mul_le_mul_of_nonneg_left h4u (by positivity)
    nlinarith

/-- NS10. -/
theorem ars_loB_hiGen (hI : FamilyScales Is) (Sf : SolFamily Is) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (k : ℕ)
    (p₀ : BulkCover (Is (k + Sf.N₀)).D) (h : loB t * (Sf.datum hI k).LT < (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))
    (R : ℝ) : HiGen hI Sf k p₀ (loB t)⁻¹ (min R (modelS t)) ∧ 0 < (loB t)⁻¹ := by
  have hB := ars_loB_pos ht.1
  have hB' : 0 < (loB t)⁻¹ := inv_pos.2 hB
  refine ⟨⟨?_, ?_, ?_⟩, hB'⟩
  · have h' : loB t * (Is (k + Sf.N₀)).P.LT < hiS hI Sf k p₀ := h
    have h1 : (loB t)⁻¹ * (loB t * (Is (k + Sf.N₀)).P.LT) < (loB t)⁻¹ * hiS hI Sf k p₀ :=
      mul_lt_mul_of_pos_left h' hB'
    rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul] at h1
    exact h1.le
  · rw [ars_loB_inv_eq ht.1]
    have := ars_w_pos ht.1
    have := ars_w_le_one ht
    nlinarith
  · have hS : min R (modelS t) ≤ modelS t := min_le_right _ _
    have h1 : (loB t)⁻¹ * min R (modelS t) ≤ (loB t)⁻¹ * modelS t := mul_le_mul_of_nonneg_left hS hB'.le
    have h2 : (loB t)⁻¹ * modelS t = t ^ (1 / 4 : ℝ) / 4 := by
      rw [ars_loB_inv_eq ht.1, ars_modelS_eq ht.1]
      have := ars_w_pos ht.1
      field_simp
      ring
    have := ars_w_le_one ht
    nlinarith

/-- NS9. -/
theorem ars_loC_hiGen (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      loB t * (Sf.datum hI k).LT < (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) →
      hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P →
      ∀ R, R ≤ hiRX Sf k → HiGen hI Sf k p₀ (hiErr Sf k) R := by
  obtain ⟨N₁, h⟩ := hsa_hiRX_ge hI 2
  refine ⟨N₁, fun Sf hN t ht k p₀ h1 h2 R hR => ?_⟩
  have hu2 : 2 ≤ hiRX Sf k := h Sf hN k
  have he := ars_err_u hI Sf k
  have he0 := hiErr_nonneg Sf k
  have hLb := ars_Lb hI Sf k
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have h1' : loB t * (Is (k + Sf.N₀)).P.LT < hiS hI Sf k p₀ := h1
  have hw := ars_w_pos ht.1
  have hw1 := ars_w_le_one ht
  have hc : hiC1 t = 1 / (16 / t ^ (1 / 4 : ℝ) + 17) := by
    unfold hiC1 hiW
    rw [ars_modelS_eq ht.1]
    congr 1
    ring
  rw [hc] at h2
  rw [ars_loB_eq ht.1] at h1'
  clear h1 hc
  unfold HiGen
  generalize t ^ (1 / 4 : ℝ) = w at *
  generalize hiRX Sf k = u at *
  generalize hiErr Sf k = e at *
  generalize hiS hI Sf k p₀ = s at *
  generalize (Is (k + Sf.N₀)).P.LT = T at *
  have hu0 : 0 < u := by linarith
  have h16 := ars_pow_big hu2
  have he16 : e ≤ 1 / 16 := by nlinarith [mul_le_mul_of_nonneg_left h16 he0]
  have he_pos : 0 < e := by
    rcases he0.lt_or_eq with h | h
    · exact h
    · rw [← h] at he; norm_num at he
  have hu4 : 0 < u ^ 4 := by positivity
  refine ⟨?_, by linarith, ?_⟩
  · -- `T ≤ e s`
    rw [hLb] at h2
    have hs0 : 0 < s := by
      by_contra hs
      push_neg at hs
      have : 8 / w ^ 2 * T > 0 := by positivity
      have h3 : 8 / w ^ 2 * T < s := h1'
      linarith
    rcases le_or_gt (w ^ 2) (8 * e) with hcase | hcase
    · -- `T < s w²/8 ≤ s e`
      have h3 : 8 / w ^ 2 * T < s := h1'
      have h4 : 8 * T < s * w ^ 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at h3
        linarith
      have : s * w ^ 2 ≤ s * (8 * e) := mul_le_mul_of_nonneg_left hcase hs0.le
      nlinarith
    · -- `w > 8 e`, and `s ≥ T u^16 / (16/w + 17)`
      have hwe : 8 * e < w := by nlinarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)] at h2
      -- `1 * (T u^16...)`: h2 : 1 * Lb-side
      have h3 : T * u ^ 16 ≤ s * (16 / w + 17) := by
        have : 1 * (T * u ^ 16) ≤ s * (16 / w + 17) := h2
        linarith
      have h4 : T * u ^ 16 * w ≤ s * (16 + 17 * w) := by
        have := mul_le_mul_of_nonneg_right h3 hw.le
        have e1 : s * (16 / w + 17) * w = s * (16 + 17 * w) := by field_simp
        linarith
      -- `u^12 w > 8u^8 ≥ 16 + 17 w`
      have hu8 : (256 : ℝ) ≤ u ^ 8 := by nlinarith
      have hew : 8 * e * u ^ 4 = 8 := by nlinarith
      have h5 : 8 < w * u ^ 4 := by nlinarith
      have h6 : 16 + 17 * w ≤ 33 := by linarith
      -- want `T ≤ e s`, i.e. `T u^4 ≤ s` (multiply by u^4 > 0)
      have h7 : T * u ^ 4 * (16 + 17 * w) ≤ s * (16 + 17 * w) := by
        have h8 : T * u ^ 4 * (16 + 17 * w) ≤ T * u ^ 16 * w := by
          have h9 : 16 + 17 * w ≤ u ^ 12 * w := by nlinarith
          have : T * u ^ 4 * (16 + 17 * w) ≤ T * u ^ 4 * (u ^ 12 * w) :=
            mul_le_mul_of_nonneg_left h9 (by positivity)
          have e2 : T * u ^ 4 * (u ^ 12 * w) = T * u ^ 16 * w := by ring
          linarith
        linarith
      have h10 : T * u ^ 4 ≤ s := le_of_mul_le_mul_right h7 (by positivity)
      have : e * (T * u ^ 4) = T := by
        have : e * (T * u ^ 4) = T * (e * u ^ 4) := by ring
        rw [this, he]; ring
      have : e * (T * u ^ 4) ≤ e * s := mul_le_mul_of_nonneg_left h10 he0
      linarith
  · have h1 : e * R ≤ e * u := mul_le_mul_of_nonneg_left hR he0
    have h2 : 4 * u ≤ u ^ 4 := by
      have h3a : (2 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu2 3
      have h3b : u ^ 4 = u * u ^ 3 := by ring
      nlinarith
    have h3 : e * (4 * u) ≤ e * u ^ 4 := mul_le_mul_of_nonneg_left h2 he0
    nlinarith

end Approx
end EinsteinSmallDiameter
