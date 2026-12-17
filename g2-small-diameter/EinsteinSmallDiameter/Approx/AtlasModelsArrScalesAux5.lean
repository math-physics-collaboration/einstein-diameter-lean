import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux4

/-!
Helpers for `AtlasModelsArrScales.lean`: the coarse `ArrHyp` lemma NS7.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- `100 R₁ w³ < 1` for `w = t^{1/4}`, `t < nearT0 R₁`. -/
theorem ars_near_w3 {R₁ t : ℝ} (hR : 0 < R₁) (ht : 0 < t) (htN : t < nearT0 R₁) :
    100 * R₁ * (t ^ (1 / 4 : ℝ)) ^ 3 < 1 := by
  unfold nearT0 at htN
  have h0 : 0 < (100 * R₁)⁻¹ := by positivity
  have h1 : t ^ (3 / 4 : ℝ) < ((100 * R₁)⁻¹ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.rpow_lt_rpow ht.le htN (by norm_num)
  rw [← Real.rpow_mul h0.le] at h1
  have h2 : (4 / 3 : ℝ) * (3 / 4) = 1 := by norm_num
  rw [h2, Real.rpow_one] at h1
  have h3 : (t ^ (1 / 4 : ℝ)) ^ 3 = t ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [h3]
  have h4 : 100 * R₁ * (100 * R₁)⁻¹ = 1 := by field_simp
  have h5 : 100 * R₁ * t ^ (3 / 4 : ℝ) < 100 * R₁ * (100 * R₁)⁻¹ :=
    mul_lt_mul_of_pos_left h1 (by positivity)
  linarith

/-- The arithmetic of NS7. -/
theorem ars_near_real (T gs R₁ u s R S w : ℝ) (hT : 0 < T) (hgs : 0 < gs) (hR₁ : 0 < R₁)
    (hu : 4 ≤ u) (hw : 0 < w) (hw1 : w ≤ 1) (hS : S = 2 / w) (hw3 : 100 * R₁ * w ^ 3 < 1)
    (hs1 : gs < w ^ 4 * s) (hs2 : s ≤ T / 32) (hR0 : 0 ≤ R) (hRS : R ≤ S) (hRu : R ≤ u) :
    50 * (R₁ * gs) * R ≤ s ∧ 8 * (R + 2) * s ≤ T * u ^ 16 ∧ gs * R ^ 3 / s ≤ 8 * w := by
  have hs0 : 0 < s := by
    by_contra h
    push_neg at h
    have : 0 ≤ w ^ 4 * s := by nlinarith [pow_pos hw 4]
    nlinarith [pow_pos hw 4]
  have hw4 : 0 < w ^ 4 := pow_pos hw 4
  have hgsR : gs * R ≤ gs * S := mul_le_mul_of_nonneg_left hRS hgs.le
  have hgsS : gs * S = 2 * gs / w := by rw [hS]; ring
  refine ⟨?_, ?_, ?_⟩
  · -- `50 R₁ gs R ≤ 100 R₁ gs / w ≤ gs / w⁴ < s`
    have h1 : 50 * (R₁ * gs) * R ≤ 50 * (R₁ * gs) * S :=
      mul_le_mul_of_nonneg_left hRS (by positivity)
    have h2 : 50 * (R₁ * gs) * S = 100 * R₁ * gs / w := by rw [hS]; field_simp; ring
    have h3 : 100 * R₁ * gs / w ≤ s := by
      rw [div_le_iff₀ hw]
      -- `100 R₁ gs ≤ s w`; from `gs < w⁴ s` and `100 R₁ w³ < 1`
      have : 100 * R₁ * gs ≤ 100 * R₁ * (w ^ 4 * s) :=
        mul_le_mul_of_nonneg_left hs1.le (by positivity)
      have h4 : 100 * R₁ * (w ^ 4 * s) = (100 * R₁ * w ^ 3) * (w * s) := by ring
      have h5 : (100 * R₁ * w ^ 3) * (w * s) ≤ 1 * (w * s) :=
        mul_le_mul_of_nonneg_right hw3.le (by positivity)
      nlinarith
    linarith
  · have h1 := ars_far hu
    have h2 : 8 * (R + 2) ≤ u ^ 8 := by linarith
    have h3 : 8 * (R + 2) * s ≤ u ^ 8 * s := mul_le_mul_of_nonneg_right h2 hs0.le
    have hu1 : 1 ≤ u := by linarith
    have h4 : u ^ 8 ≤ u ^ 16 := pow_le_pow_right₀ hu1 (by norm_num)
    have h5 : u ^ 8 * s ≤ u ^ 16 * (T / 32) := mul_le_mul h4 hs2 hs0.le (by positivity)
    nlinarith [pow_pos (show (0 : ℝ) < u by linarith) 16]
  · rw [div_le_iff₀ hs0]
    -- `gs R³ ≤ gs S³ = 8 gs / w³ < 8 w s`
    have hR3 : R ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ hR0 hRS 3
    have hS3 : S ^ 3 = 8 / w ^ 3 := by rw [hS, div_pow]; norm_num
    have h1 : gs * R ^ 3 ≤ gs * (8 / w ^ 3) := by rw [← hS3]; exact mul_le_mul_of_nonneg_left hR3 hgs.le
    have hw3' : 0 < w ^ 3 := pow_pos hw 3
    have h2 : gs * (8 / w ^ 3) = 8 * gs / w ^ 3 := by ring
    have h3 : 8 * gs / w ^ 3 ≤ 8 * (w ^ 4 * s) / w ^ 3 := by
      apply div_le_div_of_nonneg_right _ hw3'.le; linarith
    have h4 : 8 * (w ^ 4 * s) / w ^ 3 = 8 * w * s := by field_simp
    linarith

/-- NS7. -/
theorem ars_near_arrHyp (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ (AH : AtiyahHitchinData) (R₁ : ℝ),
      (∀ N, (Is N).P.R = R₁ * (Is N).P.gs) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, t < nearT0 R₁ → ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
        RegNear hI Sf k t (Sf.bulkMapD hI k p₀) →
        ∀ fr : ArrFrame, ArrFrameAt (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) fr →
        ∀ R, modelRlo AH ≤ R → R ≤ hiRX Sf k →
          ArrHyp hI Sf k p₀ fr (min R (modelS t)) ∧ 0 ≤ arrErr3 hI Sf k p₀ (min R (modelS t)) ∧
            arrErr3 hI Sf k p₀ (min R (modelS t)) ≤ hiErr Sf k + 8 * t ^ (1 / 4 : ℝ) ∧
            arrN₀ (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ≤ 2 * (⌈(1 / 32 : ℝ)⌉₊ + 1) := by
  obtain ⟨N₁, h⟩ := hsa_hiRX_ge hI 4
  refine ⟨N₁, fun Sf hN AH R₁ hR₁ t ht htN k p₀ hreg fr hfr R hRlo hRhi => ?_⟩
  have hu := h Sf hN k
  have hAH := AH.two_lt_R₁
  have hR2 : 4 ≤ R := by unfold modelRlo at hRlo; linarith
  have hgs := (Is (k + Sf.N₀)).P.gs_pos
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hR1 : 2 < R₁ := ars_R₁_gt_two (Is (k + Sf.N₀)) (hR₁ _)
  have hLb := ars_Lb hI Sf k
  have hu0 := ars_u_pos hI Sf k
  have hgsd : (Sf.datum hI k).gs = (Is (k + Sf.N₀)).P.gs := rfl
  have hLT : (Sf.datum hI k).LT = (Is (k + Sf.N₀)).P.LT := rfl
  have hs2 : hiS hI Sf k p₀ ≤ (Is (k + Sf.N₀)).P.LT / 32 := by rw [← hLT]; exact hreg.1
  have hs1' : (Is (k + Sf.N₀)).P.gs < t * hiS hI Sf k p₀ := by rw [← hgsd]; exact hreg.2
  have hw := ars_w_pos ht.1
  have hw1 := ars_w_le_one ht
  have hw4 : t = (t ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
  have hs1 : (Is (k + Sf.N₀)).P.gs < (t ^ (1 / 4 : ℝ)) ^ 4 * hiS hI Sf k p₀ := by
    rw [← hw4]; exact hs1'
  have hw3 := ars_near_w3 (by linarith) ht.1 htN
  have hSge := ars_modelS_ge_two ht
  have hRmle : min R (modelS t) ≤ R := min_le_left _ _
  have hRmS : min R (modelS t) ≤ modelS t := min_le_right _ _
  have hRm2 : 2 ≤ min R (modelS t) := le_min (by linarith) hSge
  obtain ⟨a1, a2, a3⟩ := ars_near_real _ _ R₁ _ _ (min R (modelS t)) (modelS t) _ hT hgs (by linarith) hu hw hw1
    (ars_modelS_eq ht.1) hw3 hs1 hs2 (by linarith) hRmS (hRmle.trans hRhi)
  have hRP : (Is (k + Sf.N₀)).P.R = R₁ * (Is (k + Sf.N₀)).P.gs := hR₁ _
  refine ⟨⟨hfr, hRm2, hRmle.trans hRhi, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hRP]; exact a1
  · rw [hLb]; exact a2
  · exact le_trans (arrErr_le_arrErr3 hI Sf k p₀ (by linarith)).1 (arrErr_le_arrErr3 hI Sf k p₀ (by linarith)).2.2
  · unfold arrErr3
    linarith
  · exact arrN₀_le _ (by rw [one_div]; rw [← one_div]; linarith [hs2])

end Approx
end EinsteinSmallDiameter
