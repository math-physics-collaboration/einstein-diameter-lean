import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux3

/-!
Helpers for `AtlasModelsArrScales.lean`: the `ArrHyp` lemmas NS7 and NS8.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem ars_gs_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    (Is (k + Sf.N₀)).P.gs * hiRX Sf k ^ 32 ≤ (Is (k + Sf.N₀)).P.LT := by
  rw [ars_gs hI Sf k]
  have hu := ars_u_pos hI Sf k
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hp := Real.pi_gt_three
  generalize hiRX Sf k = u at *
  generalize (Is (k + Sf.N₀)).P.LT = T at *
  have h32 : 0 < u ^ 32 := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have : 0 < T * u ^ 32 := by positivity
  nlinarith

theorem ars_far {u : ℝ} (hu : 4 ≤ u) : 8 * (u + 2) ≤ u ^ 8 := by
  have h1 : (4 : ℝ) ^ 7 ≤ u ^ 7 := pow_le_pow_left₀ (by norm_num) hu 7
  have h2 : u ^ 8 = u * u ^ 7 := by ring
  nlinarith

theorem ars_big {u : ℝ} (hu : 2 ≤ u) : 32 * u ^ 5 ≤ u ^ 32 := by
  have h1 : (2 : ℝ) ^ 27 ≤ u ^ 27 := pow_le_pow_left₀ (by norm_num) hu 27
  have h2 : u ^ 32 = u ^ 5 * u ^ 27 := by ring
  have h3 : 0 < u ^ 5 := by positivity
  nlinarith

/-- The arithmetic of NS8. -/
theorem ars_lo_real (T gs R₁ u s R e : ℝ) (hT : 0 < T) (hgs : 0 < gs) (hR₁ : 0 < R₁)
    (hu : 1700 * R₁ + 4 ≤ u) (hgsu : gs * u ^ 32 ≤ T) (hs1 : T / 32 < s) (hs2 : s ≤ T * u ^ 8)
    (hR0 : 0 ≤ R) (hRu : R ≤ u) (he : e * u ^ 4 = 1) (he0 : 0 ≤ e) :
    50 * (R₁ * gs) * R ≤ s ∧ 8 * (R + 2) * s ≤ T * u ^ 16 ∧ gs * R ^ 3 / s ≤ e := by
  have hu4 : 4 ≤ u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hs0 : 0 < s := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have h1 : u ^ 2 ≤ u ^ 32 := pow_le_pow_right₀ hu1 (by norm_num)
    have h2 : gs * u ^ 2 ≤ gs * u ^ 32 := mul_le_mul_of_nonneg_left h1 hgs.le
    have h3 : R₁ * 1700 ≤ u := by linarith
    have h4 : (R₁ * 1700) * (50 * gs * u) ≤ u * (50 * gs * u) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    have h5 : 50 * (R₁ * gs) * R ≤ 50 * (R₁ * gs) * u :=
      mul_le_mul_of_nonneg_left hRu (by positivity)
    nlinarith
  · have h1 := ars_far hu4
    have h2 : 8 * (R + 2) ≤ u ^ 8 := by linarith
    have h3 : 8 * (R + 2) * s ≤ u ^ 8 * s := mul_le_mul_of_nonneg_right h2 hs0.le
    have h4 : u ^ 8 * s ≤ u ^ 8 * (T * u ^ 8) := mul_le_mul_of_nonneg_left hs2 (by positivity)
    have h5 : u ^ 8 * (T * u ^ 8) = T * u ^ 16 := by ring
    linarith
  · rw [div_le_iff₀ hs0]
    -- `g_s R³ ≤ g_s u³ = e · g_s u⁷ ≤ e T/32 < e s` (`32 u⁷ ≤ u³²`)
    have h1 : 32 * u ^ 7 ≤ u ^ 32 := by
      have h1a : (2 : ℝ) ^ 25 ≤ u ^ 25 := pow_le_pow_left₀ (by norm_num) (by linarith) 25
      have h1b : u ^ 32 = u ^ 7 * u ^ 25 := by ring
      have h1c : 0 < u ^ 7 := by positivity
      nlinarith
    have h2 : 32 * (gs * u ^ 7) ≤ gs * u ^ 32 := by nlinarith
    have h3 : gs * u ^ 7 ≤ T / 32 := by linarith
    have h4 : gs * u ^ 3 = e * (gs * u ^ 7) := by
      have : e * (gs * u ^ 7) = gs * u ^ 3 * (e * u ^ 4) := by ring
      rw [this, he]; ring
    have h5 : e * (gs * u ^ 7) ≤ e * (T / 32) := mul_le_mul_of_nonneg_left h3 he0
    have h6 : gs * R ^ 3 ≤ gs * u ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR0 hRu 3) hgs.le
    have h7 : e * (T / 32) ≤ e * s := mul_le_mul_of_nonneg_left hs1.le he0
    linarith

/-- NS8. -/
theorem ars_lo_arrHyp (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ AH : AtiyahHitchinData,
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
        RegBulkLow hI Sf k t (Sf.bulkMapD hI k p₀) →
        (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) ≤ loB t * (Sf.datum hI k).LT →
        ∀ fr : ArrFrame, ArrFrameAt (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) fr →
        ∀ R, modelRlo AH ≤ R → R ≤ hiRX Sf k →
          ArrHyp hI Sf k p₀ fr R ∧ 0 ≤ arrErr3 hI Sf k p₀ R ∧ arrErr3 hI Sf k p₀ R ≤ 2 * hiErr Sf k ∧
            arrN₀ (Is (k + Sf.N₀)).P (hiS hI Sf k p₀) ≤ 2 * (⌈loB t⌉₊ + 1) := by
  obtain ⟨R₁, hR₁pos, hR₁⟩ := hI.R_eq
  obtain ⟨N₁, h⟩ := hsa_hiRX_ge hI (1700 * R₁ + 4)
  refine ⟨N₁, fun Sf hN AH t ht k p₀ hreg hρ fr hfr R hRlo hRhi => ?_⟩
  have hu := h Sf hN k
  have hAH := AH.two_lt_R₁
  have hR2 : 4 ≤ R := by unfold modelRlo at hRlo; linarith
  have hgs := (Is (k + Sf.N₀)).P.gs_pos
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hgsu := ars_gs_le hI Sf k
  have he := ars_err_u hI Sf k
  have he0 := hiErr_nonneg Sf k
  have hLb := ars_Lb hI Sf k
  have hs1 : (Is (k + Sf.N₀)).P.LT / 32 < hiS hI Sf k p₀ := hreg.1
  have hs2' : hiS hI Sf k p₀ ≤ Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) := hreg.2
  have hu0 := ars_u_pos hI Sf k
  have hs2 : hiS hI Sf k p₀ ≤ (Is (k + Sf.N₀)).P.LT * hiRX Sf k ^ 8 := by
    refine hs2'.trans (le_of_eq ?_)
    rw [hLb]
    have : (Is (k + Sf.N₀)).P.LT * ((Is (k + Sf.N₀)).P.LT * hiRX Sf k ^ 16) =
        ((Is (k + Sf.N₀)).P.LT * hiRX Sf k ^ 8) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hs0 : 0 < hiS hI Sf k p₀ := by linarith
  obtain ⟨a1, a2, a3⟩ := ars_lo_real _ _ R₁ _ _ R _ hT hgs hR₁pos hu hgsu hs1 hs2 (by linarith) hRhi he he0
  have hRP : (Is (k + Sf.N₀)).P.R = R₁ * (Is (k + Sf.N₀)).P.gs := hR₁ _
  refine ⟨⟨hfr, by linarith, hRhi, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hRP]; exact a1
  · rw [hLb]; exact a2
  · exact (le_trans (arrErr_le_arrErr3 hI Sf k p₀ (by linarith)).1 (arrErr_le_arrErr3 hI Sf k p₀ (by linarith)).2.2)
  · unfold arrErr3
    linarith
  · exact arrN₀_le _ hρ

end Approx
end EinsteinSmallDiameter
