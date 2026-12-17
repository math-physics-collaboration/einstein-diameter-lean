import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmoothAux1

/-!
# Helpers for `AtlasModelsBulkHighSmooth.lean`, part 2: numerics (`4 X R_P < √(L_T L_b)`)
and the two lemmas `msm_hiV`, `msm_hiIV` (instantiations of `msm_psi_smooth`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem msm_num (LT L gs Pr R1 X : ℝ) (hLT : 0 < LT) (hR1 : 0 < R1) (hX : 2 ≤ X) (hXB : 10 * R1 / Real.pi + 1 ≤ X)
    (hL : L = X ^ 16 * LT) (hgs : gs = 5 * (LT / (2 * L * L)) * LT ^ 2 / Real.pi) (hPr : Pr = R1 * gs) :
    4 * X * Pr < Real.sqrt (LT * L) := by
  have hX0 : 0 < X := by linarith
  have hpi := Real.pi_pos
  have hsq : Real.sqrt (LT * L) = X ^ 8 * LT := by
    rw [show LT * L = (X ^ 8 * LT) ^ 2 by rw [hL]; ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsq]
  have hPr' : 4 * X * Pr = 10 * R1 / Real.pi * LT / X ^ 31 := by
    rw [hPr, hgs, hL]; field_simp; norm_num
  rw [hPr', div_lt_iff₀ (by positivity)]
  have h1 : 10 * R1 / Real.pi < X ^ 39 := by
    have : X ≤ X ^ 39 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have : X ^ 8 * LT * X ^ 31 = X ^ 39 * LT := by ring
  rw [this]
  exact mul_lt_mul_of_pos_right h1 hLT

theorem msm_num_member (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, 2 ≤ hiRX Sf k ∧
      4 * hiRX Sf k * (Is (k + Sf.N₀)).P.R <
        Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) := by
  obtain ⟨R1, hR1, hR⟩ := hI.R_eq
  obtain ⟨N₁, hN⟩ := whn_hiRX_ge hI (max 2 (10 * R1 / Real.pi + 1))
  refine ⟨N₁, fun Sf hS k => ?_⟩
  have hX := hN Sf hS k
  have hX2 : 2 ≤ hiRX Sf k := (le_max_left _ _).trans hX
  refine ⟨hX2, msm_num _ _ _ _ _ _ (Is (k + Sf.N₀)).P.LT_pos hR1 hX2 ((le_max_right _ _).trans hX) ?_ ?_
    (hR (k + Sf.N₀))⟩
  · have := whn_X16 Sf k
    have hT := (Is (k + Sf.N₀)).P.LT_pos
    rw [this]; field_simp
  · have h := hI.gs_eq (k + Sf.N₀)
    rw [h]
    unfold Scales.mt
    rw [← hI.L2_eq_L3 (k + Sf.N₀), ← whn_Lb_eq hI (k + Sf.N₀)]

/-- Moving by `‖y‖ ≤ 3/2 · min 1 (δ/2)` loses at most `3δ/4`. -/
theorem msm_quarter (L : Set E7) (v y : E7) (hy : ‖y‖ ≤ 3 / 2 * min 1 (infDist v L / 2)) :
    infDist v L / 4 ≤ infDist (v + y) L := by
  have h1 : infDist v L ≤ infDist (v + y) L + dist v (v + y) := infDist_le_infDist_add_dist
  have h2 : dist v (v + y) = ‖y‖ := by
    rw [dist_eq_norm, show v - (v + y) = -y by abel, norm_neg]
  have h3 : ‖y‖ ≤ 3 / 2 * (infDist v L / 2) := hy.trans (by gcongr; exact min_le_right _ _)
  linarith

/-- The common margin constant: `R_P < s/(4X)` from `4 X R_P < s`. -/
theorem msm_c_pos {X R s : ℝ} (hX : 0 < X) (h : 4 * X * R < s) : R < s / (4 * X) := by
  rw [lt_div_iff₀ (by positivity)]; linarith

theorem msm_hiV (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) := by
  obtain ⟨N₁, hN⟩ := msm_num_member hI
  refine ⟨N₁, fun Sf hT k p₀ hreg R hRlo hRhi v => ?_⟩
  obtain ⟨hX2, hnum⟩ := hN Sf hT.2.2.2 k
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hs0 := whn_s_pos hI Sf k p₀
  have hsgt := whn_s_gt hI Sf k p₀ hreg
  have hX0 : 0 < hiRX Sf k := by linarith
  unfold hiPsi
  refine msm_psi_smooth (Is (k + Sf.N₀)) p₀ hs0 _ (by linarith) ?_ v
  intro v' hv'
  refine ⟨hiS hI Sf k p₀ / (4 * hiRX Sf k), msm_c_pos hX0 (hnum.trans hsgt), fun y hy => ?_⟩
  have hq := msm_quarter (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) v' y hy
  have hd : 1 / hiRX Sf k ≤ infDist v' (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    (one_div_le_one_div_of_le (by linarith) hRhi).trans hv'.2
  have : 1 / (4 * hiRX Sf k) ≤ infDist (v' + y) (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) := by
    have e : 1 / (4 * hiRX Sf k) = (1 / hiRX Sf k) / 4 := by field_simp
    rw [e]; linarith
  calc hiS hI Sf k p₀ / (4 * hiRX Sf k) = hiS hI Sf k p₀ * (1 / (4 * hiRX Sf k)) := by ring
    _ ≤ _ := by gcongr

theorem msm_hiIV (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) := by
  obtain ⟨N₁, hN⟩ := msm_num_member hI
  refine ⟨N₁, fun Sf hT k p₀ hreg t ht _ hne R hRlo hRhi v => ?_⟩
  obtain ⟨hX2, hnum⟩ := hN Sf hT.2.2.2 k
  have hR4 : 4 < R := (four_lt_modelRlo Yc.ah).trans_le hRlo
  have hS2 := whl_modelS_ge t ht
  have hs0 := whn_s_pos hI Sf k p₀
  have hsgt := whn_s_gt hI Sf k p₀ hreg
  have hX0 : 0 < hiRX Sf k := by linarith
  unfold hiPsi
  refine msm_psi_smooth (Is (k + Sf.N₀)) p₀ hs0 _ (lt_min (by linarith) (by linarith)) ?_ v
  intro v' hv'
  refine ⟨hiS hI Sf k p₀ / (4 * hiRX Sf k), msm_c_pos hX0 (hnum.trans hsgt), fun y hy => ?_⟩
  have hLcl : (hiMIV hI Sf k p₀ t hne).L = ⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀)
      (hiS hI Sf k p₀) (hiW t), (Q : Set E7) := rfl
  have hradeq : (hiMIV hI Sf k p₀ t hne).rad v' = min 1 (infDist v' (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) := rfl
  rw [hradeq] at hy
  have hq := msm_quarter _ v' y hy
  have hd : 1 / hiRX Sf k ≤ infDist v' (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have h1 : 1 / min R (modelS t) ≤ infDist v' (hiMIV hI Sf k p₀ t hne).L := hv'.2
    rw [hLcl] at h1
    exact (one_div_le_one_div_of_le (by linarith) hRhi).trans
      ((one_div_le_one_div_of_le (lt_min (by linarith) (by linarith)) (min_le_left _ _)).trans h1)
  have hnorm : ‖v'‖ ≤ modelS t := hv'.1.trans (min_le_right _ _)
  have hy1 : ‖y‖ ≤ 3 / 2 := hy.trans (by
    have : min 1 (infDist v' (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) / 2) ≤ 1 := min_le_left _ _
    linarith)
  have hall := msm_infDist_all (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t) (v' + y)
  have hW : 1 ≤ hiW t - ‖v' + y‖ := by
    have := norm_add_le v' y
    unfold hiW; linarith
  have h4 : 1 / (4 * hiRX Sf k) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hcl : 1 / (4 * hiRX Sf k) ≤ infDist (v' + y) (⋃ Q ∈ mdlLcl (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀) (hiW t), (Q : Set E7)) := by
    have e : 1 / (4 * hiRX Sf k) = (1 / hiRX Sf k) / 4 := by field_simp
    rw [e]; linarith
  have hmin : 1 / (4 * hiRX Sf k) ≤ infDist (v' + y) (whL (Is (k + Sf.N₀)).P
      (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) :=
    le_trans (le_min hcl (h4.trans hW)) hall
  calc hiS hI Sf k p₀ / (4 * hiRX Sf k) = hiS hI Sf k p₀ * (1 / (4 * hiRX Sf k)) := by ring
    _ ≤ _ := by gcongr

end Approx
end EinsteinSmallDiameter
