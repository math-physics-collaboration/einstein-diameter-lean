import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux2

/-!
# Helpers for `AtlasModelsBulkHighWeight.lean`, part 3: scales of the family and the core
weight estimate of the upper-bulk charts (`ρ(Ψ_v p)/s` against `min(dist(p, L), L_b/s)` up to `2 hiErr`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem whn_err (LT Lb gs s : ℝ) (hLT : 0 < LT) (hgs : 0 < gs) (hgsLT : gs < LT) (hLTLb : LT < Lb)
    (hs : Real.sqrt (LT * Lb) < s) : (LT + gs) / s ≤ 2 * (LT / Lb) ^ (1 / 4 : ℝ) := by
  have hLb : 0 < Lb := hLT.trans hLTLb
  have hq0 : 0 < LT / Lb := div_pos hLT hLb
  have hq1 : LT / Lb ≤ 1 := (div_le_one hLb).2 hLTLb.le
  have hs0 : 0 < s := lt_of_le_of_lt (Real.sqrt_nonneg _) hs
  have h1 : LT / s ≤ (LT / Lb) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.le_sqrt_of_sq_le
    have hs2 : LT * Lb < s ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ LT * Lb by positivity)
      nlinarith [Real.sqrt_nonneg (LT * Lb)]
    rw [div_pow, div_le_div_iff₀ (by positivity) hLb]
    nlinarith
  have h2 : (LT / Lb) ^ (1 / 2 : ℝ) ≤ (LT / Lb) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hq0 hq1 (by norm_num)
  calc (LT + gs) / s ≤ (2 * LT) / s := by gcongr; linarith
    _ = 2 * (LT / s) := by ring
    _ ≤ 2 * (LT / Lb) ^ (1 / 4 : ℝ) := by linarith

theorem whn_num (LT L gs Pr R1 X : ℝ) (hLT : 0 < LT) (hR1 : 0 < R1) (hX : 2 ≤ X) (hXB : 5 * R1 / Real.pi + 1 ≤ X)
    (hL : L = X ^ 16 * LT) (hgs : gs = 5 * (LT / (2 * L * L)) * LT ^ 2 / Real.pi) (hPr : Pr = R1 * gs) :
    2 * X * Pr < Real.sqrt (LT * L) ∧ 4 * LT ≤ L := by
  have hX0 : 0 < X := by linarith
  have hpi := Real.pi_pos
  constructor
  · have hsq : Real.sqrt (LT * L) = X ^ 8 * LT := by
      rw [show LT * L = (X ^ 8 * LT) ^ 2 by rw [hL]; ring]
      exact Real.sqrt_sq (by positivity)
    rw [hsq]
    have hPr' : 2 * X * Pr = 5 * R1 / Real.pi * LT / X ^ 31 := by
      rw [hPr, hgs, hL]; field_simp
    rw [hPr', div_lt_iff₀ (by positivity)]
    have h1 : 5 * R1 / Real.pi < X ^ 39 := by
      have : X ≤ X ^ 39 := by
        calc X = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 39 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have : X ^ 8 * LT * X ^ 31 = X ^ 39 * LT := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right h1 hLT
  · rw [hL]
    have : (2 : ℝ) ^ 16 ≤ X ^ 16 := pow_le_pow_left₀ (by norm_num) hX 16
    nlinarith


/-! ### Scales of the family -/

theorem whn_Lb_eq (hI : FamilyScales Is) (N : ℕ) : Scales.Lb (Is N).P = (Is N).P.L2 := by
  unfold Scales.Lb
  rw [← hI.L2_eq_L3 N, Real.sqrt_mul_self (Is N).P.L2_pos.le]

theorem whn_4LT (hI : FamilyScales Is) (N : ℕ) : 4 * (Is N).P.LT ≤ Scales.Lb (Is N).P := by
  rw [whn_Lb_eq hI N]; exact (Is N).P.L2_ge

theorem whn_X16 (Sf : SolFamily Is) (k : ℕ) :
    hiRX Sf k ^ 16 = Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT := by
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL : 0 ≤ Scales.Lb (Is (k + Sf.N₀)).P := Real.sqrt_nonneg _
  unfold hiRX famRatio
  rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 (div_nonneg hT.le hL))]
  norm_num

theorem whn_hiRX_ge (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B ≤ hiRX Sf k := by
  obtain ⟨N₁', h⟩ := hI.L2_sq
  set B' : ℝ := max B 0 with hB'
  refine ⟨⌈B' ^ 32⌉₊, fun Sf hN k => ?_⟩
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hX0 : 0 ≤ hiRX Sf k := Real.rpow_nonneg (inv_nonneg.2 (div_nonneg hT.le (Real.sqrt_nonneg _))) _
  have h16 := whn_X16 Sf k
  have hu2 : (Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT) ^ 2 =
      5 / 3 * (((k + Sf.N₀ + N₁' : ℕ)) : ℝ) := by
    rw [whn_Lb_eq hI, div_pow, h (k + Sf.N₀)]
    field_simp
  have hNN : B' ^ 32 ≤ (((k + Sf.N₀ + N₁' : ℕ)) : ℝ) := by
    have h1 := Nat.le_ceil (B' ^ 32)
    have h2 : ((⌈B' ^ 32⌉₊ : ℕ) : ℝ) ≤ (Sf.N₀ : ℝ) := by exact_mod_cast hN
    have h3 : (Sf.N₀ : ℝ) ≤ (((k + Sf.N₀ + N₁' : ℕ)) : ℝ) := by
      have : Sf.N₀ ≤ k + Sf.N₀ + N₁' := by omega
      exact_mod_cast this
    linarith
  have h32 : B' ^ 32 ≤ (hiRX Sf k) ^ 32 := by
    have : (hiRX Sf k) ^ 32 = (Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT) ^ 2 := by
      rw [← h16]; ring
    rw [this, hu2]
    have : (0 : ℝ) ≤ (((k + Sf.N₀ + N₁' : ℕ)) : ℝ) := Nat.cast_nonneg _
    linarith
  have : B' ≤ hiRX Sf k := (pow_le_pow_iff_left₀ (le_max_right B 0) hX0 (by norm_num)).1 h32
  exact (le_max_left B 0).trans this

theorem whn_num_member (hI : FamilyScales Is) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, 2 ≤ hiRX Sf k ∧
      2 * hiRX Sf k * (Is (k + Sf.N₀)).P.R <
        Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) := by
  obtain ⟨R1, hR1, hR⟩ := hI.R_eq
  obtain ⟨N₁, hN⟩ := whn_hiRX_ge hI (max 2 (5 * R1 / Real.pi + 1))
  refine ⟨N₁, fun Sf hS k => ?_⟩
  have hX := hN Sf hS k
  have hX2 : 2 ≤ hiRX Sf k := (le_max_left _ _).trans hX
  refine ⟨hX2, (whn_num _ _ _ _ _ _ (Is (k + Sf.N₀)).P.LT_pos hR1 hX2 ((le_max_right _ _).trans hX) ?_ ?_
    (hR (k + Sf.N₀))).1⟩
  · have := whn_X16 Sf k
    have hT := (Is (k + Sf.N₀)).P.LT_pos
    rw [this]; field_simp
  · have h := hI.gs_eq (k + Sf.N₀)
    rw [h]
    unfold Scales.mt
    rw [← hI.L2_eq_L3 (k + Sf.N₀), ← whn_Lb_eq hI (k + Sf.N₀)]


/-! ### Facts about `s = ρ(x)` -/

theorem whn_rho_bulk (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (q : BulkCover (Is (k + Sf.N₀)).D) :
    (Sf.datum hI k).ρ (Sf.bulkMapD hI k q) =
      min (max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D q))
        (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := by
  show min (max ((Is (k + Sf.N₀)).rM (bulkMap (Is (k + Sf.N₀)) q)) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) = _
  rw [bulkMap_radius]

theorem whn_gs_lt_sqrt (hI : FamilyScales Is) (N : ℕ) :
    (Is N).P.gs < Real.sqrt ((Is N).P.LT * Scales.Lb (Is N).P) := by
  have h1 := fam_gs_lt hI N
  have h2 := fam_LT_lt hI N
  have hT := (Is N).P.LT_pos
  refine lt_of_lt_of_le h1 (Real.le_sqrt_of_sq_le ?_)
  nlinarith

theorem whn_s_gt (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hreg : RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀)) :
    Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀ := hreg

theorem whn_s_pos (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) :
    0 < hiS hI Sf k p₀ := (hi_scale hI Sf k p₀).pos

theorem whn_s_le_Lb (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) :
    hiS hI Sf k p₀ ≤ Scales.Lb (Is (k + Sf.N₀)).P := (hi_scale hI Sf k p₀).le

theorem whn_s_le_rmin (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hreg : RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀)) :
    hiS hI Sf k p₀ ≤ rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p₀) := by
  have hs := whn_s_gt hI Sf k p₀ hreg
  have hg := whn_gs_lt_sqrt hI (k + Sf.N₀)
  have e : hiS hI Sf k p₀ = min (max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := whn_rho_bulk hI Sf k p₀
  have hmin : hiS hI Sf k p₀ ≤ max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs := by rw [e]; exact min_le_left _ _
  rcases le_total (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs with h | h
  · rw [max_eq_right h] at hmin; linarith
  · rw [max_eq_left h] at hmin; exact hmin

/-- In the coarse regime (`s < L_b`) the cap of `ρ` is inactive: `r(x) ≤ s`. -/
theorem whn_rmin_le_s (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hlt : hiS hI Sf k p₀ < Scales.Lb (Is (k + Sf.N₀)).P) :
    rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D p₀) ≤
      hiS hI Sf k p₀ := by
  have e : hiS hI Sf k p₀ = min (max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs) (Scales.Lb (Is (k + Sf.N₀)).P) := whn_rho_bulk hI Sf k p₀
  by_cases hmx : max (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
      (bulkProj (Is (k + Sf.N₀)).D p₀)) (Is (k + Sf.N₀)).P.gs ≤ Scales.Lb (Is (k + Sf.N₀)).P
  · rw [e, min_eq_left hmx]; exact le_max_left _ _
  · push_neg at hmx
    rw [e, min_eq_right hmx.le] at hlt
    exact absurd hlt (lt_irrefl _)


/-! ### The core weight estimate -/

theorem whn_err_member (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hreg : RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀)) :
    ((Is (k + Sf.N₀)).P.LT + (Is (k + Sf.N₀)).P.gs) / hiS hI Sf k p₀ ≤ 2 * hiErr Sf k := by
  have := whn_err (Is (k + Sf.N₀)).P.LT (Scales.Lb (Is (k + Sf.N₀)).P) (Is (k + Sf.N₀)).P.gs (hiS hI Sf k p₀)
    (Is (k + Sf.N₀)).P.LT_pos (Is (k + Sf.N₀)).P.gs_pos (fam_gs_lt hI _) (fam_LT_lt hI _) (whn_s_gt hI Sf k p₀ hreg)
  exact this

/-- **Core weight estimate.** For `v` with `dist(v, L) ≥ 1/X` and `p` with `|p − v| ≤ dist(v, L)/2`:
`|ρ(Ψ_v p)/s − min(dist(p, L), L_b/s)| ≤ 2 hiErr`, `Ψ_v p = bulkMap(bulkChartUp(c_v, s, p − v))`. -/
theorem whn_core (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (hreg : RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀)) (hX : 2 ≤ hiRX Sf k)
    (hnum : 2 * hiRX Sf k * (Is (k + Sf.N₀)).P.R < Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P))
    (v p : E7)
    (hv : 1 / hiRX Sf k ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
    (hpv : ‖p - v‖ ≤ infDist v (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)) / 2) :
    |(Sf.datum hI k).ρ (Sf.bulkMapD hI k (bulkChartUp (Is (k + Sf.N₀))
          (mdlCentre (Is (k + Sf.N₀)) p₀ (hiS hI Sf k p₀) v) (hiS hI Sf k p₀) (p - v))) / hiS hI Sf k p₀ -
        min (infDist p (whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) (hiS hI Sf k p₀)))
          (Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀)| ≤ 2 * hiErr Sf k := by
  set s := hiS hI Sf k p₀ with hsdef
  set L := whL (Is (k + Sf.N₀)).P (bulkProj (Is (k + Sf.N₀)).D p₀) s with hL
  have hs0 : 0 < s := whn_s_pos hI Sf k p₀
  have hsgt := whn_s_gt hI Sf k p₀ hreg
  have hX0 : 0 < hiRX Sf k := by linarith
  set δ := infDist v L with hδ
  have hδ0 : 0 < δ := lt_of_lt_of_le (one_div_pos.2 hX0) hv
  -- the margin
  set c := s * δ / 2 with hc
  have hcR : (Is (k + Sf.N₀)).P.R < c := by
    have h1 : s / (2 * hiRX Sf k) ≤ s * δ / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ hiRX Sf k * δ := by
        have := (div_le_iff₀ hX0).1 (by simpa [div_eq_mul_inv, mul_comm] using hv : 1 / hiRX Sf k ≤ δ)
        linarith
      nlinarith
    have h2 : (Is (k + Sf.N₀)).P.R < s / (2 * hiRX Sf k) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  have hmar : ∀ t ∈ Icc (0 : ℝ) 1, c ≤ s * infDist (v + t • (p - v)) L := by
    intro t ht
    have h1 : δ ≤ infDist (v + t • (p - v)) L + dist v (v + t • (p - v)) :=
      infDist_le_infDist_add_dist
    have h2 : dist v (v + t • (p - v)) ≤ δ / 2 := by
      rw [dist_eq_norm, show v - (v + t • (p - v)) = -(t • (p - v)) by abel, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖p - v‖ ≤ 1 * ‖p - v‖ := by gcongr; exact ht.2
        _ ≤ δ / 2 := by linarith
    have : δ / 2 ≤ infDist (v + t • (p - v)) L := by linarith
    rw [hc]
    nlinarith
  have hrho := whx_rho (Is (k + Sf.N₀)) p₀ s hs0 v p c hcR hmar
  rw [← whn_rho_bulk hI Sf k (bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ s v) s (p - v))] at hrho
  have hD0 : 0 ≤ infDist p L := infDist_nonneg
  have hm : s * min (infDist p L) (Scales.Lb (Is (k + Sf.N₀)).P / s) = min (s * infDist p L) (Scales.Lb (Is (k + Sf.N₀)).P) := by
    rw [mul_min_of_nonneg _ _ hs0.le]
    congr 1
    field_simp
  have hE := whn_err_member hI Sf k p₀ hreg
  rw [← hm] at hrho
  set ρv := (Sf.datum hI k).ρ (Sf.bulkMapD hI k (bulkChartUp (Is (k + Sf.N₀)) (mdlCentre (Is (k + Sf.N₀)) p₀ s v) s (p - v)))
  set mm := min (infDist p L) (Scales.Lb (Is (k + Sf.N₀)).P / s)
  have e : ρv / s - mm = (ρv - s * mm) / s := by field_simp
  rw [e, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  have := hrho.trans (show (Is (k + Sf.N₀)).P.LT + (Is (k + Sf.N₀)).P.gs ≤ 2 * hiErr Sf k * s by
    have := (div_le_iff₀ hs0).1 hE
    linarith)
  exact this

end Approx
end EinsteinSmallDiameter
