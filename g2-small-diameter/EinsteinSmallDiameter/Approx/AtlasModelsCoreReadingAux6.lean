import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2
import EinsteinSmallDiameter.Approx.AtlasBulkRawAux5

/-!
# AtlasModelsCoreReadingAux6: scale facts and the exponent count of `coH_reading`

Exponent count: `ε = g_s/L_T`, `κ = g_s/s ∈ [1/R, 1]`,
shear `e = s (t₀+τ)₁ L_T/(L₂L₃)` with `s L_T/(L₂L₃) ≤ s/(16L_T) = ε/(16κ) ≤ εR/16`, so `|e| ≤ εR(R+1)/16 ≤ 1` (NOT `R/512`: the
earlier hand-over bounded `s/L_T` by `1/32` only). Transfer loss `‖B‖³(1 + Λ + 2Λ²) ≤ 8(1 + 2aR + 8a²R²) ≤ 88a²R²`, so the error is
`88a²|K(A)||C| R² ε log(1/ε) + Cg ε(R+1) ≤ (88a²|K(A)||C| + 2Cg) ε^{1/4}` for `1 ≤ R ≤ ε^{-1/8}`: margin `ε^{1/2} log(1/ε)`; no change of
`coRX`/`coErr` is needed.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA6

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **CR-6a.** `ρ ≥ g_s` everywhere (`ρ = min (max r_M g_s) L_b`, `g_s < L_T < L_b`: `mkDatum`, `fam_gs_lt`,
`fam_LT_lt`; compare `rhoI` and `hi_scale`). -/
theorem coRA_s_ge (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (x : (Sf.datum hI k).M) :
    (Is (k + Sf.N₀)).P.gs ≤ (Sf.datum hI k).ρ x := by
  have h1 := (Sf.datum hI k).gs_lt
  have h2 := (Sf.datum hI k).LT_lt
  exact le_min (le_max_right _ _) (h1.trans h2).le

/-- Late members have small `ε` (from `abr_eps_tendsto`). -/
theorem coRA_eps_small (hI : FamilyScales Is) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, Scales.ε (Is (k + Sf.N₀)).P ≤ ε₀ := by
  have h := (abr_eps_tendsto hI).eventually (Iic_mem_nhds hε₀)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 h
  exact ⟨N₁, fun Sf hS k => hN₁ _ (by omega)⟩

theorem coRA_r8 {ε R : ℝ} (hε0 : 0 < ε) (hR0 : 0 ≤ R) (hRX : R ≤ ε⁻¹ ^ (1 / 8 : ℝ)) : R ^ 8 ≤ ε⁻¹ := by
  calc R ^ 8 ≤ (ε⁻¹ ^ (1 / 8 : ℝ)) ^ 8 := pow_le_pow_left₀ hR0 hRX 8
    _ = ε⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hε0.le)]; norm_num

/-- **CR-6b (tail inequalities).** For `ε ≤ 1/1000`, `r₁ = L_T/4`, `1 ≤ R ≤ ε^{-1/8}`: `g_s(R+1) < r_c = L_T/8`,
`g_s(R+1) < r₁`, `g_s ≤ L_T`, `0 < ε ≤ 1`.
Plan: `g_s(R+1)/L_T = ε(R+1) ≤ 2εR ≤ 2ε^{7/8} ≤ 2·1000^{-7/8} < 1/8` (`Real.rpow` monotonicity: `R ≤ ε^{-1/8}` gives
`εR ≤ ε^{7/8}`; `ε^{7/8} ≤ ε^{1/2}·1 ≤ (1/1000)^{1/2} < 1/16`). -/
theorem coRA_tail_ineq (P : Params) (hr1 : P.r1 = P.LT / 4) (hε : Scales.ε P ≤ 1 / 1000) {R : ℝ} (hR1 : 1 ≤ R)
    (hRX : R ≤ (Scales.ε P)⁻¹ ^ (1 / 8 : ℝ)) :
    P.gs * (R + 1) < Scales.rc P ∧ P.gs * (R + 1) < P.r1 ∧ P.gs ≤ P.LT ∧ 0 < Scales.ε P ∧ Scales.ε P ≤ 1 := by
  have hT := P.LT_pos
  have hg := P.gs_pos
  have hε0 : 0 < Scales.ε P := div_pos hg hT
  set ε := Scales.ε P with hεd
  have h8 := coRA_r8 hε0 (by linarith) hRX
  have hεR8 : (ε * R) ^ 8 ≤ ε ^ 7 := by
    rw [mul_pow]
    calc ε ^ 8 * R ^ 8 ≤ ε ^ 8 * ε⁻¹ := by gcongr
      _ = ε ^ 7 := by field_simp
  have h7 : ε ^ 7 ≤ (1 / 1000) ^ 7 := pow_le_pow_left₀ hε0.le hε 7
  have hεR : ε * R < 1 / 16 := by
    by_contra hc
    push Not at hc
    have : (1 / 16 : ℝ) ^ 8 ≤ (ε * R) ^ 8 := pow_le_pow_left₀ (by norm_num) hc 8
    norm_num at h7 this
    linarith
  have hgs : P.gs = ε * P.LT := by rw [hεd]; unfold Scales.ε; field_simp
  have key : P.gs * (R + 1) < P.LT / 8 := by
    rw [hgs]
    have : ε * (R + 1) ≤ 2 * (ε * R) := by nlinarith
    nlinarith
  refine ⟨key, ?_, ?_, hε0, by linarith⟩
  · rw [hr1]; linarith
  · rw [hgs]; nlinarith

/-- **CR-6c (the shear coefficient is small).** `|s t L_T/(L₂L₃)| ≤ 1` for `g_s ≤ s`, `1 ≤ (g_s/s) R`, `|t| ≤ R + 1`,
`ε ≤ 1/1000`, `1 ≤ R ≤ ε^{-1/8}`.
Plan: `s L_T/(L₂L₃) ≤ s/(16 L_T)` (`L₂, L₃ ≥ 4L_T`) `= (s/g_s) ε/16 ≤ R ε/16`; so `|…| ≤ εR(R+1)/16 ≤ εR²/8 ≤ ε^{3/4}/8 ≤ 1`. -/
theorem coRA_shear_le (P : Params) {s t R : ℝ} (hs : P.gs ≤ s) (hκR : 1 ≤ P.gs / s * R) (ht : |t| ≤ R + 1)
    (hε : Scales.ε P ≤ 1 / 1000) (hR1 : 1 ≤ R) (hRX : R ≤ (Scales.ε P)⁻¹ ^ (1 / 8 : ℝ)) :
    |s * t * P.LT / (P.L2 * P.L3)| ≤ 1 := by
  have hT := P.LT_pos
  have hg := P.gs_pos
  have hs0 : 0 < s := lt_of_lt_of_le hg hs
  have hε0 : 0 < Scales.ε P := div_pos hg hT
  set ε := Scales.ε P with hεd
  have hgs : P.gs = ε * P.LT := by rw [hεd]; unfold Scales.ε; field_simp
  have h8 := coRA_r8 hε0 (by linarith) hRX
  have hsR : s ≤ P.gs * R := by
    have := (le_div_iff₀ hs0).1 (show 1 ≤ P.gs * R / s by rw [div_mul_eq_mul_div] at hκR; exact hκR)
    linarith
  have hL : 16 * P.LT ^ 2 ≤ P.L2 * P.L3 := by nlinarith [P.L2_ge, P.L3_ge]
  have hLp : 0 < P.L2 * P.L3 := by nlinarith
  -- (ε R²)^4 ≤ ε³ ≤ 1
  have hεR2 : ε * R ^ 2 ≤ 1 := by
    have h4 : (ε * R ^ 2) ^ 4 ≤ 1 := by
      calc (ε * R ^ 2) ^ 4 = ε ^ 4 * R ^ 8 := by ring
        _ ≤ ε ^ 4 * ε⁻¹ := by gcongr
        _ = ε ^ 3 := by field_simp
        _ ≤ 1 := pow_le_one₀ hε0.le (by linarith)
    by_contra hc; push Not at hc
    have : (1:ℝ) < (ε * R ^ 2) ^ 4 := one_lt_pow₀ hc (by norm_num)
    linarith
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hs0, abs_of_pos hT, abs_of_pos hLp, div_le_one hLp]
  calc s * |t| * P.LT ≤ (P.gs * R) * (R + 1) * P.LT := by gcongr
    _ = ε * R * (R + 1) * P.LT ^ 2 := by rw [hgs]; ring
    _ ≤ 16 * P.LT ^ 2 := by
        have : ε * R * (R + 1) ≤ 2 * (ε * R ^ 2) := by nlinarith
        nlinarith [sq_nonneg P.LT]
    _ ≤ _ := hL

/-- **CR-6d (the exponent count).** For `0 < ε ≤ 1`, `1 ≤ R ≤ ε^{-1/8}`, `X, Y ≥ 0`:
`X R² ε log(1/ε) + Y ε (R + 1) ≤ (4X + 2Y) ε^{1/4}`.
Plan: `R² ≤ ε^{-1/4}` (`Real.rpow_natCast`, `Real.rpow_le_rpow`); `log(1/ε) = 4 log(ε^{-1/4}) ≤ 4(ε^{-1/4} − 1) ≤ 4ε^{-1/4}`
(`Real.log_le_sub_one_of_pos`, `Real.log_rpow`), so `R² ε log(1/ε) ≤ 4 ε^{1/2} ≤ 4 ε^{1/4}`; `ε(R + 1) ≤ 2εR ≤ 2ε^{7/8} ≤ 2ε^{1/4}`. -/
theorem coRA_final_arith {ε R X Y : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hR1 : 1 ≤ R) (hRX : R ≤ ε⁻¹ ^ (1 / 8 : ℝ))
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    X * (R ^ 2 * (ε * Real.log (1 / ε))) + Y * (ε * (R + 1)) ≤ (4 * X + 2 * Y) * ε ^ (1 / 4 : ℝ) := by
  set x : ℝ := ε⁻¹ ^ (1 / 8 : ℝ) with hx
  have hx0 : 0 < x := Real.rpow_pos_of_pos (inv_pos.2 hε0) _
  have hx8 : x ^ 8 = ε⁻¹ := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hε0.le)]; norm_num
  have hx1 : 1 ≤ x := le_trans hR1 hRX
  -- log(1/ε) = 8 log x ≤ 8 (x - 1) and also ≤ 4 (x² - 1)
  have hlog : Real.log (1 / ε) = 2 * Real.log (x ^ 4) := by
    rw [one_div, ← hx8, show x ^ 8 = (x ^ 4) ^ 2 by ring, Real.log_pow]; push_cast; ring
  have hl4 : Real.log (x ^ 4) ≤ x ^ 4 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have hy : ε ^ (1 / 4 : ℝ) * x ^ 2 = 1 := by
    have h1 : ε ^ (1 / 4 : ℝ) = (x ^ 2)⁻¹ := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hε0.le), Real.inv_rpow hε0.le, inv_inv]
      norm_num
    rw [h1]; field_simp
  have hεx : ε * x ^ 8 = 1 := by rw [hx8]; field_simp
  have hq : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε0 _
  set q := ε ^ (1 / 4 : ℝ) with hqd
  have hR2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hRX 2
  have hlogn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε0, one_mul]; exact hε1)
  -- ε = q * (q x²) ... use ε x⁸ = 1, q x² = 1
  have hA : R ^ 2 * (ε * Real.log (1 / ε)) ≤ 4 * q := by
    calc R ^ 2 * (ε * Real.log (1 / ε)) ≤ x ^ 2 * (ε * (2 * (x ^ 4 - 1))) := by
          rw [hlog]
          refine mul_le_mul hR2 (mul_le_mul_of_nonneg_left (by linarith) hε0.le) ?_ (sq_nonneg _)
          rw [← hlog]; exact mul_nonneg hε0.le hlogn
      _ ≤ x ^ 2 * (ε * (2 * x ^ 4)) := by gcongr; linarith
      _ = 2 * (ε * x ^ 6) := by ring
      _ ≤ 4 * q := by
          -- ε x⁶ = q² · ... : ε x⁸ = 1 and q x² = 1 give ε x⁶ = x⁻² = q
          have : ε * x ^ 6 = q := by
            have hx2 : x ^ 2 ≠ 0 := by positivity
            have e1 : ε * x ^ 6 * x ^ 2 = 1 := by rw [← hεx]; ring
            have e2 : q * x ^ 2 = 1 := hy
            have := e1.trans e2.symm
            exact mul_right_cancel₀ hx2 this
          rw [this]; linarith
  have hB : ε * (R + 1) ≤ 2 * q := by
    have h1 : ε * (R + 1) ≤ 2 * (ε * x) := by nlinarith
    have h2 : ε * x ≤ q := by
      have e1 : ε * x * x ^ 7 = 1 := by rw [← hεx]; ring
      have e2 : q * x ^ 2 = 1 := hy
      -- ε x = x⁻⁷ ≤ x⁻² = q
      have hx7 : x ^ 2 ≤ x ^ 7 := pow_le_pow_right₀ hx1 (by norm_num)
      nlinarith [mul_pos hε0 hx0, pow_pos hx0 2]
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hA hX, mul_le_mul_of_nonneg_left hB hY]

end CoreReadingA6
end Approx
end EinsteinSmallDiameter
