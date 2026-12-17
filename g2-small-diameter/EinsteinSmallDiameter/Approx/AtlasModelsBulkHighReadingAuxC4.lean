import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux3
import EinsteinSmallDiameter.Approx.AtlasBulkAux5

/-!
# Reading lemmas, L6/L7 numerics: the power budget

For a member `k` with `N₁ ≤ Sf.N₀`, a scale `0 < s ≤ L_b` and `1 ≤ R ≤ hiRX`: with `X = hiRX`,
`B = R³(m̃ s + E R) ≤ 36 hiErr` (for `R ≤ 2 hiRX`), where `E = ε log(1/ε)` and `hiErr = X⁻⁴`; and `K₂ B ≤ 1` for `X ≥ 3K₂ + 1`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

theorem hiC_log (ε : ℝ) (h : 0 < ε) : ε * Real.log (1 / ε) ≤ 2 * Real.sqrt ε := by
  have hy : 0 < 1 / ε := by positivity
  have hs : 0 < Real.sqrt (1 / ε) := Real.sqrt_pos.2 hy
  have h1 : Real.log (1 / ε) = 2 * Real.log (Real.sqrt (1 / ε)) := by
    rw [Real.log_sqrt hy.le]; ring
  have h2 : Real.log (Real.sqrt (1 / ε)) ≤ Real.sqrt (1 / ε) - 1 := Real.log_le_sub_one_of_pos hs
  have hse : Real.sqrt (1 / ε) = 1 / Real.sqrt ε := by
    rw [Real.sqrt_div' _ h.le, Real.sqrt_one]
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.2 h
  have hε : ε = Real.sqrt ε * Real.sqrt ε := (Real.mul_self_sqrt h.le).symm
  calc ε * Real.log (1 / ε) ≤ ε * (2 * (Real.sqrt (1 / ε) - 1)) := by
        rw [h1]; gcongr
    _ ≤ ε * (2 * Real.sqrt (1 / ε)) := by gcongr; linarith
    _ = 2 * Real.sqrt ε := by
        rw [hse]
        field_simp
        nlinarith [Real.mul_self_sqrt h.le]

theorem hiC_hiErr_eq (Sf : SolFamily Is) (k : ℕ) : hiErr Sf k = (hiRX Sf k)⁻¹ ^ 4 := by
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL : 0 ≤ Scales.Lb (Is (k + Sf.N₀)).P := Real.sqrt_nonneg _
  have hr0 : 0 ≤ famRatio Sf k := div_nonneg hT.le hL
  have hX0 : 0 ≤ hiRX Sf k := Real.rpow_nonneg (inv_nonneg.2 hr0) _
  have h16 := whn_X16 Sf k
  have hXp : 0 < hiRX Sf k := by
    rcases hX0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h16
      have : 0 < Scales.Lb (Is (k + Sf.N₀)).P / (Is (k + Sf.N₀)).P.LT :=
        div_pos (Real.sqrt_pos.2 (mul_pos (Is (k + Sf.N₀)).P.L2_pos (Is (k + Sf.N₀)).P.L3_pos)) hT
      simp at h16
      linarith
  have hfr : famRatio Sf k = ((hiRX Sf k)⁻¹) ^ 16 := by
    rw [inv_pow, h16]; unfold famRatio; rw [inv_div]
  unfold hiErr
  rw [hfr, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hX0)]
  norm_num

theorem hiC_num (hI : FamilyScales Is) (K₂ : ℝ) (hK₂ : 0 ≤ K₂) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k : ℕ, ∀ s R : ℝ, 0 < s →
      s ≤ Scales.Lb (Is (k + Sf.N₀)).P → 1 ≤ R → R ≤ 2 * hiRX Sf k →
      Scales.mt (Is (k + Sf.N₀)).P * s ≤ 1 / 2 ∧
      R ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * s + Scales.ε (Is (k + Sf.N₀)).P *
        Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * R) ≤ 36 * hiErr Sf k ∧
      K₂ * (R ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * s + Scales.ε (Is (k + Sf.N₀)).P *
        Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * R)) ≤ 1 := by
  obtain ⟨N₁, hN⟩ := whn_hiRX_ge hI (36 * K₂ + 1)
  refine ⟨N₁, fun Sf hS k s R hs hsL hR1 hRX => ?_⟩
  have hX := hN Sf hS k
  set X := hiRX Sf k with hXdef
  have hX1 : 1 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  set P := (Is (k + Sf.N₀)).P with hP
  have hLb : Scales.Lb P = P.L2 := whn_Lb_eq hI _
  have hT := P.LT_pos
  have hL2 := P.L2_pos
  have h16 : X ^ 16 = P.L2 / P.LT := by rw [hXdef, whn_X16, hLb]
  have hLT : P.LT = P.L2 / X ^ 16 := by
    rw [h16]; field_simp
  -- m̃ and ε
  have hmt : Scales.mt P = P.LT / (2 * P.L2 ^ 2) := by
    unfold Scales.mt; rw [← hI.L2_eq_L3 (k + Sf.N₀)]; ring
  have hmt2 : Scales.mt P * P.L2 = 1 / (2 * X ^ 16) := by
    rw [hmt, hLT]; field_simp
  have hms : Scales.mt P * s ≤ 1 / (2 * X ^ 16) := by
    rw [← hmt2]
    refine mul_le_mul_of_nonneg_left (hsL.trans hLb.le) (abx_mt_nonneg P)
  have hε : Scales.ε P = 5 / (2 * Real.pi) * (X ^ 16)⁻¹ ^ 2 := by
    unfold Scales.ε
    rw [hI.gs_eq (k + Sf.N₀), hmt, hLT]
    field_simp
  set u : ℝ := (X ^ 16)⁻¹ with hudef
  have hX16 : 1 ≤ X ^ 16 := one_le_pow₀ hX1
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hX16
  have hu : u * X ^ 16 = 1 := inv_mul_cancel₀ (by positivity)
  have hms' : Scales.mt P * s ≤ u / 2 := by
    refine hms.trans (le_of_eq ?_)
    rw [hudef]; field_simp
  have hm0 : 0 ≤ Scales.mt P * s := mul_nonneg (abx_mt_nonneg P) hs.le
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hε' : Scales.ε P ≤ u ^ 2 := by
    rw [hε]
    have h1 : 5 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have : (X ^ 16)⁻¹ ^ 2 = u ^ 2 := rfl
    rw [this]
    calc 5 / (2 * Real.pi) * u ^ 2 ≤ 1 * u ^ 2 := by gcongr
      _ = u ^ 2 := one_mul _
  have hεpos : 0 < Scales.ε P := by
    rw [hε]; positivity
  have hE : Scales.ε P * Real.log (1 / Scales.ε P) ≤ 2 * u := by
    refine (hiC_log _ hεpos).trans ?_
    have : Real.sqrt (Scales.ε P) ≤ u := by
      calc Real.sqrt (Scales.ε P) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt hε'
        _ = u := Real.sqrt_sq hu0.le
    linarith
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hEdef
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hεpos.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hεpos]
    have : u ^ 2 ≤ 1 := by nlinarith
    linarith
  have hR0 : 0 ≤ R := by linarith
  have hBle : R ^ 3 * (Scales.mt P * s + E * R) ≤ (2 * X) ^ 3 * (u / 2 + 2 * u * (2 * X)) := by
    have h1 : Scales.mt P * s + E * R ≤ u / 2 + 2 * u * (2 * X) := by
      have : E * R ≤ 2 * u * (2 * X) := by
        calc E * R ≤ (2 * u) * R := by gcongr
          _ ≤ (2 * u) * (2 * X) := by gcongr
      linarith
    have h2 : 0 ≤ Scales.mt P * s + E * R := by positivity
    calc R ^ 3 * (Scales.mt P * s + E * R) ≤ (2 * X) ^ 3 * (Scales.mt P * s + E * R) := by gcongr
      _ ≤ (2 * X) ^ 3 * (u / 2 + 2 * u * (2 * X)) := by gcongr
  have hX7 : X ^ 7 * u ≤ 1 := by
    calc X ^ 7 * u ≤ X ^ 16 * u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (by norm_num)) hu0.le
      _ = 1 := by rw [mul_comm]; exact hu
  have hX8 : X ^ 8 * u ≤ 1 := by
    calc X ^ 8 * u ≤ X ^ 16 * u := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hX1 (by norm_num)) hu0.le
      _ = 1 := by rw [mul_comm]; exact hu
  have hXp4 : 0 < X ^ 4 := by positivity
  have hB3 : R ^ 3 * (Scales.mt P * s + E * R) ≤ 36 * hiErr Sf k := by
    refine hBle.trans ?_
    rw [hiC_hiErr_eq]
    have e : 36 * (hiRX Sf k)⁻¹ ^ 4 = 36 / X ^ 4 := by rw [← hXdef]; field_simp
    rw [e, le_div_iff₀ hXp4]
    have key : (2 * X) ^ 3 * (u / 2 + 2 * u * (2 * X)) * X ^ 4 = 4 * (X ^ 7 * u) + 32 * (X ^ 8 * u) := by ring
    rw [key]; linarith
  refine ⟨by linarith, hB3, ?_⟩
  refine (mul_le_mul_of_nonneg_left hB3 hK₂).trans ?_
  rw [hiC_hiErr_eq]
  have e : K₂ * (36 * (hiRX Sf k)⁻¹ ^ 4) = 36 * K₂ / X ^ 4 := by rw [← hXdef]; field_simp
  rw [e, div_le_one hXp4]
  have : X ≤ X ^ 4 := le_self_pow₀ hX1 (by norm_num)
  linarith

end Approx
end EinsteinSmallDiameter
