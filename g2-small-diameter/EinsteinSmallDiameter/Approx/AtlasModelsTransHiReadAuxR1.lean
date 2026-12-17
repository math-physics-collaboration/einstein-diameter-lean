import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGeom
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB3
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScalesAux1

/-!
Helpers for `trh_tail`: the arithmetic `trhT_arith` in `X = hiRX` and the
assembly `trh_tail'` (same statement as `trh_tail`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem trhT_log_le (e : ℝ) (he : 0 < e) : e * Real.log (1 / e) ≤ 2 * Real.sqrt e := by
  have hr : 0 < Real.sqrt e := Real.sqrt_pos.2 he
  have hee : e = Real.sqrt e ^ 2 := (Real.sq_sqrt he.le).symm
  set r := Real.sqrt e
  have h1 : Real.log (1 / r) ≤ 1 / r - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (1 / e) = 2 * Real.log (1 / r) := by
    rw [hee, one_div, one_div, Real.log_inv, Real.log_inv, Real.log_pow]; push_cast; ring
  rw [h2]
  have : e * (2 * Real.log (1 / r)) ≤ e * (2 * (1 / r - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) he.le
  refine this.trans ?_
  rw [hee]
  have : r ^ 2 * (2 * (1 / r - 1)) = 2 * r - 2 * r ^ 2 := by field_simp
  rw [this]; nlinarith

theorem trhT_arith (K L X s R mt eps gs : ℝ) (hL : 0 < L) (hX : 16 * |K| + 2 ≤ X) (hR2 : 2 ≤ R)
    (hRX : R ≤ X) (hs1 : L * X ^ 8 < s) (hs2 : s ≤ L * X ^ 16) (hmt : mt = 1 / (2 * L * X ^ 32))
    (heps : eps = 5 * mt * L / Real.pi) (hgs : gs = eps * L) :
    R ^ 3 * (mt * s + eps * Real.log (1 / eps) * R) ≤ (X ^ 4)⁻¹ ∧
    mt * s * (2 * R + 4) ^ 2 ≤ (X ^ 4)⁻¹ ∧ L / s ≤ (X ^ 4)⁻¹ ∧ gs / s ≤ (X ^ 4)⁻¹ ∧
    K * (X ^ 4)⁻¹ ≤ 1 / (16 * R) ∧ L ≤ s / R ∧ mt * s ≤ 1 / 2 := by
  have hK0 := abs_nonneg K
  have hX2 : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hR0 : 0 < R := by linarith
  have hXp : ∀ n : ℕ, 0 < X ^ n := fun n => pow_pos hX0 n
  have hs0 : 0 < s := lt_trans (by have := hXp 8; positivity) hs1
  have hmt0 : 0 < mt := by rw [hmt]; have := hXp 32; positivity
  have hpi := Real.pi_gt_three
  have heps0 : 0 < eps := by rw [heps]; positivity
  -- mt * s ≤ 1/(2 X^16)
  have hms : mt * s ≤ 1 / (2 * X ^ 16) := by
    calc mt * s ≤ mt * (L * X ^ 16) := mul_le_mul_of_nonneg_left hs2 hmt0.le
      _ = 1 / (2 * X ^ 16) := by
        rw [hmt]; have := hXp 16; have := hXp 32
        field_simp
  -- eps ≤ X^-32
  have hesq : eps ≤ 1 / X ^ 32 := by
    have : eps = 5 / (2 * Real.pi * X ^ 32) := by
      rw [heps, hmt]; have := hXp 32; field_simp
    rw [this, div_le_div_iff₀ (by have := hXp 32; positivity) (hXp 32)]
    nlinarith [hXp 32]
  have hsq : Real.sqrt eps ≤ 1 / X ^ 16 := by
    rw [Real.sqrt_le_left (by have := hXp 16; positivity)]
    calc eps ≤ 1 / X ^ 32 := hesq
      _ = (1 / X ^ 16) ^ 2 := by field_simp
  have hlg := trhT_log_le eps heps0
  have hX16 : 2 ^ 16 ≤ X ^ 16 := pow_le_pow_left₀ (by norm_num) hX2 16
  have hX8 : 2 ^ 8 ≤ X ^ 8 := pow_le_pow_left₀ (by norm_num) hX2 8
  have hX4 : 2 ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX2 4
  have hRX4 : R ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ hR0.le hRX 4
  have hRX3 : R ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ hR0.le hRX 3
  have hRX2 : R ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hR0.le hRX 2
  have hinv : (X ^ 4)⁻¹ = 1 / X ^ 4 := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- main
    have e1 : R ^ 3 * (mt * s) ≤ X ^ 3 * (1 / (2 * X ^ 16)) :=
      mul_le_mul hRX3 hms (by positivity) (by positivity)
    have e2 : R ^ 3 * (eps * Real.log (1 / eps) * R) ≤ X ^ 4 * (2 * (1 / X ^ 16)) := by
      have : R ^ 3 * (eps * Real.log (1 / eps) * R) = R ^ 4 * (eps * Real.log (1 / eps)) := by ring
      rw [this]
      have h3 : eps * Real.log (1 / eps) ≤ 2 * (1 / X ^ 16) := by linarith
      have h4 : 0 ≤ 2 * (1 / X ^ 16) := by have := hXp 16; positivity
      calc R ^ 4 * (eps * Real.log (1 / eps)) ≤ R ^ 4 * (2 * (1 / X ^ 16)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hRX4 h4
    have e3 : X ^ 3 * (1 / (2 * X ^ 16)) + X ^ 4 * (2 * (1 / X ^ 16)) ≤ (X ^ 4)⁻¹ := by
      rw [hinv]
      have : X ^ 3 * (1 / (2 * X ^ 16)) + X ^ 4 * (2 * (1 / X ^ 16)) = (1/2 + 2 * X) / X ^ 13 := by
        field_simp
      rw [this, div_le_div_iff₀ (by have := hXp 13; positivity) (hXp 4)]
      nlinarith [hXp 13, hXp 4, pow_pos hX0 9, pow_pos hX0 10, pow_pos hX0 11]
    calc _ = R ^ 3 * (mt * s) + R ^ 3 * (eps * Real.log (1 / eps) * R) := by ring
      _ ≤ _ := by linarith
  · calc mt * s * (2 * R + 4) ^ 2 ≤ (1 / (2 * X ^ 16)) * (4 * X) ^ 2 := by
          apply mul_le_mul hms _ (by positivity) (by positivity)
          apply pow_le_pow_left₀ (by positivity); linarith
      _ ≤ (X ^ 4)⁻¹ := by
        rw [hinv]
        have : (1 / (2 * X ^ 16)) * (4 * X) ^ 2 = 8 / X ^ 14 := by field_simp; ring
        rw [this, div_le_div_iff₀ (hXp 14) (hXp 4)]
        nlinarith [hXp 10, hXp 4, hX4, mul_pos (hXp 4) (hXp 10)]
  · have : L / s ≤ 1 / X ^ 8 := by
      rw [div_le_div_iff₀ hs0 (hXp 8)]; nlinarith
    refine this.trans ?_
    rw [hinv]; apply one_div_le_one_div_of_le (hXp 4); exact pow_le_pow_right₀ (by linarith) (by norm_num)
  · have h1 : gs / s ≤ eps * (L / s) := by rw [hgs]; rw [mul_div_assoc]
    have h2 : L / s ≤ 1 / X ^ 8 := by rw [div_le_div_iff₀ hs0 (hXp 8)]; nlinarith
    have h3 : eps ≤ 1 := hesq.trans (by rw [div_le_one (hXp 32)]; exact one_le_pow₀ (by linarith))
    calc gs / s ≤ eps * (L / s) := h1
      _ ≤ 1 * (1 / X ^ 8) := mul_le_mul h3 h2 (by positivity) (by norm_num)
      _ ≤ (X ^ 4)⁻¹ := by
        rw [hinv, one_mul]; apply one_div_le_one_div_of_le (hXp 4); exact pow_le_pow_right₀ (by linarith) (by norm_num)
  · have hK : K ≤ |K| := le_abs_self K
    have : K * (X ^ 4)⁻¹ ≤ 1 / (16 * X) := by
      rw [hinv, ← mul_div_assoc, mul_one, div_le_div_iff₀ (hXp 4) (by positivity)]
      have : 16 * K ≤ X ^ 3 := by
        have : X ≤ X ^ 3 := by nlinarith [pow_pos hX0 2]
        linarith
      nlinarith [hX0]
    refine this.trans ?_
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · rw [le_div_iff₀ hR0]
    have h1 : X ≤ X ^ 8 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left (hRX.trans h1) hL.le]
  · calc mt * s ≤ 1 / (2 * X ^ 16) := hms
      _ ≤ 1 / 2 := by
        apply one_div_le_one_div_of_le (by norm_num)
        nlinarith [hXp 16, one_le_pow₀ (show (1:ℝ) ≤ X by linarith) (n := 16)]


theorem trh_tail' (hI : FamilyScales Is) (K : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) → ∀ R : ℝ, 2 ≤ R → R ≤ hiRX Sf k →
      TrhScale (Is (k + Sf.N₀)) (hiS hI Sf k p₀) R ∧
      R ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ + Scales.ε (Is (k + Sf.N₀)).P *
        Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * R) ≤ hiErr Sf k ∧
      Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ * (2 * R + 4) ^ 2 ≤ hiErr Sf k ∧
      (Is (k + Sf.N₀)).P.LT / hiS hI Sf k p₀ ≤ hiErr Sf k ∧
      (Is (k + Sf.N₀)).P.gs / hiS hI Sf k p₀ ≤ hiErr Sf k ∧
      K * hiErr Sf k ≤ 1 / (16 * R) := by
  obtain ⟨N₁, hN₁⟩ := hsa_hiRX_ge hI (16 * |K| + 2)
  refine ⟨N₁, fun Sf hN k p₀ hx R hR2 hRX => ?_⟩
  have hXB := hN₁ Sf hN k
  have hP := (Is (k + Sf.N₀)).P
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL2 := (Is (k + Sf.N₀)).P.L2_pos
  have hL3 : (Is (k + Sf.N₀)).P.L3 = (Is (k + Sf.N₀)).P.L2 := (hI.L2_eq_L3 (k + Sf.N₀)).symm
  have hLb : Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.L2 := hsa_Lb_eq hI (k + Sf.N₀)
  set X := hiRX Sf k with hXdef
  have hX0 : 0 < X := by linarith [abs_nonneg K]
  have hq : famRatio Sf k = (Is (k + Sf.N₀)).P.LT / (Is (k + Sf.N₀)).P.L2 := by unfold famRatio; rw [hLb]
  have hq0 : 0 < famRatio Sf k := by rw [hq]; positivity
  have hX16 : X ^ 16 = (famRatio Sf k)⁻¹ := by
    rw [hXdef]; unfold hiRX
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hq0.le)]; norm_num
  have hL2eq : (Is (k + Sf.N₀)).P.L2 = (Is (k + Sf.N₀)).P.LT * X ^ 16 := by
    rw [hX16, hq]; field_simp
  have hE : hiErr Sf k = (X ^ 4)⁻¹ := by
    have h4 : hiErr Sf k ^ 4 = famRatio Sf k := by
      unfold hiErr
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]; norm_num
    have h5 : ((X ^ 4)⁻¹) ^ 4 = famRatio Sf k := by
      rw [inv_pow, ← pow_mul, show 4 * 4 = 16 by norm_num, hX16, inv_inv]
    have hE0 : 0 ≤ hiErr Sf k := hiErr_nonneg Sf k
    exact (pow_left_inj₀ hE0 (by positivity) (by norm_num)).1 (h4.trans h5.symm)
  have hsc := hi_scale hI Sf k p₀
  have hs1 : Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) < hiS hI Sf k p₀ := hx
  have hsqrt : Real.sqrt ((Is (k + Sf.N₀)).P.LT * Scales.Lb (Is (k + Sf.N₀)).P) = (Is (k + Sf.N₀)).P.LT * X ^ 8 := by
    rw [hLb, hL2eq, show (Is (k + Sf.N₀)).P.LT * ((Is (k + Sf.N₀)).P.LT * X ^ 16) = ((Is (k + Sf.N₀)).P.LT * X ^ 8) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  rw [hsqrt] at hs1
  have hs2 : hiS hI Sf k p₀ ≤ (Is (k + Sf.N₀)).P.LT * X ^ 16 := by
    have := hsc.le; rwa [hLb, hL2eq] at this
  have hmt : Scales.mt (Is (k + Sf.N₀)).P = 1 / (2 * (Is (k + Sf.N₀)).P.LT * X ^ 32) := by
    unfold Scales.mt
    rw [hL3, hL2eq]; have : 0 < X := hX0; field_simp
  have heps : Scales.ε (Is (k + Sf.N₀)).P = 5 * Scales.mt (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT / Real.pi := by
    unfold Scales.ε
    rw [hI.gs_eq (k + Sf.N₀)]; field_simp
  have hgs : (Is (k + Sf.N₀)).P.gs = Scales.ε (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT := by
    unfold Scales.ε; field_simp
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := trhT_arith K _ X _ R _ _ _ hT hXB hR2 hRX hs1 hs2 hmt heps hgs
  rw [hE]
  refine ⟨⟨hsc.pos, hsc.le, a6, hI.R_small (k + Sf.N₀), a7, hR2⟩, a1, a2, a3, a4, a5⟩

end Approx
end EinsteinSmallDiameter
