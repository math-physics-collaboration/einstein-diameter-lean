import EinsteinSmallDiameter.Approx.AtlasModelsDefsBulkLow
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighScalesAux1

/-!
Helpers for `AtlasModelsArrScales.lean`: the scalar facts `modelS`, `loB`, `nearT0`,
and the family relations in terms of `u = hiRX` (`u^16 = L_b/L_T`, `hiErr = u^{-4}`, `g_s = 5 L_T/(2π u^32)`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-! ### Scalars in terms of `w = t^{1/4}` -/

theorem ars_w_pos {t : ℝ} (ht : 0 < t) : 0 < t ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos ht _

theorem ars_w_le_one {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : t ^ (1 / 4 : ℝ) ≤ 1 :=
  Real.rpow_le_one ht.1.le ht.2 (by norm_num)

theorem ars_modelS_eq {t : ℝ} (ht : 0 < t) : modelS t = 2 / t ^ (1 / 4 : ℝ) := by
  unfold modelS
  rw [Real.rpow_neg ht.le]
  ring

theorem ars_loB_eq {t : ℝ} (ht : 0 < t) : loB t = 8 / (t ^ (1 / 4 : ℝ)) ^ 2 := by
  unfold loB
  have : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  rw [this, Real.rpow_neg ht.le]
  ring

theorem ars_loB_pos {t : ℝ} (ht : 0 < t) : 0 < loB t := by
  rw [ars_loB_eq ht]; have := ars_w_pos ht; positivity

theorem ars_loB_inv_eq {t : ℝ} (ht : 0 < t) : (loB t)⁻¹ = (t ^ (1 / 4 : ℝ)) ^ 2 / 8 := by
  rw [ars_loB_eq ht]; have := ars_w_pos ht; field_simp

theorem ars_modelS_ge_two {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 2 ≤ modelS t := by
  rw [ars_modelS_eq ht.1]
  have h0 := ars_w_pos ht.1
  have h1 := ars_w_le_one ht
  rw [le_div_iff₀ h0]
  linarith

theorem ars_modelS_anti {t t' : ℝ} (ht : 0 < t) (htt : t ≤ t') : modelS t' ≤ modelS t := by
  rw [ars_modelS_eq ht, ars_modelS_eq (lt_of_lt_of_le ht htt)]
  have h0 := ars_w_pos ht
  have h1 : t ^ (1 / 4 : ℝ) ≤ t' ^ (1 / 4 : ℝ) := Real.rpow_le_rpow ht.le htt (by norm_num)
  exact div_le_div_of_nonneg_left (by norm_num) h0 h1

theorem ars_nearT0_pos (R₁ : ℝ) (h : 0 < R₁) : 0 < nearT0 R₁ := by
  unfold nearT0
  exact Real.rpow_pos_of_pos (by positivity) _

theorem ars_loB_inv_tendsto : Tendsto (fun t : ℝ => |(loB t)⁻¹|) (𝓝[>] 0) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ => x ^ (1 / 4 : ℝ)) 0 :=
    Real.continuousAt_rpow_const 0 (1/4) (Or.inr (by norm_num))
  have h1 : Tendsto (fun t : ℝ => t ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [Real.zero_rpow (by norm_num)] at this
  have h2 : Tendsto (fun t : ℝ => (t ^ (1 / 4 : ℝ)) ^ 2 / 8) (𝓝[>] 0) (𝓝 0) := by
    simpa using (h1.pow 2).div_const 8
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [ars_loB_inv_eq ht', abs_of_nonneg]
  have := ars_w_pos ht'
  positivity

/-! ### Family relations in terms of `u = hiRX` -/

theorem ars_u_pos (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) : 0 < hiRX Sf k :=
  Real.rpow_pos_of_pos (hsa_pos Sf hI k) _

theorem ars_u16 (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    hiRX Sf k ^ 16 = (famRatio Sf k)⁻¹ := by
  unfold hiRX
  rw [← Real.rpow_natCast, ← Real.rpow_mul (hsa_pos Sf hI k).le]
  norm_num

theorem ars_err_u (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    hiErr Sf k * hiRX Sf k ^ 4 = 1 := by
  have hq : 0 < famRatio Sf k := by
    have := hsa_pos Sf hI k
    simpa using this
  have h4 : hiRX Sf k ^ 4 = (famRatio Sf k ^ (1 / 4 : ℝ))⁻¹ := by
    unfold hiRX
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hsa_pos Sf hI k).le, Real.inv_rpow hq.le]
    norm_num
  rw [h4]
  unfold hiErr
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne'

theorem ars_Lb (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.LT * hiRX Sf k ^ 16 := by
  rw [ars_u16 hI Sf k]
  unfold famRatio
  have := (Is (k + Sf.N₀)).P.LT_pos
  have := (Is (k + Sf.N₀)).P.L2_pos
  have h := hsa_Lb_eq hI (k + Sf.N₀)
  have hL : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by rw [h]; assumption
  field_simp

theorem ars_gs (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) :
    (Is (k + Sf.N₀)).P.gs = 5 * (Is (k + Sf.N₀)).P.LT / (2 * Real.pi * hiRX Sf k ^ 32) := by
  have hg := hI.gs_eq (k + Sf.N₀)
  have hLb := ars_Lb hI Sf k
  have h23 := hI.L2_eq_L3 (k + Sf.N₀)
  have h2 := hsa_Lb_eq hI (k + Sf.N₀)
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hu := ars_u_pos hI Sf k
  have hmt : Scales.mt (Is (k + Sf.N₀)).P = 1 / (2 * (Is (k + Sf.N₀)).P.LT * hiRX Sf k ^ 32) := by
    unfold Scales.mt
    rw [← h23, ← h2, hLb]
    field_simp
  rw [hg, hmt]
  have := Real.pi_pos
  field_simp

/-! ### Scalar inequalities -/

theorem ars_pow_big {u : ℝ} (hu : 2 ≤ u) : 16 ≤ u ^ 4 := by
  have h1 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  nlinarith

theorem ars_pow8 {u : ℝ} (hu : 2 ≤ u) : 2 * u ≤ u ^ 8 := by
  have h1 : (4 : ℝ) ≤ u ^ 2 := by nlinarith
  have h2 : (16 : ℝ) ≤ u ^ 4 := by nlinarith
  have h3 : (256 : ℝ) ≤ u ^ 8 := by nlinarith
  have h4 : u ^ 8 = u * u ^ 7 := by ring
  have h5 : (64 : ℝ) ≤ u ^ 6 := by nlinarith
  have h6 : (128 : ℝ) ≤ u ^ 7 := by nlinarith
  nlinarith

end Approx
end EinsteinSmallDiameter
