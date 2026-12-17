import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux6

/-!
Helpers for the M2/M3 interface: uniform tails `B·hiErr·hiRX ≤ 1`, `B·hiErr ≤ 1`, the quarter-root threshold
lemma and `(loB t)⁻¹ · modelS t = t^{1/4}/4`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- Uniform tail: for every `B`, late members have `B · (hiErr · hiRX) ≤ 1` (`hiErr · hiRX = hiRX⁻³`). -/
theorem ars_errRX_small (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B * (hiErr Sf k * hiRX Sf k) ≤ 1 := by
  obtain ⟨N₁, h⟩ := hsa_hiRX_ge hI (|B| + 2)
  refine ⟨N₁, fun Sf hN k => ?_⟩
  have hu := h Sf hN k
  have he := ars_err_u hI Sf k
  have he0 := hiErr_nonneg Sf k
  generalize hiRX Sf k = u at *
  generalize hiErr Sf k = e at *
  have hB := abs_nonneg B
  have hu1 : 1 ≤ u := by linarith
  have heu : 0 ≤ e * u := by positivity
  have h1 : B * (e * u) ≤ |B| * (e * u) := mul_le_mul_of_nonneg_right (le_abs_self B) heu
  have hu2 : 1 ≤ u ^ 2 := by nlinarith
  have hu3 : u ≤ u ^ 3 := by
    have : u ^ 3 = u * u ^ 2 := by ring
    nlinarith
  have h2 : |B| * (e * u) ≤ u ^ 3 * (e * u) := mul_le_mul_of_nonneg_right (by linarith) heu
  have h3 : u ^ 3 * (e * u) = 1 := by rw [← he]; ring
  linarith

/-- Uniform tail: for every `B`, late members have `B · hiErr ≤ 1`. -/
theorem ars_err_small (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B * hiErr Sf k ≤ 1 := by
  obtain ⟨N₁, h⟩ := ars_errRX_small hI |B|
  obtain ⟨N₂, h2⟩ := hsa_hiRX_ge hI 1
  refine ⟨max N₁ N₂, fun Sf hN k => ?_⟩
  have a := h Sf ((le_max_left _ _).trans hN) k
  have b := h2 Sf ((le_max_right _ _).trans hN) k
  have he0 := hiErr_nonneg Sf k
  have hB := abs_nonneg B
  have h3 : hiErr Sf k ≤ hiErr Sf k * hiRX Sf k := by nlinarith
  have h4 : B * hiErr Sf k ≤ |B| * hiErr Sf k := mul_le_mul_of_nonneg_right (le_abs_self B) he0
  have h5 : |B| * hiErr Sf k ≤ |B| * (hiErr Sf k * hiRX Sf k) := mul_le_mul_of_nonneg_left h3 hB
  linarith

/-- Quarter-root threshold: `0 < t < x⁴`, `0 < x` give `t^{1/4} < x`. -/
theorem ars_quarter_lt {t x : ℝ} (ht : 0 < t) (hx : 0 < x) (h : t < x ^ 4) : t ^ (1 / 4 : ℝ) < x := by
  by_contra hc
  rw [not_lt] at hc
  have hw4 : t = (t ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
  have : x ^ 4 ≤ (t ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ hx.le hc 4
  linarith

/-- `(loB t)⁻¹ · modelS t = t^{1/4}/4` for `t > 0`. -/
theorem ars_loB_inv_mul_modelS {t : ℝ} (ht : 0 < t) : (loB t)⁻¹ * modelS t = t ^ (1 / 4 : ℝ) / 4 := by
  rw [ars_loB_inv_eq ht, ars_modelS_eq ht]
  have := ars_w_pos ht
  field_simp
  ring

/-- The coarse lower-bulk realisation smallness: for `D > 0` and `0 < t < (1/(32D))⁴`,
`128 · D · (loB t)⁻¹ · modelS t ≤ 1`. -/
theorem ars_loB_real_small {t D : ℝ} (ht : 0 < t) (hD : 0 < D) (htT : t < (1 / (32 * D)) ^ 4) :
    128 * D * ((loB t)⁻¹ * modelS t) ≤ 1 := by
  rw [ars_loB_inv_mul_modelS ht]
  have h := ars_quarter_lt ht (by positivity) htT
  have h2 : 32 * D * t ^ (1 / 4 : ℝ) < 32 * D * (1 / (32 * D)) := mul_lt_mul_of_pos_left h (by positivity)
  have h3 : 32 * D * (1 / (32 * D)) = 1 := by field_simp
  nlinarith

/-- The coarse near-plane smallness: for `D > 0` and `0 < t < (1/(16D))⁴`, `8 · D · t^{1/4} ≤ 1/2`. -/
theorem ars_near_real_small {t D : ℝ} (ht : 0 < t) (hD : 0 < D) (htT : t < (1 / (16 * D)) ^ 4) :
    D * (8 * t ^ (1 / 4 : ℝ)) ≤ 1 / 2 := by
  have h := ars_quarter_lt ht (by positivity) htT
  have h2 : 16 * D * t ^ (1 / 4 : ℝ) < 16 * D * (1 / (16 * D)) := mul_lt_mul_of_pos_left h (by positivity)
  have h3 : 16 * D * (1 / (16 * D)) = 1 := by field_simp
  nlinarith

end Approx
end EinsteinSmallDiameter
