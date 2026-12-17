import EinsteinSmallDiameter.AHBuild.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Spectral
import EinsteinSmallDiameter.AHBuild.MuSmooth

/-!
# Lemma M3 (`bilY_pos`): positivity of the metric of `AHY`, bolt included

Route:
* `gField y v v = Gform S X X` with `S = Sinv y`, `X = dSinv_y v` (bilinearity of `Gform`);
* `S = A Λ(k₁) Aᵀ` (G-spec, `k₁ = √μ ∈ [0, 1)`), `Gform S X X = Gform Λ X' X'`, `X' = Aᵀ X A` (G-eqv);
* at `Λ(k₁)`, for `X'` symmetric and traceless (G-eqv `Gform_diag`):
  `G = (cν/2 + c₈n²)(x₁₁ − x₂₂)² + 2cν x₁₂² + (c₃ + nc₆)x₀₁² + (c₃ − nc₆)x₀₂²` (`0`-based, `n = αk₁`);
* `c₃ ± nc₆ = P_c (u ± k₁v)²/(Δ L²)`, `u + k₁v = (K − k₁D)(ℓ + αk₁)`, `u − k₁v = (K + k₁D)(ℓ − αk₁)`;
  all factors positive by G-mu (`K = D + B` gives `K − k₁D > 0`; `ℓ² − α²μ = (3/2)(1 − μ)` gives `ℓ > αk₁`);
* the four coordinates vanish only for `X' = 0` because `tr(ΛX') = 0` and `λ₁ > 0`.
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild

namespace MetricM3Aux1

/-! ### Positivity of the coefficients, `μ = k₁²`, `0 ≤ k₁ < 1` -/

theorem lamTop_pos {μ : ℝ} (h1 : μ < 1) : 0 < lamTop μ := by
  unfold lamTop
  exact Real.sqrt_pos.mpr (by linarith)

theorem ellC_pos {μ : ℝ} (h1 : μ < 1) : 0 < ellC μ := by
  unfold ellC
  have := lamTop_pos h1
  positivity

theorem ellC_sub_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < ellC (k ^ 2) - alphaC * k := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hl := ellC_pos hk2
  have ha := alphaC_pos
  have hsq := ellC_sq_sub (show k ^ 2 ≤ 4 / 3 by linarith)
  have hprod : (ellC (k ^ 2) - alphaC * k) * (ellC (k ^ 2) + alphaC * k) = 3 / 2 * (1 - k ^ 2) := by
    linear_combination hsq
  have hp : 0 < ellC (k ^ 2) + alphaC * k := by positivity
  have hr : 0 < 3 / 2 * (1 - k ^ 2) := by nlinarith
  rw [← hprod] at hr
  by_contra hc
  have hc' := not_lt.mp hc
  nlinarith

theorem K_sub_kD_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < Kmu (k ^ 2) - k * Dmu (k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hKDB := Kmu_eq_Dmu_add_Bmu hk2
  have hD := Dmu_pos hk2
  have hB := Bmu_pos hk2
  rw [hKDB]
  nlinarith

theorem K_add_kD_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < Kmu (k ^ 2) + k * Dmu (k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hK := Kmu_pos hk2
  have hD := Dmu_pos hk2
  positivity

theorem cNu_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < cNu (k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hK := Kmu_pos hk2
  have hDl := Dl_pos hk2
  have hPc := Pc_pos (show -1 < k ^ 2 by nlinarith [sq_nonneg k]) hk2
  unfold cNu
  positivity

theorem c8_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) : 0 < c8 (k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hK := Kmu_pos hk2
  have hB := Bmu_pos hk2
  have hDl := Dl_pos hk2
  have hPc := Pc_pos (show -1 < k ^ 2 by nlinarith [sq_nonneg k]) hk2
  have h1 : 0 < 1 - k ^ 2 := by linarith
  have hn : 0 < Pc (k ^ 2) + 4 * (1 - k ^ 2) * Kmu (k ^ 2) ^ 2 := by positivity
  unfold c8
  positivity

/-- `c₃ ± n c₆` as a square: `c₃ + s·αk c₆ = P_c (u + s k v)²/(Δ L²)` for `s = ±1`. -/
theorem c3_add_c6 {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (s : ℝ) (hs : s ^ 2 = 1) :
    c3 (k ^ 2) + s * (alphaC * k) * c6 (k ^ 2) =
      Pc (k ^ 2) * (uC (k ^ 2) + s * k * vC (k ^ 2)) ^ 2 /
        (Dl (k ^ 2) * (ellC (k ^ 2) ^ 2 - alphaC ^ 2 * k ^ 2) ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have hDl := (Dl_pos hk2).ne'
  have ha := alphaC_pos.ne'
  have hL : ellC (k ^ 2) ^ 2 - alphaC ^ 2 * k ^ 2 ≠ 0 := by
    rw [ellC_sq_sub (show k ^ 2 ≤ 4 / 3 by linarith)]
    have : 0 < 1 - k ^ 2 := by linarith
    positivity
  unfold c3 c6
  generalize Pc (k ^ 2) = P
  generalize uC (k ^ 2) = u
  generalize vC (k ^ 2) = v
  generalize Dl (k ^ 2) = Dd at *
  generalize ellC (k ^ 2) ^ 2 - alphaC ^ 2 * k ^ 2 = L at *
  have e1 : s * (alphaC * k) * (2 * P * u * v / (alphaC * Dd * L ^ 2)) =
      2 * s * k * P * u * v / (Dd * L ^ 2) := by
    field_simp
  have e2 : P * (u + s * k * v) ^ 2 = P * (u ^ 2 + k ^ 2 * v ^ 2) + 2 * s * k * P * u * v := by
    linear_combination (P * k ^ 2 * v ^ 2) * hs
  rw [e1, e2, add_div]

theorem uC_add_vC (k : ℝ) :
    uC (k ^ 2) + k * vC (k ^ 2) = (Kmu (k ^ 2) - k * Dmu (k ^ 2)) * (ellC (k ^ 2) + alphaC * k) := by
  unfold uC vC
  ring

theorem uC_sub_vC (k : ℝ) :
    uC (k ^ 2) + (-1) * k * vC (k ^ 2) =
      (Kmu (k ^ 2) + k * Dmu (k ^ 2)) * (ellC (k ^ 2) - alphaC * k) := by
  unfold uC vC
  ring

theorem c3_plus_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < c3 (k ^ 2) + (alphaC * k) * c6 (k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h := c3_add_c6 hk0 hk1 1 (by norm_num)
  rw [one_mul, one_mul, uC_add_vC] at h
  rw [h]
  have hPc := Pc_pos (show -1 < k ^ 2 by nlinarith [sq_nonneg k]) hk2
  have hDl := Dl_pos hk2
  have h1 := K_sub_kD_pos hk0 hk1
  have h2 : 0 < ellC (k ^ 2) + alphaC * k := by
    have := ellC_pos hk2
    have := alphaC_pos
    positivity
  have hL : 0 < ellC (k ^ 2) ^ 2 - alphaC ^ 2 * k ^ 2 := by
    rw [ellC_sq_sub (show k ^ 2 ≤ 4 / 3 by linarith)]
    linarith
  positivity

theorem c3_minus_pos {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) :
    0 < c3 (k ^ 2) - (alphaC * k) * c6 (k ^ 2) := by
  have hk2 : k ^ 2 < 1 := by nlinarith
  have h := c3_add_c6 hk0 hk1 (-1) (by norm_num)
  rw [uC_sub_vC] at h
  have e : c3 (k ^ 2) - (alphaC * k) * c6 (k ^ 2) = c3 (k ^ 2) + (-1) * (alphaC * k) * c6 (k ^ 2) := by
    ring
  rw [e, h]
  have hPc := Pc_pos (show -1 < k ^ 2 by nlinarith [sq_nonneg k]) hk2
  have hDl := Dl_pos hk2
  have h1 := K_add_kD_pos hk0 hk1
  have h2 := ellC_sub_pos hk0 hk1
  have hL : 0 < ellC (k ^ 2) ^ 2 - alphaC ^ 2 * k ^ 2 := by
    rw [ellC_sq_sub (show k ^ 2 ≤ 4 / 3 by linarith)]
    linarith
  positivity

end MetricM3Aux1

end EinsteinSmallDiameter.AHBuild
