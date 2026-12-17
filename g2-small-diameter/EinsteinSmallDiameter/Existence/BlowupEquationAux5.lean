import EinsteinSmallDiameter.Existence.BlowupEquationAux
import EinsteinSmallDiameter.Existence.BlowupEquationAux3
import EinsteinSmallDiameter.Existence.BlowupEquationAux4

/-!
# Helpers of `BlowupEquation.lean` (5): the bound of the `𝒟_𝖳` components of one reading

`be_zero_step`: at one point `y`, in a chart `Φ` with `DΦ` invertible, the three components of the
rescaled `𝒟_𝖳`-reading of `ζ` are bounded by the weighted norms of `𝒟_𝖳 ζ` (no transition maps used).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open G2
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Algebra of the scales: `w(z)/w(x) = (ρ z/ρ x)^δ`. -/
theorem be_w_ratio (D : G2Datum) (δ : ℝ) (x z : D.M) :
    D.w δ z / D.w δ x = (D.ρ z / D.ρ x) ^ δ := by
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  unfold G2Datum.w
  rw [← Real.div_rpow (div_pos (D.ρ_pos z) hLb).le (div_pos (D.ρ_pos x) hLb).le]
  congr 1
  field_simp

/-- `s * ((a/s)^δ * a^(-1) * N) = (a/s)^δ * (a/s)⁻¹ * N`. -/
theorem be_scale_alg {s a N : ℝ} (hs : 0 < s) (ha : 0 < a) (δ : ℝ) :
    s * ((a / s) ^ δ * a ^ (-(1 : ℝ)) * N) = (a / s) ^ δ * (a / s)⁻¹ * N := by
  rw [Real.rpow_neg_one]
  field_simp

theorem be_scale_bound {s a dm N : ℝ} {δ : ℝ} (hδ : δ ≤ 0) (hs : 0 < s) (hdm : 0 < dm)
    (had : dm ≤ a / s) (hN : 0 ≤ N) :
    (a / s) ^ δ * (a / s)⁻¹ * N ≤ dm ^ δ * dm⁻¹ * N := by
  have h1 : (a / s) ^ δ ≤ dm ^ δ := Real.rpow_le_rpow_of_nonpos hdm had hδ
  have h2 : (a / s)⁻¹ ≤ dm⁻¹ := inv_anti₀ hdm had
  have h3 : 0 ≤ (a / s) ^ δ := Real.rpow_nonneg (hdm.le.trans had) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (inv_nonneg.2 (hdm.le.trans had))
    (Real.rpow_nonneg hdm.le _)) hN


theorem be_shift_bound {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) {δ : ℝ} (hδ : δ ≤ 0) (x : D.M) (Φ : E7 → D.M) (y : E7) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hinv : (mfderiv 𝓘₇ 𝓘₇ Φ y).IsInvertible)
    (hup : ∀ v, ‖frame ((D.ρ x)⁻¹ ^ 3 • chartReading Φ D.φ y) v‖ ≤ Λ * ‖v‖)
    {k j : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    {N : ℝ≥0∞} (hN : A.weightedNorm j δ 1 u ≤ N) (hNt : N ≠ ⊤) {dm : ℝ} (hdm : 0 < dm)
    (hd : dm ≤ D.ρ (Φ y) / D.ρ x) :
    ‖(D.w δ x)⁻¹ • ((D.ρ x)⁻¹ ^ k • chartReading Φ u y)‖ ≤
      Λ ^ (k + 1) * C₀ ^ (((k + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * N.toReal) := by
  have hs := D.ρ_pos x
  have ha := D.ρ_pos (Φ y)
  have hC : 0 ≤ C₀ ^ (((k + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (A.C₀_pos hc₀ x).le _
  have h1 := be_comp_bound A hc₀ δ x Φ y hΛ hinv hup (j := j) (k := k + 1) 1 u hN hNt
  have hLb : 0 < D.Lb := D.gs_pos.trans (D.gs_lt.trans D.LT_lt)
  have hwx : 0 < D.w δ x := Real.rpow_pos_of_pos (div_pos hs hLb) _
  have e1 : (D.w δ x)⁻¹ • ((D.ρ x)⁻¹ ^ k • chartReading Φ u y) =
      D.ρ x • ((D.w δ x)⁻¹ • ((D.ρ x)⁻¹ ^ (k + 1) • chartReading Φ u y)) := by
    rw [smul_comm (D.w δ x)⁻¹, smul_smul, smul_smul, smul_smul]
    congr 1
    rw [pow_succ]
    field_simp
  rw [e1, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h2 := mul_le_mul_of_nonneg_left h1 hs.le
  refine h2.trans ?_
  have hr := be_w_ratio D δ x (Φ y)
  rw [hr]
  have h3 := be_scale_alg hs ha δ (N := N.toReal)
  have h4 : D.ρ x * (Λ ^ (k + 1) * C₀ ^ (((k + 1 : ℕ) : ℝ) / 2) *
      ((D.ρ (Φ y) / D.ρ x) ^ δ * D.ρ (Φ y) ^ (-(1 : ℝ)) * N.toReal)) =
      Λ ^ (k + 1) * C₀ ^ (((k + 1 : ℕ) : ℝ) / 2) *
        ((D.ρ (Φ y) / D.ρ x) ^ δ * (D.ρ (Φ y) / D.ρ x)⁻¹ * N.toReal) := by
    rw [← h3]; ring
  rw [h4]
  exact mul_le_mul_of_nonneg_left (be_scale_bound hδ hs hdm hd ENNReal.toReal_nonneg)
    (mul_nonneg (pow_nonneg hΛ _) hC)

set_option maxHeartbeats 800000 in
theorem be_zero_step (M : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas M c₀ C₀ α)
    (hc₀ : 0 < c₀) {δ : ℝ} (hδ : δ ≤ 0) (x : M.M) {Φ : E7 → M.M}
    (hΦ : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ) {V : Set E7} (hV : IsOpen V) {y : E7} (hy : y ∈ V)
    (hinv : ∀ p ∈ V, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hup : ∀ v, ‖frame ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y) v‖ ≤ Λ * ‖v‖)
    (ζ : TauCeti.RoughForm 𝓘₇ M.M ℝ 3) (hζ : TauCeti.IsSmoothForm 𝓘₇ 1 ζ)
    {E : ℝ≥0∞} (hE : E ≠ ⊤)
    (hP : A.weightedNorm 0 δ 1 (M.P ζ) ≤ E)
    (hdT : A.weightedNorm 0 δ 1 (M.dThetaPrime ζ) ≤ E)
    (hg : A.weightedNorm 0 δ 1 (M.gaugeT ζ) ≤ E)
    (h3 : A.weightedNorm 1 δ 0 ζ ≤ 1) {dm : ℝ} (hdm : 0 < dm)
    (hd : dm ≤ M.ρ (Φ y) / M.ρ x) {CG : ℝ} (hCG0 : 0 ≤ CG) {r : ℝ}
    (hCG : ∀ a b : Alt 3, ‖a - stdPhi‖ ≤ r →
      ‖b‖ ≤ Λ ^ 3 * C₀ ^ ((3 : ℝ) / 2) * dm ^ δ → ‖(fderiv ℝ Theta a b : Alt 4)‖ ≤ CG)
    (hb : ‖(M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y - stdPhi‖ ≤ r) :
    ‖((M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y).1‖ ≤
      Λ ^ (3 + 1) * C₀ ^ (((3 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) +
        |M.τ₀| * M.ρ x * CG ∧
    ‖((M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y).2.1‖ ≤
      Λ ^ (4 + 1) * C₀ ^ (((4 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) ∧
    ‖((M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y).2.2‖ ≤
      Λ ^ (0 + 1) * C₀ ^ (((0 + 1 : ℕ) : ℝ) / 2) * (dm ^ δ * dm⁻¹ * E.toReal) := by
  have hs := M.ρ_pos x
  have hnat := be_dT_natural_map M hΦ hV hinv hs ζ hζ y hy
  have hdT' := sub_eq_iff_eq_add.1 hnat.symm
  have hFl : (M.w δ x)⁻¹ • dTComponents (M := E7) (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ q)
        (fun q => (M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ q) y =
      (M.w δ x)⁻¹ • ((((M.ρ x)⁻¹ ^ 3 • chartReading Φ (M.P ζ) y,
        (M.ρ x)⁻¹ ^ 4 • chartReading Φ (M.dThetaPrime ζ) y, chartReading Φ (M.gaugeT ζ) y)) +
      (((M.τ₀ * M.ρ x) • (fderiv ℝ Theta ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y)
          ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y) : Alt 4), 0, 0))) := by
    rw [← hdT']
  have b1 := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 3) (j := 0) (M.P ζ) hP hE hdm hd
  have b2 := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 4) (j := 0) (M.dThetaPrime ζ) hdT hE hdm hd
  have b3 := be_shift_bound A hc₀ hδ x Φ y hΛ (hinv y hy) hup (k := 0) (j := 0) (M.gaugeT ζ) hg hE hdm hd
  have b4 := be_comp_bound A hc₀ δ x Φ y hΛ (hinv y hy) hup (k := 3) (j := 1) 0 ζ (N := 1) h3
    ENNReal.one_ne_top
  have hLb : 0 < M.Lb := M.gs_pos.trans (M.gs_lt.trans M.LT_lt)
  have hwx : 0 < M.w δ x := Real.rpow_pos_of_pos (div_pos hs hLb) _
  have hρ3 : ‖(M.w δ x)⁻¹ • ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y)‖ ≤
      Λ ^ 3 * C₀ ^ ((3 : ℝ) / 2) * dm ^ δ := by
    refine b4.trans ?_
    rw [be_w_ratio]
    have h1 : (M.ρ (Φ y) / M.ρ x) ^ δ ≤ dm ^ δ := Real.rpow_le_rpow_of_nonpos hdm hd hδ
    have hC : 0 ≤ C₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (A.C₀_pos hc₀ x).le _
    simp only [neg_zero, Real.rpow_zero, mul_one, ENNReal.toReal_one]
    norm_num
    exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (pow_nonneg hΛ _) hC)
  have hp0 : (M.ρ x)⁻¹ ^ 0 • chartReading Φ (M.gaugeT ζ) y = chartReading Φ (M.gaugeT ζ) y := by
    rw [pow_zero, one_smul]
  rw [hp0] at b3
  rw [hFl]
  refine ⟨?_, ?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.fst_add, smul_add]
    refine (norm_add_le _ _).trans (add_le_add b1 ?_)
    have e : (M.w δ x)⁻¹ • ((M.τ₀ * M.ρ x) • (fderiv ℝ Theta ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y)
        ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y) : Alt 4)) =
        (M.τ₀ * M.ρ x) • (fderiv ℝ Theta ((M.ρ x)⁻¹ ^ 3 • chartReading Φ M.φ y)
        ((M.w δ x)⁻¹ • ((M.ρ x)⁻¹ ^ 3 • chartReading Φ ζ y)) : Alt 4) := by
      rw [smul_comm, ← map_smul]
    rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hCG _ _ hb hρ3) (by positivity)
  · simpa using b2
  · simpa using b3

end Existence
end EinsteinSmallDiameter
