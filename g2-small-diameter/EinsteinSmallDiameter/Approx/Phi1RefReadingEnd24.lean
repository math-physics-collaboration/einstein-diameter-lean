import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd13
import EinsteinSmallDiameter.Approx.Phi1BoundsMu

/-!
# Phi1RefReadingEnd24: matching, algebra — the extension `phiProdTNX` of `φ_prod^TN` and its end reading
`reading_phiProdTNX_end`: `s⁻³ chartReading (phiProdTNX) = PhiS c (1/8) (Yend WT_j)`, hence
`s⁻³ chartReading (φ_prod − φ_prod^TN) = PhiD c (1/8) (Yend W_j − Yend WT_j)` (`PhiD` = the `Y`-part of `PhiS`, linear in `Y`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the `Y`-part of `PhiS`, linear in `Y`. -/
noncomputable def PhiD (c ρ' : ℝ) (Y : Fin 3 → E7 → Alt 2) (p : E7) : Alt 3 :=
  ρ' ^ 2 • (((ContinuousAlternatingMap.wedge (tfm 1) (Y 0 p) +
      (-(c * E7.coord 2 p)) • ContinuousAlternatingMap.wedge (tfm 3) (Y 0 p)) +
      ContinuousAlternatingMap.wedge (tfm 2) (Y 1 p)) + ContinuousAlternatingMap.wedge (tfm 3) (Y 2 p))

theorem wedge_sub_right' {k l : ℕ} (a : Alt k) (b b' : Alt l) :
    ContinuousAlternatingMap.wedge a (b - b') =
      ContinuousAlternatingMap.wedge a b - ContinuousAlternatingMap.wedge a b' := by
  have : b - b' = b + (-1 : ℝ) • b' := by module
  rw [this, ContinuousAlternatingMap.wedge_add_right, ContinuousAlternatingMap.wedge_smul_right]
  module

theorem PhiS_sub_PhiS (c ρ' : ℝ) (Y Y' : Fin 3 → E7 → Alt 2) (p : E7) :
    PhiS c ρ' Y p - PhiS c ρ' Y' p = PhiD c ρ' (fun j q ↦ Y j q - Y' j q) p := by
  unfold PhiS PhiD
  simp only [wedge_sub_right']
  module

theorem jb_PhiD (c0 ρ0 : ℝ) (hc0 : 0 ≤ c0) : ∃ KD : ℝ, 0 ≤ KD ∧ ∀ (c ρ' CY : ℝ) (Y : Fin 3 → E7 → Alt 2),
    0 ≤ CY → |c| ≤ c0 → |ρ'| ≤ ρ0 → (∀ j, JB 3 (ball (0 : E7) 1) (Y j) CY) →
      JB 3 (ball (0 : E7) 1) (PhiD c ρ' Y) (KD * CY) := by
  set Ck := c0 * ‖E7.coord 2‖ with hCk
  set Lm' := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt (1 + 2) →L[ℝ] Alt (1 + 2))‖ with hLm'
  set wl1 := ‖wedgeL 2 (tfm 1)‖ with hwl1
  set wl2 := ‖wedgeL 2 (tfm 2)‖ with hwl2
  set wl3 := ‖wedgeL 2 (tfm 3)‖ with hwl3
  have hCk0 : 0 ≤ Ck := by positivity
  have hLm0' : 0 ≤ Lm' := norm_nonneg _
  have hw1 : 0 ≤ wl1 := ContinuousLinearMap.opNorm_nonneg _
  have hw2 : 0 ≤ wl2 := ContinuousLinearMap.opNorm_nonneg _
  have hw3 : 0 ≤ wl3 := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨ρ0 ^ 2 * (((wl1 + Lm' * 2 ^ 3 * Ck * wl3) + wl2) + wl3), by positivity,
    fun c ρ' CY Y hCY hc hρ hY ↦ ?_⟩
  have hk := jb_kfun c0 c hc
  have y0a := jb_img (wedgeL 2 (tfm 1)) (hY 0)
  have y0' := jb_img (wedgeL 2 (tfm 3)) (hY 0)
  have y0b := jb_smulfun (m := 1 + 2) hCk0 (by positivity) hk y0'
  have y1 := jb_img (wedgeL 2 (tfm 2)) (hY 1)
  have y2 := jb_img (wedgeL 2 (tfm 3)) (hY 2)
  have ys := JB.add isOpen_ball (JB.add isOpen_ball (JB.add isOpen_ball y0a y0b) y1) y2
  have ys' := ys.smul_const isOpen_ball (ρ' ^ 2)
  refine (ys'.mono le_rfl ?_).congr isOpen_ball (fun p _ ↦ rfl)
  have h1 : |ρ' ^ 2| ≤ ρ0 ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  have hS : 0 ≤ ((wl1 * CY + Lm' * 2 ^ 3 * Ck * (wl3 * CY)) + wl2 * CY) + wl3 * CY := by positivity
  have h2 := mul_le_mul h1 le_rfl hS (by positivity)
  calc |ρ' ^ 2| * (((‖wedgeL 2 (tfm 1)‖ * CY + Lm' * 2 ^ 3 * Ck * (‖wedgeL 2 (tfm 3)‖ * CY)) +
      ‖wedgeL 2 (tfm 2)‖ * CY) + ‖wedgeL 2 (tfm 3)‖ * CY) ≤
      ρ0 ^ 2 * (((wl1 * CY + Lm' * 2 ^ 3 * Ck * (wl3 * CY)) + wl2 * CY) + wl3 * CY) := h2
    _ = ρ0 ^ 2 * (((wl1 + Lm' * 2 ^ 3 * Ck * wl3) + wl2) + wl3) * CY := by ring

theorem chartReading_sub {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] {k : ℕ} (Ψ : E7 → X)
    (a b : TauCeti.RoughForm 𝓘₇ X ℝ k) (p : E7) :
    chartReading Ψ (a - b) p = chartReading Ψ a p - chartReading Ψ b p := by
  unfold chartReading
  ext v
  rfl

/-- `g_s² WT_i` on `ℝ³ × Y`. -/
noncomputable def WcTX (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2)
    (i : Fin 3) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 2 :=
  P.gs ^ 2 • YFX AH (WT i)

/-- `φ_prod^TN` on `ℝ³ × Y`. -/
noncomputable def phiProdTNX (P : Params) (AH : AtiyahHitchinData) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2) :
    TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3 :=
  (TauCeti.RoughForm.wedge (LamX P AH 0) (TauCeti.RoughForm.wedge (LamX P AH 1) (LamX P AH 2)) :
      TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3) +
    (((TauCeti.RoughForm.wedge (LamX P AH 0) (WcTX P AH WT 0) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3) +
      TauCeti.RoughForm.wedge (LamX P AH 1) (WcTX P AH WT 1)) + TauCeti.RoughForm.wedge (LamX P AH 2) (WcTX P AH WT 2))

theorem reading_phiProdTNX_end (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ) (h : GHPt P AH north x₀ s hi) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2) {p : E7}
    (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdTNX P AH WT) p =
      PhiS (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun j q ↦ Yend P AH north x₀ ψ₀ s (WT j) q) p := by
  have hs := h.1
  have hL := fun j ↦ reading_lam_end P AH n₀ north x₀ ψ₀ s hi h hp j
  have hW : ∀ j : Fin 3, chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (WcTX P AH WT j) p =
      (P.gs ^ 2 * ghκ P s ^ 2) • Yend P AH north x₀ ψ₀ s (WT j) p := fun j ↦ by
    unfold WcTX
    rw [chartReading_smul, reading_YFX_end P AH n₀ north x₀ ψ₀ s hi h _ hp, smul_smul]
  set κ := ghκ P s with hκdef
  set c := s * P.LT / (P.L2 * P.L3) with hc
  set T1 : Alt 3 := ContinuousAlternatingMap.wedge (lamS c 0 p)
    (ContinuousAlternatingMap.wedge (lamS c 1 p) (lamS c 2 p)) with hT1
  set T2 : Alt 3 := (ContinuousAlternatingMap.wedge (lamS c 0 p) (Yend P AH north x₀ ψ₀ s (WT 0) p) +
    ContinuousAlternatingMap.wedge (lamS c 1 p) (Yend P AH north x₀ ψ₀ s (WT 1) p)) +
    ContinuousAlternatingMap.wedge (lamS c 2 p) (Yend P AH north x₀ ψ₀ s (WT 2) p) with hT2
  have hsum : chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdTNX P AH WT) p =
      s ^ 3 • T1 + (s * (P.gs ^ 2 * κ ^ 2)) • T2 := by
    unfold phiProdTNX
    simp only [chartReading_add, chartReading_wedge, hL, hW]
    simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, hT1, hT2]
    module
  have e1 : s⁻¹ ^ 3 * s ^ 3 = 1 := by field_simp
  have e2 : s⁻¹ ^ 3 * (s * (P.gs ^ 2 * κ ^ 2)) = (1 / 8 : ℝ) ^ 2 := by
    have : P.gs ^ 2 * κ ^ 2 = (1 / 8 : ℝ) ^ 2 * s ^ 2 := by rw [← mul_pow, hκdef, ghκ_rho, mul_pow]
    rw [this]; field_simp
  rw [hsum, smul_add, smul_smul, smul_smul, e1, e2, one_smul]
  simp only [PhiS, A0, A1, W23, hT1, hT2, lamS, ContinuousAlternatingMap.wedge_add_left,
    ContinuousAlternatingMap.wedge_smul_left]

/-- the reading of `φ_prod − φ_prod^TN`. -/
theorem reading_matching_end (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ) (h : GHPt P AH north x₀ s hi) (WT : Fin 3 → TauCeti.RoughForm 𝓘₄ AH.Y ℝ 2) {p : E7}
    (hp : p ∈ ball (0 : E7) 1) :
    s⁻¹ ^ 3 • chartReading (endChartU P AH n₀ north x₀ ψ₀ s) (phiProdX P AH - phiProdTNX P AH WT) p =
      PhiD (s * P.LT / (P.L2 * P.L3)) (1 / 8) (fun j q ↦ Yend P AH north x₀ ψ₀ s (AH.W j).val q -
        Yend P AH north x₀ ψ₀ s (WT j) q) p := by
  rw [chartReading_sub, smul_sub, reading_phiProdX_end P AH n₀ north x₀ ψ₀ s hi h hp,
    reading_phiProdTNX_end P AH n₀ north x₀ ψ₀ s hi h WT hp, PhiS_sub_PhiS]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
