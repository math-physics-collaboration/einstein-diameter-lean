import EinsteinSmallDiameter.Approx.Phi1RefReadingAux8

/-!
# Phi1RefReadingAux10: jets of `PhiS` and of the `φ₁`-reading polynomial `QS`
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

/-- jets of `PhiS`, uniformly in `|c| ≤ c0`, `|ρ'| ≤ ρ0` and `Y` with jets `≤ CY`. -/
theorem jb_PhiS (c0 ρ0 CY : ℝ) (hc0 : 0 ≤ c0) (hCY : 0 ≤ CY) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c ρ' : ℝ) (Y : Fin 3 → E7 → Alt 2),
    |c| ≤ c0 → |ρ'| ≤ ρ0 → (∀ j, JB 3 (ball (0 : E7) 1) (Y j) CY) →
      JB 3 (ball (0 : E7) 1) (PhiS c ρ' Y) C := by
  set Ck := c0 * ‖E7.coord 2‖ with hCk
  set Lm := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt 3 →L[ℝ] Alt 3)‖ with hLm
  set Lm' := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt (1 + 2) →L[ℝ] Alt (1 + 2))‖ with hLm'
  set wl1 := ‖wedgeL 2 (tfm 1)‖ with hwl1
  set wl2 := ‖wedgeL 2 (tfm 2)‖ with hwl2
  set wl3 := ‖wedgeL 2 (tfm 3)‖ with hwl3
  have hCk0 : 0 ≤ Ck := by positivity
  have hLm0 : 0 ≤ Lm := norm_nonneg _
  have hLm0' : 0 ≤ Lm' := norm_nonneg _
  have hw1 : 0 ≤ wl1 := ContinuousLinearMap.opNorm_nonneg _
  have hw2 : 0 ≤ wl2 := ContinuousLinearMap.opNorm_nonneg _
  have hw3 : 0 ≤ wl3 := ContinuousLinearMap.opNorm_nonneg _
  refine ⟨(‖A0‖ + Lm * 2 ^ 3 * Ck * ‖A1‖) + ρ0 ^ 2 * (((wl1 * CY + Lm' * 2 ^ 3 * Ck * (wl3 * CY)) + wl2 * CY) + wl3 * CY),
    by positivity, fun c ρ' Y hc hρ hY ↦ ?_⟩
  have hk := jb_kfun c0 c hc
  have tA0 := JB.const (n := 3) (ball (0 : E7) 1) A0
  have tA1 := jb_smulfun (m := 3) (X := fun _ ↦ A1) hCk0 (norm_nonneg A1) hk (JB.const (n := 3) (ball (0 : E7) 1) A1)
  have y0a := jb_img (wedgeL 2 (tfm 1)) (hY 0)
  have y0' := jb_img (wedgeL 2 (tfm 3)) (hY 0)
  have y0b := jb_smulfun (m := 1 + 2) hCk0 (by positivity) hk y0'
  have y1 := jb_img (wedgeL 2 (tfm 2)) (hY 1)
  have y2 := jb_img (wedgeL 2 (tfm 3)) (hY 2)
  have ys := JB.add isOpen_ball (JB.add isOpen_ball (JB.add isOpen_ball y0a y0b) y1) y2
  have ys' := ys.smul_const isOpen_ball (ρ' ^ 2)
  have tot := JB.add isOpen_ball (JB.add isOpen_ball tA0 tA1) ys'
  refine (tot.mono le_rfl ?_).congr isOpen_ball (fun p _ ↦ rfl)
  have h1 : |ρ' ^ 2| ≤ ρ0 ^ 2 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 2
  have hS : 0 ≤ ((wl1 * CY + Lm' * 2 ^ 3 * Ck * (wl3 * CY)) + wl2 * CY) + wl3 * CY := by positivity
  have h2 : |ρ' ^ 2| * (((‖wedgeL 2 (tfm 1)‖ * CY + Lm' * 2 ^ 3 * Ck * (‖wedgeL 2 (tfm 3)‖ * CY)) +
      ‖wedgeL 2 (tfm 2)‖ * CY) + ‖wedgeL 2 (tfm 3)‖ * CY) ≤
      ρ0 ^ 2 * (((wl1 * CY + Lm' * 2 ^ 3 * Ck * (wl3 * CY)) + wl2 * CY) + wl3 * CY) :=
    mul_le_mul h1 le_rfl hS (by positivity)
  linarith

/-- the `φ₁`-reading polynomial (`dt¹²³`-free): `s⁻³ m̃ φ₁ = (m̃ g_s) • QS`. -/
noncomputable def QS (c ρ' : ℝ) (M1 M2 : E7 → Alt 1) (Ps : E7 → Alt 3) (p : E7) : Alt 3 :=
  ((-2 * ρ') • (ContinuousAlternatingMap.wedge (M1 p) (ContinuousAlternatingMap.wedge (tfm 3) (tfm 1)) +
      (-(c * E7.coord 2 p)) • ContinuousAlternatingMap.wedge (M1 p)
        (ContinuousAlternatingMap.wedge (tfm 3) (tfm 3))) +
    (-2 * ρ') • (ContinuousAlternatingMap.wedge (M2 p) (ContinuousAlternatingMap.wedge (tfm 1) (tfm 2)) +
      (-(c * E7.coord 2 p)) • ContinuousAlternatingMap.wedge (M2 p)
        (ContinuousAlternatingMap.wedge (tfm 3) (tfm 2)))) + ρ' ^ 3 • Ps p

theorem jb_QS (c0 ρ0 CM CP : ℝ) (hc0 : 0 ≤ c0) (hρ0 : 0 ≤ ρ0) (hCM : 0 ≤ CM) (hCP : 0 ≤ CP) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c ρ' : ℝ) (M1 M2 : E7 → Alt 1) (Ps : E7 → Alt 3),
    |c| ≤ c0 → |ρ'| ≤ ρ0 → JB 3 (ball (0 : E7) 1) M1 CM → JB 3 (ball (0 : E7) 1) M2 CM →
      JB 3 (ball (0 : E7) 1) Ps CP → JB 3 (ball (0 : E7) 1) (QS c ρ' M1 M2 Ps) C := by
  set Ck := c0 * ‖E7.coord 2‖ with hCk
  set Lm := ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt (1 + 2) →L[ℝ] Alt (1 + 2))‖ with hLm
  set r1 := ‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 1))‖ with hr1
  set r2 := ‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 3))‖ with hr2
  set r3 := ‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 1) (tfm 2))‖ with hr3
  set r4 := ‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 2))‖ with hr4
  have hCk0 : 0 ≤ Ck := by positivity
  have hLm0 : 0 ≤ Lm := norm_nonneg _
  have hr10 : 0 ≤ r1 := ContinuousLinearMap.opNorm_nonneg _
  have hr20 : 0 ≤ r2 := ContinuousLinearMap.opNorm_nonneg _
  have hr30 : 0 ≤ r3 := ContinuousLinearMap.opNorm_nonneg _
  have hr40 : 0 ≤ r4 := ContinuousLinearMap.opNorm_nonneg _
  set S1 := (r1 * CM + Lm * 2 ^ 3 * Ck * (r2 * CM)) with hS1
  set S2 := (r3 * CM + Lm * 2 ^ 3 * Ck * (r4 * CM)) with hS2
  have hS1' : 0 ≤ S1 := by positivity
  have hS2' : 0 ≤ S2 := by positivity
  refine ⟨(|2| * ρ0) * S1 + (|2| * ρ0) * S2 + ρ0 ^ 3 * CP, by positivity, fun c ρ' M1 M2 Ps hc hρ hM1 hM2 hP ↦ ?_⟩
  have hk := jb_kfun c0 c hc
  have a1 := jb_img (wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 1))) hM1
  have a2' := jb_img (wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 3))) hM1
  have a2 := jb_smulfun (m := 1 + 2) hCk0 (by positivity) hk a2'
  have b1 := jb_img (wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 1) (tfm 2))) hM2
  have b2' := jb_img (wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 2))) hM2
  have b2 := jb_smulfun (m := 1 + 2) hCk0 (by positivity) hk b2'
  have u1 := (JB.add isOpen_ball a1 a2).smul_const isOpen_ball (-2 * ρ')
  have u2 := (JB.add isOpen_ball b1 b2).smul_const isOpen_ball (-2 * ρ')
  have u3 := hP.smul_const isOpen_ball (ρ' ^ 3)
  have tot := JB.add isOpen_ball (JB.add isOpen_ball u1 u2) u3
  refine (tot.mono le_rfl ?_).congr isOpen_ball (fun p _ ↦ rfl)
  have h1 : |-2 * ρ'| ≤ |2| * ρ0 := by
    rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hρ (abs_nonneg _)
  have h3 : |ρ' ^ 3| ≤ ρ0 ^ 3 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hρ 3
  have e1 : |-2 * ρ'| * (‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 1))‖ * CM +
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt (1 + 2) →L[ℝ] Alt (1 + 2))‖ * 2 ^ 3 * Ck *
        (‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 3))‖ * CM)) ≤ (|2| * ρ0) * S1 :=
    mul_le_mul h1 le_rfl hS1' (by positivity)
  have e2 : |-2 * ρ'| * (‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 1) (tfm 2))‖ * CM +
      ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Alt (1 + 2) →L[ℝ] Alt (1 + 2))‖ * 2 ^ 3 * Ck *
        (‖wedgeR 1 (ContinuousAlternatingMap.wedge (tfm 3) (tfm 2))‖ * CM)) ≤ (|2| * ρ0) * S2 :=
    mul_le_mul h1 le_rfl hS2' (by positivity)
  have e3 : |ρ' ^ 3| * CP ≤ ρ0 ^ 3 * CP := mul_le_mul_of_nonneg_right h3 hCP
  linarith

end Phi1RR2
end Approx
end EinsteinSmallDiameter
