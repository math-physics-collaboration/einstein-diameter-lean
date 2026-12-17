import EinsteinSmallDiameter.Approx.AtlasModelsArrNear1
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC4

/-!
# Array near-plane: arithmetic lemma `arrN_num`
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter Set

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- `ε ≤ (L_T/L_b)²` and `L_T ≤ L_b` for members with `2 ≤ hiRX`. -/
theorem n1_eps_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (hX : 2 ≤ hiRX Sf k) :
    Scales.ε (Is (k + Sf.N₀)).P ≤ (hiRX Sf k ^ 16)⁻¹ ^ 2 ∧
      (Is (k + Sf.N₀)).P.LT ≤ Scales.Lb (Is (k + Sf.N₀)).P := by
  set X := hiRX Sf k with hXdef
  have hX1 : 1 ≤ X := by linarith
  set P := (Is (k + Sf.N₀)).P with hP
  have hLb : Scales.Lb P = P.L2 := whn_Lb_eq hI _
  have hT := P.LT_pos
  have hL2 := P.L2_pos
  have h16 : X ^ 16 = P.L2 / P.LT := by rw [hXdef, whn_X16, hLb]
  have hLT : P.LT = P.L2 / X ^ 16 := by
    rw [h16]; field_simp
  have hmt : Scales.mt P = P.LT / (2 * P.L2 ^ 2) := by
    unfold Scales.mt; rw [← hI.L2_eq_L3 (k + Sf.N₀)]; ring
  have hε : Scales.ε P = 5 / (2 * Real.pi) * (X ^ 16)⁻¹ ^ 2 := by
    unfold Scales.ε
    rw [hI.gs_eq (k + Sf.N₀), hmt, hLT]
    field_simp
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hX16 : 1 ≤ X ^ 16 := one_le_pow₀ hX1
  refine ⟨?_, ?_⟩
  · rw [hε]
    have h1 : 5 / (2 * Real.pi) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc 5 / (2 * Real.pi) * (X ^ 16)⁻¹ ^ 2 ≤ 1 * (X ^ 16)⁻¹ ^ 2 := by gcongr
      _ = _ := one_mul _
  · rw [hLb, hLT]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

theorem arrN_num_aux (hI : FamilyScales Is) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kq : ℝ), 0 ≤ Kq ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        Rm ^ 2 * (Scales.mt (Is (k + Sf.N₀)).P * (Is (k + Sf.N₀)).P.LT + Scales.ε (Is (k + Sf.N₀)).P) ≤
          Kq * hiErr Sf k := by
  obtain ⟨Nn, hnum⟩ := hiC_num hI 0 le_rfl
  refine ⟨Nn, 36, by norm_num, ?_⟩
  intro Sf hT k p₀ fr Rm hA
  have hNn : Nn ≤ Sf.N₀ := hT.2.2.2
  have hRm2 : 2 ≤ Rm := hA.2.1
  have hRmX : Rm ≤ hiRX Sf k := hA.2.2.1
  have hX2 : 2 ≤ hiRX Sf k := hRm2.trans hRmX
  obtain ⟨hε, hLTb⟩ := n1_eps_le hI Sf k hX2
  have hLT := (Is (k + Sf.N₀)).P.LT_pos
  obtain ⟨-, hB, -⟩ := hnum Sf hNn k _ Rm hLT hLTb (by linarith) (by linarith)
  set P := (Is (k + Sf.N₀)).P with hP
  set X := hiRX Sf k with hXdef
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hEdef
  have hX16 : (2:ℝ) ^ 16 ≤ X ^ 16 := pow_le_pow_left₀ (by norm_num) hX2 16
  have hu : (X ^ 16)⁻¹ ≤ 1 / 2 ^ 16 := by
    rw [one_div]; exact inv_anti₀ (by positivity) hX16
  have hεle : Scales.ε P ≤ 1 / 2 ^ 16 := by
    refine hε.trans ?_
    have h0 : 0 ≤ (X ^ 16)⁻¹ := by positivity
    calc (X ^ 16)⁻¹ ^ 2 ≤ (X ^ 16)⁻¹ * 1 := by
          rw [sq]; gcongr; exact hu.trans (by norm_num)
      _ ≤ _ := by rw [mul_one]; exact hu
  have hεpos : 0 < Scales.ε P := by
    have := hI.gs_eq (k + Sf.N₀)
    unfold Scales.ε
    have hg := P.gs_pos
    have hm : 0 < Scales.mt P := by
      have : Scales.mt P = P.LT / (2 * P.L2 ^ 2) := by
        unfold Scales.mt; rw [← hI.L2_eq_L3 (k + Sf.N₀)]; ring
      rw [this]; exact div_pos hLT (by have := P.L2_pos; positivity)
    positivity
  have hlog : 1 ≤ Real.log (1 / Scales.ε P) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9; linarith
    refine he.trans ?_
    rw [le_div_iff₀ hεpos]
    nlinarith
  have hEge : Scales.ε P ≤ E := by
    rw [hEdef]; nlinarith
  have hmtLT : 0 ≤ Scales.mt P * P.LT := mul_nonneg (abx_mt_nonneg P) hLT.le
  have hRm1 : 1 ≤ Rm := by linarith
  have hE0 : 0 ≤ E := hεpos.le.trans hEge
  calc Rm ^ 2 * (Scales.mt P * P.LT + Scales.ε P) ≤ Rm ^ 3 * (Scales.mt P * P.LT + E * Rm) := by
        have h1 : Scales.mt P * P.LT + Scales.ε P ≤ Scales.mt P * P.LT + E * Rm := by
          have : E ≤ E * Rm := le_mul_of_one_le_right hE0 hRm1
          linarith
        have h2 : Rm ^ 2 ≤ Rm ^ 3 := pow_le_pow_right₀ hRm1 (by norm_num)
        have h3 : 0 ≤ Scales.mt P * P.LT + Scales.ε P := by positivity
        calc _ ≤ Rm ^ 3 * (Scales.mt P * P.LT + Scales.ε P) := by gcongr
          _ ≤ _ := by gcongr
    _ ≤ 36 * hiErr Sf k := hB

end ArrNear
end Approx
end EinsteinSmallDiameter
