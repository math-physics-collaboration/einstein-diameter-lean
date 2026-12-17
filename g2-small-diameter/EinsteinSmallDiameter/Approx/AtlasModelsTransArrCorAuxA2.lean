import EinsteinSmallDiameter.Approx.AtlasModelsTransArr
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiReadAuxR1
import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux3
import EinsteinSmallDiameter.Approx.RminLip7
import EinsteinSmallDiameter.Assembly.DiameterH

/-! Helpers for `AtlasModelsTransArrCor.lean`: T `tra_tail`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem traT_arith (Kc X Rm m L s LT : ℝ) (hX : 3 * |Kc| + 2 ≤ X) (hR2 : 2 ≤ Rm) (hRX : Rm ≤ X) (hs0 : 0 < s)
    (hs : s ≤ L) (hL : L = LT * X ^ 16) (hLT : 0 < LT) (hm : m = 1 / (2 * LT * X ^ 32)) :
    Kc * m * (2 * L + s * (Rm + 2)) * (Rm + 2) ≤ (X ^ 4)⁻¹ ∧ Kc * (X ^ 4)⁻¹ ≤ 1 / Rm := by
  have hK0 := abs_nonneg Kc
  have hX2 : 2 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hR0 : 0 < Rm := by linarith
  have hXp : ∀ n : ℕ, 0 < X ^ n := fun n => pow_pos hX0 n
  have hKX : |Kc| ≤ X := by linarith
  have hm0 : 0 < m := by rw [hm]; have := hXp 32; positivity
  have hmL : m * L = 1 / (2 * X ^ 16) := by
    rw [hm, hL]; have := hXp 16; have := hXp 32; field_simp
  have h1 : m * (2 * L + s * (Rm + 2)) ≤ m * L * (Rm + 4) := by
    have : 2 * L + s * (Rm + 2) ≤ L * (Rm + 4) := by nlinarith
    calc m * (2 * L + s * (Rm + 2)) ≤ m * (L * (Rm + 4)) := mul_le_mul_of_nonneg_left this hm0.le
      _ = _ := by ring
  have h2 : m * (2 * L + s * (Rm + 2)) ≤ (3 * X) / (2 * X ^ 16) := by
    calc _ ≤ m * L * (Rm + 4) := h1
      _ = (Rm + 4) / (2 * X ^ 16) := by rw [hmL]; ring
      _ ≤ (3 * X) / (2 * X ^ 16) := by
        apply div_le_div_of_nonneg_right _ (by have := hXp 16; positivity)
        linarith
  have hinv : (X ^ 4)⁻¹ = 1 / X ^ 4 := by simp
  constructor
  · have e1 : Kc * m * (2 * L + s * (Rm + 2)) * (Rm + 2) =
        Kc * (m * (2 * L + s * (Rm + 2))) * (Rm + 2) := by ring
    rw [e1]
    have e2 : Kc * (m * (2 * L + s * (Rm + 2))) * (Rm + 2) ≤ |Kc| * ((3 * X) / (2 * X ^ 16)) * (2 * X) := by
      have hL0 : 0 < L := by rw [hL]; have := hXp 16; positivity
      have hp : 0 ≤ m * (2 * L + s * (Rm + 2)) := by positivity
      have a1 : Kc * (m * (2 * L + s * (Rm + 2))) ≤ |Kc| * ((3 * X) / (2 * X ^ 16)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self Kc) hp).trans
          (mul_le_mul_of_nonneg_left h2 hK0)
      have : 0 ≤ |Kc| * ((3 * X) / (2 * X ^ 16)) := by have := hXp 16; positivity
      calc _ ≤ |Kc| * ((3 * X) / (2 * X ^ 16)) * (Rm + 2) := by
            apply mul_le_mul_of_nonneg_right a1 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) this
    refine e2.trans ?_
    rw [hinv]
    have e3 : |Kc| * ((3 * X) / (2 * X ^ 16)) * (2 * X) = 3 * |Kc| * X ^ 2 / X ^ 16 := by
      have := hXp 16; field_simp
    rw [e3, div_le_div_iff₀ (hXp 16) (hXp 4)]
    have : 3 * |Kc| * X ^ 2 * X ^ 4 ≤ X * X ^ 2 * X ^ 4 := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    have h13 : X * X ^ 2 * X ^ 4 ≤ 1 * X ^ 16 := by
      have : X ^ 16 = X * X ^ 2 * X ^ 4 * X ^ 9 := by ring
      rw [this, one_mul]
      have h9 : 1 ≤ X ^ 9 := one_le_pow₀ (by linarith)
      have : 0 < X * X ^ 2 * X ^ 4 := by positivity
      nlinarith
    linarith
  · rw [hinv, ← mul_div_assoc, mul_one, div_le_div_iff₀ (hXp 4) hR0]
    have : Kc * Rm ≤ |Kc| * X := by
      calc Kc * Rm ≤ |Kc| * Rm := mul_le_mul_of_nonneg_right (le_abs_self Kc) hR0.le
        _ ≤ |Kc| * X := mul_le_mul_of_nonneg_left hRX hK0
    have h2 : X * X ≤ X ^ 4 := by nlinarith [hXp 2, pow_pos hX0 3]
    nlinarith

/-- `o.y4 = a₀`, `o.y5 = b₀`. -/
theorem traT_o_y4 (fr : ArrFrame) : fr.o.y4 = fr.a₀ := by
  simp [ArrFrame.o, H.mul_y4]

theorem traT_o_y5 (fr : ArrFrame) : fr.o.y5 = fr.b₀ := by
  simp [ArrFrame.o, H.mul_y5]

/-- **Base coordinates of the frame** (`|X³|, |X⁴| ≤ rmin ≤ √3 L_b`; `|X¹|, |X²|` from `ArrFrameAt`). -/
theorem traT_X_bound (P : Params) (h23 : P.L2 = P.L3) (y₀ : H) (fr : ArrFrame) (hA : ArrFrameAt P y₀ fr) :
    |fr.X 1| ≤ 2 * P.L2 ∧ |fr.X 2| ≤ 2 * P.L2 ∧ |fr.X 3| ≤ 2 * P.L2 ∧ |fr.X 4| ≤ 2 * P.L2 := by
  obtain ⟨_, _, _, _, _, hΦ, hX1, hX2, q, hqF, hqa, hqb, hqc, hq⟩ := hA
  have hL2 := P.L2_pos
  have hrm : rPlane P.L2 P.L3 P.LT q y₀ ≤ 2 * P.L2 := by
    rw [hq]
    refine (RminLip.rml_rmin_le P y₀).trans ?_
    apply Real.sqrt_le_iff.2
    refine ⟨by linarith, ?_⟩
    rw [← h23]
    nlinarith [P.L2_ge, P.LT_pos]
  have hinv : (Nil.Phi q.F)⁻¹ y₀ = hExpAt P fr.o fr.X := by
    rw [hqF, ← hΦ]; simp
  have hb := Assembly.rPlane_ge_base P.L2 P.L3 P.LT q y₀
  rw [Xpl_fst, Xpl_snd, hinv, hqa, hqb, NearAux.hExpAt_y4, NearAux.hExpAt_y5, traT_o_y4, traT_o_y5] at hb
  have hL3 : 0 < P.L3 := P.L3_pos
  have e1 : P.L2 * (↑fr.a₀ + fr.X 3 / P.L2) - P.L2 * ↑fr.a₀ = fr.X 3 := by field_simp; ring
  have e2 : P.L3 * (↑fr.b₀ + fr.X 4 / P.L3) - P.L3 * ↑fr.b₀ = fr.X 4 := by field_simp; ring
  rw [e1, e2] at hb
  refine ⟨by linarith, by rw [h23]; linarith, by linarith [hb.1], by linarith [hb.2]⟩

theorem tra_tail' (hI : FamilyScales Is) (Kc : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
        (∀ i : Fin 4, |E7.coord (bIdx i) (arrXi fr (hiS hI Sf k p₀))| ≤
          2 * Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀) ∧
        Kc * Scales.mt (Is (k + Sf.N₀)).P * (2 * Scales.Lb (Is (k + Sf.N₀)).P + hiS hI Sf k p₀ * (Rm + 2)) *
          (Rm + 2) ≤ hiErr Sf k ∧
        Kc * hiErr Sf k ≤ 1 / Rm := by
  obtain ⟨N₁, hN₁⟩ := hsa_hiRX_ge hI (3 * |Kc| + 2)
  refine ⟨N₁, fun Sf hN k p₀ fr Rm hAH => ?_⟩
  obtain ⟨hA, hR2, hRX, -, -⟩ := hAH
  have hXB := hN₁ Sf hN k
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hL2 := (Is (k + Sf.N₀)).P.L2_pos
  have hL3 : (Is (k + Sf.N₀)).P.L3 = (Is (k + Sf.N₀)).P.L2 := (hI.L2_eq_L3 (k + Sf.N₀)).symm
  have hLb : Scales.Lb (Is (k + Sf.N₀)).P = (Is (k + Sf.N₀)).P.L2 := hsa_Lb_eq hI (k + Sf.N₀)
  set X := hiRX Sf k with hXdef
  have hX0 : 0 < X := by linarith [abs_nonneg Kc]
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
  have hs2 : hiS hI Sf k p₀ ≤ Scales.Lb (Is (k + Sf.N₀)).P := hsc.le
  have hmt : Scales.mt (Is (k + Sf.N₀)).P = 1 / (2 * (Is (k + Sf.N₀)).P.LT * X ^ 32) := by
    unfold Scales.mt
    rw [hL3, hL2eq]; have : 0 < X := hX0; field_simp
  obtain ⟨b2, b3⟩ := traT_arith Kc X Rm _ _ _ _ hXB hR2 hRX hsc.pos hs2 (hLb.trans hL2eq) hT hmt
  refine ⟨?_, ?_, ?_⟩
  · intro i
    have hb := traT_X_bound _ (hI.L2_eq_L3 _) _ fr hA
    rw [← hLb] at hb
    have hs := hsc.pos
    rw [le_div_iff₀ hs]
    have hc : ∀ j : Fin 6, E7.coord j.succ (arrXi fr (hiS hI Sf k p₀)) = fr.X j / hiS hI Sf k p₀ := fun j => by
      simp [arrXi, E7.coord_ofFun]
    have key : ∀ j : Fin 6, |fr.X j| ≤ 2 * Scales.Lb (Is (k + Sf.N₀)).P →
        |E7.coord j.succ (arrXi fr (hiS hI Sf k p₀))| * hiS hI Sf k p₀ ≤ 2 * Scales.Lb (Is (k + Sf.N₀)).P := by
      intro j hj
      rw [hc, abs_div, abs_of_pos hs, div_mul_cancel₀ _ hs.ne']
      exact hj
    fin_cases i
    · exact key 1 hb.1
    · exact key 2 hb.2.1
    · exact key 3 hb.2.2.1
    · exact key 4 hb.2.2.2
  · rw [hE]; exact b2
  · rw [hE]; exact b3

end Approx
end EinsteinSmallDiameter
