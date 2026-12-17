import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesBaseAux1

/-!
# `Rb_jets` helper 2 (DJ-5): the `ω`-components with the factor `ε`, and the jets of `Rb`
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace BaseAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux BulkTorsion

section OmegaEps
open Existence Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials

theorem omega_part_bound_eps (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (y : H) (a' b' : ℝ) (ha : |a'| ≤ 1 / 8) (hb : |b'| ≤ 1 / 8) (s t : E6) (S T : ℝ)
    (hs : ∀ a, |eLin P y a s| ≤ S) (ht : ∀ a, |eLin P y a t| ≤ T) :
    |2 * ((2 * Real.pi * P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) s * EuclideanSpace.proj (3 : Fin 6) t -
        EuclideanSpace.proj (3 : Fin 6) s * EuclideanSpace.proj (1 : Fin 6) t) +
      (2 * Real.pi * P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) s * EuclideanSpace.proj (4 : Fin 6) t -
        EuclideanSpace.proj (4 : Fin 6) s * EuclideanSpace.proj (2 : Fin 6) t))| ≤ 4 * Real.pi * Scales.mt P * Scales.ε P * (S * T) := by
  have hL2 := P.L2_pos
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hS : 0 ≤ S := (abs_nonneg _).trans (hs 0)
  have hT : 0 ≤ T := (abs_nonneg _).trans (ht 0)
  have hε1 := eps_le_one P h23 hgs
  have hε0 : 0 < Scales.ε P := div_pos P.gs_pos hLT
  have hq : P.gs / P.L2 ^ 2 = 2 * Scales.mt P * Scales.ε P := by
    unfold Scales.mt Scales.ε
    rw [← h23] at *
    field_simp
  have br : ∀ k1 k2 : Fin 6, (k1 = 1 ∨ k1 = 2 ∨ k1 = 3 ∨ k1 = 4) → (k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4) →
      |EuclideanSpace.proj k1 s * EuclideanSpace.proj k2 t - EuclideanSpace.proj k2 s * EuclideanSpace.proj k1 t| ≤
        2 * (S * T) / P.L2 ^ 2 := by
    intro k1 k2 h1 h2
    have a1 := proj_bound P h23 y k1 h1 s S (hs k1)
    have a2 := proj_bound P h23 y k2 h2 s S (hs k2)
    have b1 := proj_bound P h23 y k1 h1 t T (ht k1)
    have b2 := proj_bound P h23 y k2 h2 t T (ht k2)
    have m1 : |EuclideanSpace.proj k1 s * EuclideanSpace.proj k2 t| ≤ (S / P.L2) * (T / P.L2) := by
      rw [abs_mul]; exact mul_le_mul a1 b2 (abs_nonneg _) (by positivity)
    have m2 : |EuclideanSpace.proj k2 s * EuclideanSpace.proj k1 t| ≤ (S / P.L2) * (T / P.L2) := by
      rw [abs_mul]; exact mul_le_mul a2 b1 (abs_nonneg _) (by positivity)
    have := abs_sub (EuclideanSpace.proj k1 s * EuclideanSpace.proj k2 t) (EuclideanSpace.proj k2 s * EuclideanSpace.proj k1 t)
    have e : 2 * (S * T) / P.L2 ^ 2 = (S / P.L2) * (T / P.L2) + (S / P.L2) * (T / P.L2) := by field_simp; ring
    linarith
  have b13 := br 1 3 (by simp) (by simp)
  have b24 := br 2 4 (by simp) (by simp)
  have hc1 : |2 * Real.pi * P.gs * a'| ≤ Real.pi * P.gs / 4 := by
    rw [abs_mul, abs_of_pos (by have := P.gs_pos; positivity)]
    have := mul_le_mul_of_nonneg_left ha (by have := P.gs_pos; positivity : (0:ℝ) ≤ 2 * Real.pi * P.gs)
    nlinarith
  have hc2 : |2 * Real.pi * P.gs * b'| ≤ Real.pi * P.gs / 4 := by
    rw [abs_mul, abs_of_pos (by have := P.gs_pos; positivity)]
    have := mul_le_mul_of_nonneg_left hb (by have := P.gs_pos; positivity : (0:ℝ) ≤ 2 * Real.pi * P.gs)
    nlinarith
  have hQ : 0 ≤ 2 * (S * T) / P.L2 ^ 2 := by positivity
  have t1 : |(2 * Real.pi * P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) s * EuclideanSpace.proj (3 : Fin 6) t -
        EuclideanSpace.proj (3 : Fin 6) s * EuclideanSpace.proj (1 : Fin 6) t)| ≤
      (Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hc1 b13 (abs_nonneg _) (by have := P.gs_pos; positivity)
  have t2 : |(2 * Real.pi * P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) s * EuclideanSpace.proj (4 : Fin 6) t -
        EuclideanSpace.proj (4 : Fin 6) s * EuclideanSpace.proj (2 : Fin 6) t)| ≤
      (Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2) := by
    rw [abs_mul]; exact mul_le_mul hc2 b24 (abs_nonneg _) (by have := P.gs_pos; positivity)
  rw [abs_mul, abs_two]
  have hsum := abs_add_le ((2 * Real.pi * P.gs * a') * (EuclideanSpace.proj (1 : Fin 6) s * EuclideanSpace.proj (3 : Fin 6) t -
        EuclideanSpace.proj (3 : Fin 6) s * EuclideanSpace.proj (1 : Fin 6) t))
      ((2 * Real.pi * P.gs * b') * (EuclideanSpace.proj (2 : Fin 6) s * EuclideanSpace.proj (4 : Fin 6) t -
        EuclideanSpace.proj (4 : Fin 6) s * EuclideanSpace.proj (2 : Fin 6) t))
  have key : 2 * ((Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2) + (Real.pi * P.gs / 4) * (2 * (S * T) / P.L2 ^ 2)) =
      2 * Real.pi * (P.gs / P.L2 ^ 2) * (S * T) := by field_simp; ring
  rw [hq] at key
  have hST : 0 ≤ S * T := mul_nonneg hS hT
  have e : 2 * Real.pi * (2 * Scales.mt P * Scales.ε P) * (S * T) = 4 * Real.pi * Scales.mt P * Scales.ε P * (S * T) := by ring
  nlinarith [mul_nonneg hmt.le hST]

/-- The `ω`-components, exactly. -/
theorem wc_eq (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : Construction.E3) (i j : Fin 6) :
    wc P Fm a b n₀ i j =
      omegaAB P a b ![Xf P i (psiHat P Fm n₀ 0), Xf P j (psiHat P Fm n₀ 0)] := by
  unfold wc baseCoef f0c
  have e0 : ∀ w : E6, F0 P (toE6.symm w) ![Xf P i w, Xf P j w] =
      Scales.mt P * (5 * evp 0 5 i j - 3 * evp 1 3 i j + 3 * evp 2 4 i j) := by
    intro w
    show F0 P (toE6.symm w) ![frameVec P (toE6.symm w) i, frameVec P (toE6.symm w) j] = _
    unfold F0
    simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
      ContinuousAlternatingMap.add_apply, e2_eval, smul_eq_mul]
  simp only [ContinuousAlternatingMap.sub_apply]
  rw [e0]
  ring

theorem wc_abs_le (P : Params) (h23 : P.L2 = P.L3) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi)
    (Fm : Fam) (a b : ℝ) (ha : |a| ≤ 1 / 8) (hb : |b| ≤ 1 / 8) (n₀ : Construction.E3) (i j : Fin 6) :
    |wc P Fm a b n₀ i j| ≤ 4 * Real.pi * Scales.mt P * Scales.ε P := by
  rw [wc_eq]
  set z := psiHat P Fm n₀ 0
  have := omega_part_bound_eps P h23 hgs (toE6.symm z) a b ha hb (Xf P i z) (Xf P j z) 1 1
    (fun c => by
      show |eLin P (toE6.symm z) c (frameVec P (toE6.symm z) i)| ≤ 1
      rw [eLin_frameVec]; split_ifs <;> norm_num)
    (fun c => by
      show |eLin P (toE6.symm z) c (frameVec P (toE6.symm z) j)| ≤ 1
      rw [eLin_frameVec]; split_ifs <;> norm_num)
  unfold omegaAB
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, CD.wedge2_apply, smul_eq_mul]
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq (by ring)))
  congr 1
  ring

end OmegaEps

end BaseAux
end DJet
end Approx
end EinsteinSmallDiameter
