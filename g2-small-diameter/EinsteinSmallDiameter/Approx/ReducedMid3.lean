import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.ReducedFarSkel

/-!
# `kd_mid`, part 3: norm algebra

`rmid_cofr_norm_sq`: `‖cofr_p v‖² = coframeSq p v`.  `rmid_theta_norm`: for `Θ = a ∧ k + t·cofr^* s₄`,
`‖Θ ∘ M‖ ≤ S c · c³ + ‖s₄‖ c⁴` when `‖cofr ∘ M‖ ≤ c`, `‖k ∘ M‖ ≤ c³`, `|a(Mw)| ≤ S c‖w‖`, `|t| ≤ 1`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion

/-- `‖cofr_p v‖² = coframeSq p v`. -/
theorem rmid_cofr_norm_sq (I : ConstructionInput) (p : BulkCover I.D) (v : E7) :
    ‖cofr I p v‖ ^ 2 = coframeSq p v := by
  have hnv : ‖cofr I p v‖ ^ 2 = ∑ j : Fin 7, ‖(show EuclideanSpace ℝ (Fin 7) from cofr I p v) j‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq (show EuclideanSpace ℝ (Fin 7) from cofr I p v)
  rw [hnv, Fin.sum_univ_succ]
  have hj : ∀ j : Fin 7, ‖(show EuclideanSpace ℝ (Fin 7) from cofr I p v) j‖ ^ 2 = (covAlt I p j ![v]) ^ 2 := by
    intro j
    have : (show EuclideanSpace ℝ (Fin 7) from cofr I p v) j = covAlt I p j ![v] := coord_cofr I p j v
    rw [this, Real.norm_eq_abs, sq_abs]
  simp only [hj]
  unfold coframeSq
  simp [covAlt]

/-- Norm of `Θ ∘ M` for `Θ = a ∧ k + t • cofr^* s₄`. -/
theorem rmid_theta_norm (a : Alt 1) (k3 : Alt 3) (s4 : Alt 4) (cf M : E7 →L[ℝ] E7) (t S c : ℝ) (hc0 : 0 ≤ c)
    (hS0 : 0 ≤ S) (hM : ‖cf.comp M‖ ≤ c) (ha : ∀ w : E7, |a ![M w]| ≤ S * c * ‖w‖)
    (hk : ‖k3.compContinuousLinearMap M‖ ≤ c ^ 3) (ht : |t| ≤ 1) :
    ‖(((ContinuousAlternatingMap.wedge a k3 : Alt (1 + 3)) : Alt 4) + t • pullAlt cf s4).compContinuousLinearMap M‖ ≤
      S * c * c ^ 3 + ‖s4‖ * c ^ 4 := by
  have hadd : ∀ (A B : Alt 4) (t : ℝ), (A + t • B).compContinuousLinearMap M =
      A.compContinuousLinearMap M + t • B.compContinuousLinearMap M := fun A B t => by ext v; rfl
  rw [hadd]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have e : ((ContinuousAlternatingMap.wedge a k3 : Alt (1 + 3)) : Alt 4).compContinuousLinearMap M =
        ContinuousAlternatingMap.wedge (a.compContinuousLinearMap M) (k3.compContinuousLinearMap M) :=
      (ContinuousAlternatingMap.wedge_compContinuousLinearMap M a k3).symm
    rw [e]
    refine (ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm _ _).trans ?_
    have h1 : ‖a.compContinuousLinearMap M‖ ≤ S * c := rfk_one_norm M a (S * c) (mul_nonneg hS0 hc0) ha
    exact mul_le_mul h1 hk (norm_nonneg _) (mul_nonneg hS0 hc0)
  · rw [norm_smul, Real.norm_eq_abs]
    have e : (pullAlt cf s4).compContinuousLinearMap M = pullAlt (cf.comp M) s4 := by
      ext v; rfl
    rw [e]
    have h2 := ContinuousAlternatingMap.norm_compContinuousLinearMap_le s4 (cf.comp M)
    unfold pullAlt
    simp only [Fintype.card_fin] at h2
    have h3 : ‖cf.comp M‖ ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hM 4
    calc |t| * ‖s4.compContinuousLinearMap (cf.comp M)‖ ≤ 1 * (‖s4‖ * c ^ 4) := by
          refine mul_le_mul ht (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _

end Approx
end EinsteinSmallDiameter
