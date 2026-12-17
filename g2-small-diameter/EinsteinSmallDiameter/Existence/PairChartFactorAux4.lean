import EinsteinSmallDiameter.Existence.PairChartFactorAux3
import EinsteinSmallDiameter.Existence.DiracFactor
import EinsteinSmallDiameter.Existence.ThetaSmooth

/-!
# Pair factor, part 1: matrices on `ℝ⁸`, the constant tables as operators and their polarised
Dirac identity

`pbMat M` is the operator of the matrix `M : Fin 8 → Fin 8 → ℝ`. `pbA0 ξ`, `pbK0 ξ` are the symbol
`dhatSymbol` and the factor `dhatFactor` at the covector `ξ`; `pb_fac8` is `K(ξ)A(η) + K(η)A(ξ) = 2⟨ξ,η⟩`.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace Existence
open G2 E7

local notation "V8" => EuclideanSpace ℝ (Fin 8)

/-- The operator of a matrix on `ℝ⁸`. -/
noncomputable def pbMat (M : Fin 8 → Fin 8 → ℝ) : V8 →L[ℝ] V8 :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))

theorem pbMat_apply (M : Fin 8 → Fin 8 → ℝ) (s : V8) (m : Fin 8) :
    pbMat M s m = ∑ n, M m n * s n := by
  simp [pbMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

theorem pbMat_comp (M N : Fin 8 → Fin 8 → ℝ) :
    (pbMat M).comp (pbMat N) = pbMat (fun m b => ∑ n, M m n * N n b) := by
  ext1 s
  ext1 m
  simp only [ContinuousLinearMap.comp_apply, pbMat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun n _ => ?_
  ring

theorem pbMat_add (M N : Fin 8 → Fin 8 → ℝ) : pbMat M + pbMat N = pbMat (fun m n => M m n + N m n) := by
  ext1 s; ext1 m
  simp only [ContinuousLinearMap.add_apply, PiLp.add_apply, pbMat_apply, add_mul, Finset.sum_add_distrib]

theorem pbMat_smul (c : ℝ) (M : Fin 8 → Fin 8 → ℝ) : c • pbMat M = pbMat (fun m n => c * M m n) := by
  ext1 s; ext1 m
  simp only [ContinuousLinearMap.smul_apply, PiLp.smul_apply, pbMat_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

theorem pbMat_id : ContinuousLinearMap.id ℝ V8 = pbMat (fun m n => if m = n then 1 else 0) := by
  ext1 s; ext1 m
  simp [pbMat_apply]

/-- the symbol `dhatSymbol` at a covector -/
def pbA0M (ξ : Fin 7 → ℝ) (m n : Fin 8) : ℝ := ∑ j, ξ j * (dhatSymbol j m n : ℝ)
/-- the factor `dhatFactor` at a covector -/
def pbK0M (ξ : Fin 7 → ℝ) (m n : Fin 8) : ℝ := ∑ j, ξ j * ((dhatFactor j m n : ℚ) : ℝ)

theorem pb_fac8 (ξ η : Fin 7 → ℝ) (a b : Fin 8) :
    ∑ m, (pbK0M ξ a m * pbA0M η m b + pbK0M η a m * pbA0M ξ m b) =
      2 * (∑ l, ξ l * η l) * (if a = b then 1 else 0) := by
  have h : ∀ i j : Fin 7, ∑ m, (((dhatFactor i a m : ℚ) : ℝ) * (dhatSymbol j m b : ℝ) +
      ((dhatFactor j a m : ℚ) : ℝ) * (dhatSymbol i m b : ℝ)) =
      2 * ((if i = j then 1 else 0) * (if a = b then 1 else 0)) := by
    intro i j
    have := congrArg (fun q : ℚ => (q : ℝ)) (dhat_dirac_factor i j a b)
    simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast] at this
    rw [this]
    simp only [dl, dl8]
    by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab]
  have hK : ∀ ξ η : Fin 7 → ℝ, ∑ m, pbK0M ξ a m * pbA0M η m b =
      ∑ i, ∑ j, ξ i * η j * ∑ m, (((dhatFactor i a m : ℚ) : ℝ) * (dhatSymbol j m b : ℝ)) := by
    intro ξ η
    unfold pbK0M pbA0M
    simp_rw [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have h2 : ∀ i j : Fin 7, ∑ m, (((dhatFactor i a m : ℚ) : ℝ) * (dhatSymbol j m b : ℝ)) +
      ∑ m, (((dhatFactor j a m : ℚ) : ℝ) * (dhatSymbol i m b : ℝ)) =
      2 * ((if i = j then 1 else 0) * (if a = b then 1 else 0)) := by
    intro i j
    rw [← Finset.sum_add_distrib]
    exact h i j
  rw [Finset.sum_add_distrib, hK ξ η, hK η ξ]
  rw [Finset.sum_comm (f := fun j i => η j * ξ i * ∑ m, (((dhatFactor j a m : ℚ) : ℝ) * (dhatSymbol i m b : ℝ)))]
  rw [← Finset.sum_add_distrib]
  have h3 : ∀ i j : Fin 7, ξ i * η j * ∑ m, (((dhatFactor i a m : ℚ) : ℝ) * (dhatSymbol j m b : ℝ)) +
      η j * ξ i * ∑ m, (((dhatFactor j a m : ℚ) : ℝ) * (dhatSymbol i m b : ℝ)) =
      ξ i * η j * (2 * ((if i = j then 1 else 0) * (if a = b then 1 else 0))) := by
    intro i j
    rw [← h2 i j]; ring
  simp only [← Finset.sum_add_distrib, h3]
  have h4 : ∀ i : Fin 7, ∑ j, ξ i * η j * (2 * ((if i = j then (1:ℝ) else 0) * (if a = b then 1 else 0))) =
      ξ i * η i * (2 * (if a = b then 1 else 0)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  simp only [h4]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end Existence
end EinsteinSmallDiameter
