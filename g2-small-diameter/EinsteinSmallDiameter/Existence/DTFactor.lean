import EinsteinSmallDiameter.Existence.DTSymbolData
import EinsteinSmallDiameter.Existence.DTFactorData
import EinsteinSmallDiameter.Existence.DTFactorAux5
import EinsteinSmallDiameter.G2.StandardCoeffIdentities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Dirac factorisation of the symbol of `𝒟_𝖳` (Route A)

With `Aⱼ = dTSym6 j / 6` (symbol of `𝒟_𝖳` at `φ₀`, `DTSymbolData.lean`) and
`Kⱼ = -dTFac2 j / 2` (`DTFactorData.lean`; the sign turns `-2δ` into `+2δ`):

  `Kᵢ Aⱼ + Kⱼ Aᵢ = 2 δᵢⱼ Id₃₅`,  equivalently  `K(k) A(k) = |k|² Id₃₅`.

So the constant-coefficient operator `𝒦 = ∑ Kᵢ∂ᵢ` satisfies `𝒦 ∘ 𝒟_{𝖳,0} = (∑ ∂ᵢ²) Id`.

Lemma: `dT_anticomm_int` (finite integer computation). Proved: `dT_dirac_factor`,
`clifford_covector`, `dT_dirac_factor_covector`.
-/

namespace EinsteinSmallDiameter
namespace Existence

open G2

/-- Kronecker delta on `Fin 35`. -/
def dl35 (a b : Fin 35) : ℤ := if a = b then 1 else 0

/-- **Lemma (finite exact computation).** `(2Kᵢ)(6Aⱼ) + (2Kⱼ)(6Aᵢ) = -24 δᵢⱼ Id₃₅` for the integer
tables (all `7·7·35·35` entries).

Proof: the rows of `dTFac2` are replaced by sparse lists (`DTFactorAux1.lean`, `k_all`), `spk_sum`
reduces the 63-term sum to the nonzero entries, and `ac_all` (`DTFactorAux2..5.lean`, generated per
`(i, a, j)` by a script) checks them by `decide +kernel`. -/
theorem dT_anticomm_int (i j : Fin 7) (a b : Fin 35) :
    ∑ m : Fin 63, (dTFac2 i a m * dTSym6 j m b + dTFac2 j a m * dTSym6 i m b) =
      -24 * (dl i j * dl35 a b) := by
  rw [Finset.sum_add_distrib]
  simp only [k_all, spk_sum]
  exact ac_all i j a b

/-- The symbol `Aⱼ` of `𝒟_{𝖳,0}` over `ℚ`. -/
def dTSymbol (j : Fin 7) (m : Fin 63) (n : Fin 35) : ℚ := (dTSym6 j m n : ℚ) / 6

/-- The left factor `Kⱼ` over `ℚ` (sign chosen so that the anticommutator is `+2δ`). -/
def dTFactor (j : Fin 7) (a : Fin 35) (m : Fin 63) : ℚ := -(dTFac2 j a m : ℚ) / 2

/-- **Dirac factorisation of `𝒟_𝖳`**: `Kᵢ Aⱼ + Kⱼ Aᵢ = 2 δᵢⱼ Id₃₅`. -/
theorem dT_dirac_factor (i j : Fin 7) (a b : Fin 35) :
    ∑ m, (dTFactor i a m * dTSymbol j m b + dTFactor j a m * dTSymbol i m b) =
      2 * ((dl i j : ℚ) * (dl35 a b : ℚ)) := by
  have h := dT_anticomm_int i j a b
  have h' : ((∑ m : Fin 63, (dTFac2 i a m * dTSym6 j m b + dTFac2 j a m * dTSym6 i m b) : ℤ) : ℚ)
      = ((-24 * (dl i j * dl35 a b) : ℤ) : ℚ) := by rw [h]
  push_cast at h'
  simp only [dTFactor, dTSymbol]
  calc ∑ m, (-(dTFac2 i a m : ℚ) / 2 * ((dTSym6 j m b : ℚ) / 6)
          + -(dTFac2 j a m : ℚ) / 2 * ((dTSym6 i m b : ℚ) / 6))
      = (-1 / 12) * ∑ m, ((dTFac2 i a m : ℚ) * (dTSym6 j m b : ℚ)
          + (dTFac2 j a m : ℚ) * (dTSym6 i m b : ℚ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ = 2 * ((dl i j : ℚ) * (dl35 a b : ℚ)) := by rw [h']; ring

/-- Clifford-type polarisation: if `P i j + P j i = 2 δᵢⱼ c` then
`∑ᵢⱼ kᵢ kⱼ P i j = |k|² c`. -/
theorem clifford_covector (P : Fin 7 → Fin 7 → ℚ) (c : ℚ)
    (hP : ∀ i j, P i j + P j i = 2 * ((dl i j : ℚ) * c)) (k : Fin 7 → ℚ) :
    ∑ i, ∑ j, k i * k j * P i j = (∑ i, k i ^ 2) * c := by
  have swap : ∑ i, ∑ j, k i * k j * P i j = ∑ i, ∑ j, k i * k j * P j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have two : 2 * ∑ i, ∑ j, k i * k j * P i j
      = ∑ i, ∑ j, k i * k j * (2 * ((dl i j : ℚ) * c)) := by
    conv_lhs => rw [two_mul]; arg 2; rw [swap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hP i j]; ring
  have diag : ∀ i, ∑ j, k i * k j * (2 * ((dl i j : ℚ) * c)) = 2 * (k i ^ 2 * c) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [dl]; ring
    · intro j _ hj; simp [dl, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  have : 2 * ∑ i, ∑ j, k i * k j * P i j = 2 * ((∑ i, k i ^ 2) * c) := by
    rw [two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => diag i
  exact mul_left_cancel₀ two_ne_zero this

/-- The symbol of `𝒟_{𝖳,0}` at a covector `k`. -/
def dTSymbolAt (k : Fin 7 → ℚ) (m : Fin 63) (n : Fin 35) : ℚ := ∑ j, k j * dTSymbol j m n

/-- The left factor at a covector `k`. -/
def dTFactorAt (k : Fin 7 → ℚ) (a : Fin 35) (m : Fin 63) : ℚ := ∑ i, k i * dTFactor i a m

/-- **Covector form:** `K(k) A(k) = |k|² Id₃₅`; in particular the symbol of `𝒟_𝖳` is
injective for `k ≠ 0` (the injective ellipticity of the symbol lemma for the gauge). -/
theorem dT_dirac_factor_covector (k : Fin 7 → ℚ) (a b : Fin 35) :
    ∑ m, dTFactorAt k a m * dTSymbolAt k m b = (∑ i, k i ^ 2) * (dl35 a b : ℚ) := by
  set P : Fin 7 → Fin 7 → ℚ := fun i j => ∑ m, dTFactor i a m * dTSymbol j m b with hP
  have expand : ∑ m, dTFactorAt k a m * dTSymbolAt k m b = ∑ i, ∑ j, k i * k j * P i j := by
    simp only [dTFactorAt, dTSymbolAt, hP, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [expand]
  refine clifford_covector P _ (fun i j => ?_) k
  rw [hP, ← dT_dirac_factor i j a b, ← Finset.sum_add_distrib]

end Existence
end EinsteinSmallDiameter
