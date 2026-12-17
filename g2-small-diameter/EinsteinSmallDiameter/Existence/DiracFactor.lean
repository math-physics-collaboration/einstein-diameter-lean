import EinsteinSmallDiameter.G2.StandardCoeffIdentities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-!
# Dirac-type factorisation of the symbol of the multiplier operator `𝔻̂`

The Dirac lemma, (i), for the operator
`𝔻̂_φ(V,u) = (𝔻_φ(V,u), d^*V^♭)` with `𝔻_φ(V,u)(Z) vol = (ι_Zψ) ∧ d(ι_Vψ + uφ)`.

At the standard form `φ₀` (convention of `EinsteinSmallDiameter/G2/StandardCoeff.lean`) the
operator has constant coefficients, `𝔻̂ = ∑ⱼ Aⱼ ∂ⱼ`, acting on the 8 unknowns `(V₀,…,V₆,u)`
(index `7 : Fin 8` is `u`), with values in `(𝔻(V,u)(e₀),…,𝔻(V,u)(e₆), d^*V)`:

  `Aⱼ = [[2 φ(a,j,b), -4 δ_{aj}], [-δ_{jb}, 0]]`,

i.e. the symbol at a covector `k` is `(V,u) ↦ (2 k×V - 4uk, -k·V)` with
`⟨Z, k×V⟩ = φ₀(Z,k,V)` (the sign of the last row comes from
`d^*V = -div V`).  This matrix was computed from the definition of `𝔻̂` with exact rational
arithmetic;
in this file `dhatSymbol` is taken as the definition.

Main result (`dhat_dirac_factor`): with

  `Kⱼ = [[-φ(a,j,b)/2, -δ_{aj}], [-δ_{jb}/4, 0]]`,

`Kᵢ Aⱼ + Kⱼ Aᵢ = 2 δᵢⱼ Id₈` for all `i, j`.  Equivalently (`dhat_dirac_factor_covector`)
`K(k) A(k) = |k|² Id₈` for every covector `k`, where `K(k) = ∑ kᵢ Kᵢ`, `A(k) = ∑ kⱼ Aⱼ`:
the first-order operator `𝒦 = ∑ Kᵢ ∂ᵢ` satisfies `𝒦 ∘ 𝔻̂₀ = (∑ ∂ᵢ²) · Id` ("Dirac type").

Proof method: everything is first proved for the
integer matrix `4Kⱼ` with the plain eight-term sum `sum8`, one lemma per outer index `i`
(`7·8·8 = 448` cases each, by `decide +kernel` on lookup tables), then transferred to `ℚ`.
-/

namespace EinsteinSmallDiameter
namespace Existence

open G2

/-- Kronecker delta on `Fin 8`, as an integer. -/
def dl8 (a b : Fin 8) : ℤ := if a = b then 1 else 0

/-- The coefficient matrix `Aⱼ` of `∂ⱼ` in `𝔻̂_{φ₀}`, on the unknowns
`(V₀,…,V₆,u)` (index `7` is `u`) with values `(𝔻(V,u)(e₀),…,𝔻(V,u)(e₆), d^*V)`:
`Aⱼ[a][b] = 2 φ₀(a,j,b)`, `Aⱼ[a][7] = -4 δ_{aj}`, `Aⱼ[7][b] = -δ_{jb}`, `Aⱼ[7][7] = 0`
(`a, b < 7`). -/
def dhatSymbol (j : Fin 7) (m n : Fin 8) : ℤ :=
  if hm : m.val < 7 then
    if hn : n.val < 7 then 2 * phiC ⟨m.val, hm⟩ j ⟨n.val, hn⟩
    else (if m.val = j.val then -4 else 0)
  else
    if n.val < 7 then (if n.val = j.val then -1 else 0) else 0

/-- Four times the left factor: `4Kⱼ = [[-2 φ₀(a,j,b), -4 δ_{aj}], [-δ_{jb}, 0]]`. -/
def dhatFactor4 (j : Fin 7) (m n : Fin 8) : ℤ :=
  if hm : m.val < 7 then
    if hn : n.val < 7 then -2 * phiC ⟨m.val, hm⟩ j ⟨n.val, hn⟩
    else (if m.val = j.val then -4 else 0)
  else
    if n.val < 7 then (if n.val = j.val then -1 else 0) else 0

/-- The left factor `Kⱼ = (4Kⱼ)/4 = [[-φ₀(a,j,b)/2, -δ_{aj}], [-δ_{jb}/4, 0]]` over `ℚ`. -/
def dhatFactor (j : Fin 7) (m n : Fin 8) : ℚ := (dhatFactor4 j m n : ℚ) / 4

/-- Plain eight-term sum, equal to `∑ m : Fin 8, f m` (`sum8_eq`); cheap for the kernel. -/
def sum8 (f : Fin 8 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

/-- `∑ m, f m = sum8 f`. -/
theorem sum8_eq (f : Fin 8 → ℤ) : ∑ m, f m = sum8 f := Fin.sum_univ_eight f

/-- The anticommutator `∑ₘ (4Kᵢ)[a][m] Aⱼ[m][b] + (4Kⱼ)[a][m] Aᵢ[m][b]` with a plain sum. -/
def anticomm4 (i j : Fin 7) (a b : Fin 8) : ℤ :=
  sum8 fun m => dhatFactor4 i a m * dhatSymbol j m b + dhatFactor4 j a m * dhatSymbol i m b

theorem anticomm4_0 : ∀ j a b, anticomm4 0 j a b = 8 * (dl 0 j * dl8 a b) := by decide +kernel
theorem anticomm4_1 : ∀ j a b, anticomm4 1 j a b = 8 * (dl 1 j * dl8 a b) := by decide +kernel
theorem anticomm4_2 : ∀ j a b, anticomm4 2 j a b = 8 * (dl 2 j * dl8 a b) := by decide +kernel
theorem anticomm4_3 : ∀ j a b, anticomm4 3 j a b = 8 * (dl 3 j * dl8 a b) := by decide +kernel
theorem anticomm4_4 : ∀ j a b, anticomm4 4 j a b = 8 * (dl 4 j * dl8 a b) := by decide +kernel
theorem anticomm4_5 : ∀ j a b, anticomm4 5 j a b = 8 * (dl 5 j * dl8 a b) := by decide +kernel
theorem anticomm4_6 : ∀ j a b, anticomm4 6 j a b = 8 * (dl 6 j * dl8 a b) := by decide +kernel

/-- Integer form of the factorisation: `(4Kᵢ)Aⱼ + (4Kⱼ)Aᵢ = 8 δᵢⱼ Id₈`. -/
theorem anticomm4_eq (i j : Fin 7) (a b : Fin 8) :
    anticomm4 i j a b = 8 * (dl i j * dl8 a b) := by
  fin_cases i
  · exact anticomm4_0 j a b
  · exact anticomm4_1 j a b
  · exact anticomm4_2 j a b
  · exact anticomm4_3 j a b
  · exact anticomm4_4 j a b
  · exact anticomm4_5 j a b
  · exact anticomm4_6 j a b

/-- **Dirac factorisation of the symbol of `𝔻̂`** (the Dirac lemma, (i)):
`Kᵢ Aⱼ + Kⱼ Aᵢ = 2 δᵢⱼ Id₈` for the constant matrices `Kⱼ = dhatFactor j` and the symbol
`Aⱼ = dhatSymbol j` of `𝔻̂_{φ₀}`. -/
theorem dhat_dirac_factor (i j : Fin 7) (a b : Fin 8) :
    ∑ m, (dhatFactor i a m * dhatSymbol j m b + dhatFactor j a m * dhatSymbol i m b)
      = 2 * ((dl i j : ℚ) * (dl8 a b : ℚ)) := by
  have h := anticomm4_eq i j a b
  rw [anticomm4, ← sum8_eq] at h
  have h' : ((∑ m, (dhatFactor4 i a m * dhatSymbol j m b + dhatFactor4 j a m * dhatSymbol i m b) : ℤ) : ℚ)
      = ((8 * (dl i j * dl8 a b) : ℤ) : ℚ) := by rw [h]
  push_cast at h'
  simp only [dhatFactor]
  calc ∑ m, ((dhatFactor4 i a m : ℚ) / 4 * (dhatSymbol j m b : ℚ)
          + (dhatFactor4 j a m : ℚ) / 4 * (dhatSymbol i m b : ℚ))
      = (1 / 4) * ∑ m, ((dhatFactor4 i a m : ℚ) * (dhatSymbol j m b : ℚ)
          + (dhatFactor4 j a m : ℚ) * (dhatSymbol i m b : ℚ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    _ = 2 * ((dl i j : ℚ) * (dl8 a b : ℚ)) := by rw [h']; ring

/-- The symbol of `𝔻̂_{φ₀}` at a covector `k`: `A(k) = ∑ⱼ kⱼ Aⱼ`. -/
def dhatSymbolAt (k : Fin 7 → ℚ) (m n : Fin 8) : ℚ := ∑ j, k j * (dhatSymbol j m n : ℚ)

/-- The left factor at a covector `k`: `K(k) = ∑ᵢ kᵢ Kᵢ`. -/
def dhatFactorAt (k : Fin 7 → ℚ) (m n : Fin 8) : ℚ := ∑ i, k i * dhatFactor i m n

/-- **Covector form**: `K(k) A(k) = |k|² Id₈` for every `k ∈ ℚ⁷`, i.e. the constant-coefficient
first-order operator `𝒦 = ∑ Kᵢ ∂ᵢ` satisfies `𝒦 ∘ 𝔻̂_{φ₀} = (∑ ∂ᵢ²)·Id` (the Dirac lemma, (i),
strengthened from invertibility of the symbol to a Clifford-type factorisation). -/
theorem dhat_dirac_factor_covector (k : Fin 7 → ℚ) (a b : Fin 8) :
    ∑ m, dhatFactorAt k a m * dhatSymbolAt k m b = (∑ i, k i ^ 2) * (dl8 a b : ℚ) := by
  -- P i j = ∑ m, Kᵢ[a][m] Aⱼ[m][b]
  set P : Fin 7 → Fin 7 → ℚ := fun i j => ∑ m, dhatFactor i a m * (dhatSymbol j m b : ℚ) with hP
  have expand : ∑ m, dhatFactorAt k a m * dhatSymbolAt k m b
      = ∑ i, ∑ j, k i * k j * P i j := by
    simp only [dhatFactorAt, dhatSymbolAt, hP, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  have swap : ∑ i, ∑ j, k i * k j * P i j = ∑ i, ∑ j, k i * k j * P j i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have sym : ∀ i j, P i j + P j i = 2 * ((dl i j : ℚ) * (dl8 a b : ℚ)) := by
    intro i j
    rw [hP, ← dhat_dirac_factor i j a b, ← Finset.sum_add_distrib]
  have two : 2 * ∑ i, ∑ j, k i * k j * P i j
      = ∑ i, ∑ j, k i * k j * (2 * ((dl i j : ℚ) * (dl8 a b : ℚ))) := by
    conv_lhs => rw [two_mul]; arg 2; rw [swap]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sym i j]; ring
  have diag : ∀ i, ∑ j, k i * k j * (2 * ((dl i j : ℚ) * (dl8 a b : ℚ)))
      = 2 * (k i ^ 2 * (dl8 a b : ℚ)) := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp [dl]; ring
    · intro j _ hj; simp [dl, Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [expand]
  have : 2 * ∑ i, ∑ j, k i * k j * P i j = 2 * ((∑ i, k i ^ 2) * (dl8 a b : ℚ)) := by
    rw [two, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => diag i
  exact mul_left_cancel₀ two_ne_zero this

end Existence
end EinsteinSmallDiameter
