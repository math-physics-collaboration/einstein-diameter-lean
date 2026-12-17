import EinsteinSmallDiameter.G2.StandardCoeff
import Mathlib.Algebra.BigOperators.Fin

/-!
# Contraction identities for the standard G₂ coefficient arrays

The classical identities for `φ = phiC`, `ψ = psiC` (for
their consequences see `StandardIdentities.lean`), proved in the convention
(`φ₀ = -e⁰¹⁶ - e⁰²⁴ + e⁰³⁵ + e¹²³ + e¹⁴⁵ + e³⁴⁶ + e²⁵⁶`, `ψ₀ = ∗φ₀` for the orientation
`vol = -e⁰¹²³⁴⁵⁶`).  In this convention

* `∑ₗ φᵢⱼₗ φₐᵦₗ = δᵢₐδⱼᵦ - δᵢᵦδⱼₐ + ψᵢⱼₐᵦ` (sign `+`),
* `∑ₖₗ ψᵢⱼₖₗ ψₐᵦₖₗ = 4(δᵢₐδⱼᵦ - δᵢᵦδⱼₐ) + 2 ψᵢⱼₐᵦ` (sign `+`),
* `∑ₖₗ φᵢₖₗ ψⱼₐₖₗ = 4 φᵢⱼₐ` (sign `+`).

(With the other sign choices the statements are false; the opposite orientation would flip all
three signs.)  To keep the kernel computation cheap, the finite sums are first computed with the
plain seven-term sum `sum7` (kernel evaluation of `Finset.sum` over `Fin 7` is very expensive),
then transferred to `∑` by `Fin.sum_univ_seven`; the five-index identity is split into one lemma
per value of `i`, and Hodge duality is checked on increasing multi-indices only.
-/

namespace EinsteinSmallDiameter
namespace G2

/-- Plain seven-term sum `f 0 + ⋯ + f 6`, equal to `∑ i, f i` (`sum7_eq`); used because the
kernel evaluates it cheaply. -/
def sum7 (f : Fin 7 → ℤ) : ℤ := f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6

/-- `∑ i, f i = sum7 f`. -/
theorem sum7_eq (f : Fin 7 → ℤ) : ∑ i, f i = sum7 f := Fin.sum_univ_seven f

theorem aux_c1 : ∀ i j : Fin 7, sum7 (fun k => sum7 fun l => phiC i k l * phiC j k l) = 6 * dl i j := by
  decide +kernel

theorem aux_c2 : ∀ i j a b : Fin 7, sum7 (fun l => phiC i j l * phiC a b l) =
    dl i a * dl j b - dl i b * dl j a + psiC i j a b := by decide +kernel

theorem aux_c4 : ∀ i j a b : Fin 7, sum7 (fun k => sum7 fun l => psiC i j k l * psiC a b k l) =
    4 * (dl i a * dl j b - dl i b * dl j a) + 2 * psiC i j a b := by decide +kernel

theorem aux_c5 : ∀ i a : Fin 7, sum7 (fun j => sum7 fun k => sum7 fun l =>
    psiC i j k l * psiC a j k l) = 24 * dl i a := by decide +kernel

theorem aux_c6 : ∀ i j a : Fin 7, sum7 (fun k => sum7 fun l => phiC i k l * psiC j a k l) =
    4 * phiC i j a := by decide +kernel

theorem aux_c3_0 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 0 j l * psiC l a b c) =
    dl 0 a * phiC j b c + dl 0 b * phiC j c a + dl 0 c * phiC j a b
      - dl j a * phiC 0 b c - dl j b * phiC 0 c a - dl j c * phiC 0 a b := by decide +kernel

theorem aux_c3_1 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 1 j l * psiC l a b c) =
    dl 1 a * phiC j b c + dl 1 b * phiC j c a + dl 1 c * phiC j a b
      - dl j a * phiC 1 b c - dl j b * phiC 1 c a - dl j c * phiC 1 a b := by decide +kernel

theorem aux_c3_2 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 2 j l * psiC l a b c) =
    dl 2 a * phiC j b c + dl 2 b * phiC j c a + dl 2 c * phiC j a b
      - dl j a * phiC 2 b c - dl j b * phiC 2 c a - dl j c * phiC 2 a b := by decide +kernel

theorem aux_c3_3 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 3 j l * psiC l a b c) =
    dl 3 a * phiC j b c + dl 3 b * phiC j c a + dl 3 c * phiC j a b
      - dl j a * phiC 3 b c - dl j b * phiC 3 c a - dl j c * phiC 3 a b := by decide +kernel

theorem aux_c3_4 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 4 j l * psiC l a b c) =
    dl 4 a * phiC j b c + dl 4 b * phiC j c a + dl 4 c * phiC j a b
      - dl j a * phiC 4 b c - dl j b * phiC 4 c a - dl j c * phiC 4 a b := by decide +kernel

theorem aux_c3_5 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 5 j l * psiC l a b c) =
    dl 5 a * phiC j b c + dl 5 b * phiC j c a + dl 5 c * phiC j a b
      - dl j a * phiC 5 b c - dl j b * phiC 5 c a - dl j c * phiC 5 a b := by decide +kernel

theorem aux_c3_6 : ∀ j a b c : Fin 7, sum7 (fun l => phiC 6 j l * psiC l a b c) =
    dl 6 a * phiC j b c + dl 6 b * phiC j c a + dl 6 c * phiC j a b
      - dl j a * phiC 6 b c - dl j b * phiC 6 c a - dl j c * phiC 6 a b := by decide +kernel

/-- Plain `Nat`-list sign product `∏_{p<q} sign(x_q - x_p)`: the sign of the permutation `x`
of distinct entries (sorting parity), and `0` if two entries coincide. -/
def sgnProd : List ℕ → ℤ
  | [] => 1
  | x :: xs => (xs.map fun y => Int.sign ((y : ℤ) - x)).prod * sgnProd xs

/-- The Levi-Civita symbol `ε_{abcijkl}` on `Fin 7`: the sign of the permutation
`(a b c i j k l)` of `(0,…,6)`, and `0` if two indices coincide. -/
def eps7 (a b c i j k l : Fin 7) : ℤ :=
  sgnProd [a.val, b.val, c.val, i.val, j.val, k.val, l.val]

example : eps7 0 1 2 3 4 5 6 = 1 := by decide
example : eps7 1 0 2 3 4 5 6 = -1 := by decide
example : eps7 1 1 2 3 4 5 6 = 0 := by decide

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **`ψ` is the Hodge dual of `φ`** for the orientation `vol = -e⁰¹²³⁴⁵⁶`, in index form:
for every permutation `(a b c i j k l)` of `(0,…,6)` with `a<b<c`, `i<j<k<l`,
`ψᵢⱼₖₗ = - sign(abcijkl) · φₐᵦ꜀`.  The general permutation case follows from the total
antisymmetry of both sides (`phiC_swap₀₁`, …); it is not restated. -/
theorem psiC_hodge : ∀ a b : Fin 7, a < b → ∀ c : Fin 7, b < c → ∀ i j : Fin 7, i < j →
    ∀ k : Fin 7, j < k → ∀ l : Fin 7, k < l → eps7 a b c i j k l ≠ 0 →
    psiC i j k l = - eps7 a b c i j k l * phiC a b c := by decide +kernel

/-- `∑ₖₗ φᵢₖₗ φⱼₖₗ = 6 δᵢⱼ`. -/
theorem phiC_contract_two (i j : Fin 7) : ∑ k, ∑ l, phiC i k l * phiC j k l = 6 * dl i j := by
  simp only [Fin.sum_univ_seven]; exact aux_c1 i j

/-- `∑ₗ φᵢⱼₗ φₐᵦₗ = δᵢₐδⱼᵦ - δᵢᵦδⱼₐ + ψᵢⱼₐᵦ` (the sign `+` was determined by `decide`). -/
theorem phiC_phiC (i j a b : Fin 7) : ∑ l, phiC i j l * phiC a b l =
    dl i a * dl j b - dl i b * dl j a + psiC i j a b := by
  simp only [Fin.sum_univ_seven]; exact aux_c2 i j a b

/-- `∑ₗ φᵢⱼₗ ψₗₐᵦ꜀ = δᵢₐ φⱼᵦ꜀ + δᵢᵦ φⱼ꜀ₐ + δᵢ꜀ φⱼₐᵦ - δⱼₐ φᵢᵦ꜀ - δⱼᵦ φᵢ꜀ₐ - δⱼ꜀ φᵢₐᵦ`. -/
theorem phiC_psiC (i j a b c : Fin 7) : ∑ l, phiC i j l * psiC l a b c =
    dl i a * phiC j b c + dl i b * phiC j c a + dl i c * phiC j a b
      - dl j a * phiC i b c - dl j b * phiC i c a - dl j c * phiC i a b := by
  simp only [Fin.sum_univ_seven]
  fin_cases i
  · exact aux_c3_0 j a b c
  · exact aux_c3_1 j a b c
  · exact aux_c3_2 j a b c
  · exact aux_c3_3 j a b c
  · exact aux_c3_4 j a b c
  · exact aux_c3_5 j a b c
  · exact aux_c3_6 j a b c

/-- `∑ₖₗ ψᵢⱼₖₗ ψₐᵦₖₗ = 4(δᵢₐδⱼᵦ - δᵢᵦδⱼₐ) + 2ψᵢⱼₐᵦ` (sign `+` by `decide`). -/
theorem psiC_psiC (i j a b : Fin 7) : ∑ k, ∑ l, psiC i j k l * psiC a b k l =
    4 * (dl i a * dl j b - dl i b * dl j a) + 2 * psiC i j a b := by
  simp only [Fin.sum_univ_seven]; exact aux_c4 i j a b

/-- `∑ⱼₖₗ ψᵢⱼₖₗ ψₐⱼₖₗ = 24 δᵢₐ`. -/
theorem psiC_contract_three (i a : Fin 7) : ∑ j, ∑ k, ∑ l, psiC i j k l * psiC a j k l = 24 * dl i a := by
  simp only [Fin.sum_univ_seven]; exact aux_c5 i a

/-- `∑ₖₗ φᵢₖₗ ψⱼₐₖₗ = 4 φᵢⱼₐ` (sign `+` by `decide`). -/
theorem phiC_psiC_two (i j a : Fin 7) : ∑ k, ∑ l, phiC i k l * psiC j a k l = 4 * phiC i j a := by
  simp only [Fin.sum_univ_seven]; exact aux_c6 i j a

end G2
end EinsteinSmallDiameter
