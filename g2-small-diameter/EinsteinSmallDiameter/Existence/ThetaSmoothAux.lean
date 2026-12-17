import EinsteinSmallDiameter.Existence.Pointwise
import EinsteinSmallDiameter.G2.StandardForm
import EinsteinSmallDiameter.G2.HodgeExpand

/-!
# Auxiliary facts for `ThetaSmooth.lean`: surjectivity of `a ↦ D_a φ₀`

* `surjTab`, `surjDen`, `surjTri`, `surjCheck`: for each of the 35 increasing triples `t` an
  integer matrix `surjTab t` with `D_{surjTab t} φ₀ = surjDen t · e^t` on increasing basis triples
  (found by exact rational elimination in a script; the 35 checks are
  `decide +kernel` over `343` cases each);
* `matMap`: the linear map of `ℝ⁷` with a given coordinate matrix;
* `alt3_eq_zero_of_increasing`: a 3-form vanishing on all increasing basis triples is zero;
* `phi0_deriv_coef`: coordinate formula for the three terms of `D_a φ₀` on a basis triple.
-/

open scoped RealInnerProductSpace
open EinsteinSmallDiameter G2 E7

namespace EinsteinSmallDiameter
namespace Existence

/-- Integer matrices (35 of them, one per increasing triple of indices) used to hit the
elementary 3-forms by `a ↦ D_a φ₀`. -/
def surjTab : Fin 35 → Fin 7 → Fin 7 → ℤ :=
  ![![![0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![(-2), 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, (-2), 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0]],
   ![![(-2), 0, 0, 0, 0, 0, 0], ![0, (-2), 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, (-2)]],
   ![![0, (-1), 0, 0, 0, 0, 0], ![2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![(-2), 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0], ![0, 0, (-2), 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, (-2), 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]],
   ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, (-1), 0], ![0, 0, (-1), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, (-2), 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![2, 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 0, 0, 0, 0], ![0, 0, (-1), 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, (-1)]],
   ![![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![(-1), 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, (-1)]],
   ![![0, (-1), 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, (-2), 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![(-1), 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0], ![0, 0, (-1), 0, 0, 0, 0], ![0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, (-1)]],
   ![![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 1, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, (-1), 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 0, (-1)], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![(-1), 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, (-1), 0, 0, 0], ![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 2]],
   ![![0, 0, 0, 0, (-1), 0, 0], ![0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0]],
   ![![(-1), 0, 0, 0, 0, 0, 0], ![0, (-1), 0, 0, 0, 0, 0], ![0, 0, (-1), 0, 0, 0, 0], ![0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 0, 0, 0, 0, 2]],
   ![![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]],
   ![![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, (-1), 0], ![0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]]]

/-- The integers `n_t` with `D_{surjTab t} φ₀ = n_t e^t` on increasing triples. -/
def surjDen : Fin 35 → ℤ := ![2, 2, 2, 2, 6, 2, 6, 2, 2, 2, 6, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 6, 2, 2, 2, 2, 2, 2, 2, 6, 2, 6, 2, 2]

/-- The 35 increasing triples of indices, in lexicographic order. -/
def surjTri : Fin 35 → Fin 7 × Fin 7 × Fin 7 :=
  ![(0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5), (0, 1, 6), (0, 2, 3), (0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 3, 4), (0, 3, 5), (0, 3, 6), (0, 4, 5), (0, 4, 6), (0, 5, 6), (1, 2, 3), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 3, 4), (1, 3, 5), (1, 3, 6), (1, 4, 5), (1, 4, 6), (1, 5, 6), (2, 3, 4), (2, 3, 5), (2, 3, 6), (2, 4, 5), (2, 4, 6), (2, 5, 6), (3, 4, 5), (3, 4, 6), (3, 5, 6), (4, 5, 6)]


/-- The coefficient `D_M φ₀ (e_i, e_j, e_k)` for the matrix `M` (entry `M m n` = `m`-th coordinate
of `M e_n`), with the table `phiC`. -/
def Dz (M : Fin 7 → Fin 7 → ℤ) (i j k : Fin 7) : ℤ :=
  ∑ m, (M m i * phiC m j k + M m j * phiC i m k + M m k * phiC i j m)

/-- Check for triple number `0` (generated; checks `0`-`34` have the same form). -/
theorem surjCheck0 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 0) i j k = if surjTri 0 = (i, j, k) then surjDen 0 else 0 := by decide +kernel
/-- Check for triple number `1`. -/
theorem surjCheck1 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 1) i j k = if surjTri 1 = (i, j, k) then surjDen 1 else 0 := by decide +kernel
/-- Check for triple number `2`. -/
theorem surjCheck2 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 2) i j k = if surjTri 2 = (i, j, k) then surjDen 2 else 0 := by decide +kernel
/-- Check for triple number `3`. -/
theorem surjCheck3 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 3) i j k = if surjTri 3 = (i, j, k) then surjDen 3 else 0 := by decide +kernel
/-- Check for triple number `4`. -/
theorem surjCheck4 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 4) i j k = if surjTri 4 = (i, j, k) then surjDen 4 else 0 := by decide +kernel
/-- Check for triple number `5`. -/
theorem surjCheck5 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 5) i j k = if surjTri 5 = (i, j, k) then surjDen 5 else 0 := by decide +kernel
/-- Check for triple number `6`. -/
theorem surjCheck6 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 6) i j k = if surjTri 6 = (i, j, k) then surjDen 6 else 0 := by decide +kernel
/-- Check for triple number `7`. -/
theorem surjCheck7 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 7) i j k = if surjTri 7 = (i, j, k) then surjDen 7 else 0 := by decide +kernel
/-- Check for triple number `8`. -/
theorem surjCheck8 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 8) i j k = if surjTri 8 = (i, j, k) then surjDen 8 else 0 := by decide +kernel
/-- Check for triple number `9`. -/
theorem surjCheck9 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 9) i j k = if surjTri 9 = (i, j, k) then surjDen 9 else 0 := by decide +kernel
/-- Check for triple number `10`. -/
theorem surjCheck10 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 10) i j k = if surjTri 10 = (i, j, k) then surjDen 10 else 0 := by decide +kernel
/-- Check for triple number `11`. -/
theorem surjCheck11 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 11) i j k = if surjTri 11 = (i, j, k) then surjDen 11 else 0 := by decide +kernel
/-- Check for triple number `12`. -/
theorem surjCheck12 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 12) i j k = if surjTri 12 = (i, j, k) then surjDen 12 else 0 := by decide +kernel
/-- Check for triple number `13`. -/
theorem surjCheck13 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 13) i j k = if surjTri 13 = (i, j, k) then surjDen 13 else 0 := by decide +kernel
/-- Check for triple number `14`. -/
theorem surjCheck14 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 14) i j k = if surjTri 14 = (i, j, k) then surjDen 14 else 0 := by decide +kernel
/-- Check for triple number `15`. -/
theorem surjCheck15 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 15) i j k = if surjTri 15 = (i, j, k) then surjDen 15 else 0 := by decide +kernel
/-- Check for triple number `16`. -/
theorem surjCheck16 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 16) i j k = if surjTri 16 = (i, j, k) then surjDen 16 else 0 := by decide +kernel
/-- Check for triple number `17`. -/
theorem surjCheck17 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 17) i j k = if surjTri 17 = (i, j, k) then surjDen 17 else 0 := by decide +kernel
/-- Check for triple number `18`. -/
theorem surjCheck18 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 18) i j k = if surjTri 18 = (i, j, k) then surjDen 18 else 0 := by decide +kernel
/-- Check for triple number `19`. -/
theorem surjCheck19 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 19) i j k = if surjTri 19 = (i, j, k) then surjDen 19 else 0 := by decide +kernel
/-- Check for triple number `20`. -/
theorem surjCheck20 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 20) i j k = if surjTri 20 = (i, j, k) then surjDen 20 else 0 := by decide +kernel
/-- Check for triple number `21`. -/
theorem surjCheck21 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 21) i j k = if surjTri 21 = (i, j, k) then surjDen 21 else 0 := by decide +kernel
/-- Check for triple number `22`. -/
theorem surjCheck22 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 22) i j k = if surjTri 22 = (i, j, k) then surjDen 22 else 0 := by decide +kernel
/-- Check for triple number `23`. -/
theorem surjCheck23 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 23) i j k = if surjTri 23 = (i, j, k) then surjDen 23 else 0 := by decide +kernel
/-- Check for triple number `24`. -/
theorem surjCheck24 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 24) i j k = if surjTri 24 = (i, j, k) then surjDen 24 else 0 := by decide +kernel
/-- Check for triple number `25`. -/
theorem surjCheck25 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 25) i j k = if surjTri 25 = (i, j, k) then surjDen 25 else 0 := by decide +kernel
/-- Check for triple number `26`. -/
theorem surjCheck26 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 26) i j k = if surjTri 26 = (i, j, k) then surjDen 26 else 0 := by decide +kernel
/-- Check for triple number `27`. -/
theorem surjCheck27 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 27) i j k = if surjTri 27 = (i, j, k) then surjDen 27 else 0 := by decide +kernel
/-- Check for triple number `28`. -/
theorem surjCheck28 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 28) i j k = if surjTri 28 = (i, j, k) then surjDen 28 else 0 := by decide +kernel
/-- Check for triple number `29`. -/
theorem surjCheck29 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 29) i j k = if surjTri 29 = (i, j, k) then surjDen 29 else 0 := by decide +kernel
/-- Check for triple number `30`. -/
theorem surjCheck30 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 30) i j k = if surjTri 30 = (i, j, k) then surjDen 30 else 0 := by decide +kernel
/-- Check for triple number `31`. -/
theorem surjCheck31 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 31) i j k = if surjTri 31 = (i, j, k) then surjDen 31 else 0 := by decide +kernel
/-- Check for triple number `32`. -/
theorem surjCheck32 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 32) i j k = if surjTri 32 = (i, j, k) then surjDen 32 else 0 := by decide +kernel
/-- Check for triple number `33`. -/
theorem surjCheck33 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 33) i j k = if surjTri 33 = (i, j, k) then surjDen 33 else 0 := by decide +kernel
/-- Check for triple number `34`. -/
theorem surjCheck34 : ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab 34) i j k = if surjTri 34 = (i, j, k) then surjDen 34 else 0 := by decide +kernel

/-- For every `t` and increasing `(i,j,k)`: `D_{surjTab t} φ₀(eᵢ,eⱼ,eₖ) = surjDen t` if `(i,j,k)` is
the `t`-th triple and `0` otherwise. -/
theorem surjCheck : ∀ t : Fin 35, ∀ i j k : Fin 7, i < j → j < k →
    Dz (surjTab t) i j k = if surjTri t = (i, j, k) then surjDen t else 0 := by
  intro t
  fin_cases t
  · exact surjCheck0
  · exact surjCheck1
  · exact surjCheck2
  · exact surjCheck3
  · exact surjCheck4
  · exact surjCheck5
  · exact surjCheck6
  · exact surjCheck7
  · exact surjCheck8
  · exact surjCheck9
  · exact surjCheck10
  · exact surjCheck11
  · exact surjCheck12
  · exact surjCheck13
  · exact surjCheck14
  · exact surjCheck15
  · exact surjCheck16
  · exact surjCheck17
  · exact surjCheck18
  · exact surjCheck19
  · exact surjCheck20
  · exact surjCheck21
  · exact surjCheck22
  · exact surjCheck23
  · exact surjCheck24
  · exact surjCheck25
  · exact surjCheck26
  · exact surjCheck27
  · exact surjCheck28
  · exact surjCheck29
  · exact surjCheck30
  · exact surjCheck31
  · exact surjCheck32
  · exact surjCheck33
  · exact surjCheck34

/-- The linear map of `ℝ⁷` whose `m`-th coordinate is `u ↦ ∑ₙ M m n uⁿ`. -/
noncomputable def matMap (M : Fin 7 → Fin 7 → ℝ) : E7 →L[ℝ] E7 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => E7.ofFun (fun m => ∑ n, M m n * coord n u)
      map_add' := fun u v => by
        ext m; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        ext m; simp [Finset.mul_sum]; exact Finset.sum_congr rfl (fun n _ => by ring) }

/-- Coordinates of `matMap M u`. -/
theorem coord_matMap (M : Fin 7 → Fin 7 → ℝ) (m : Fin 7) (u : E7) :
    coord m (matMap M u) = ∑ n, M m n * coord n u := rfl

/-- `matMap M eᵢ` has coordinates `M m i`. -/
theorem coord_matMap_e (M : Fin 7 → Fin 7 → ℝ) (m i : Fin 7) :
    coord m (matMap M (e i)) = M m i := by
  rw [coord_matMap]; simp

/-- `φ₀(u, eⱼ, eₖ) = ∑ₘ phiC m j k uᵐ`. -/
theorem phi0_e1 (u : E7) (j k : Fin 7) :
    phi0 ![u, e j, e k] = ∑ m, (phiC m j k : ℝ) * coord m u := by
  rw [phi0_apply]; simp

/-- `φ₀(eᵢ, u, eₖ) = ∑ₘ phiC i m k uᵐ`. -/
theorem phi0_e2 (u : E7) (i k : Fin 7) :
    phi0 ![e i, u, e k] = ∑ m, (phiC i m k : ℝ) * coord m u := by
  rw [phi0_apply]; simp

/-- `φ₀(eᵢ, eⱼ, u) = ∑ₘ phiC i j m uᵐ`. -/
theorem phi0_e3 (u : E7) (i j : Fin 7) :
    phi0 ![e i, e j, u] = ∑ m, (phiC i j m : ℝ) * coord m u := by
  rw [phi0_apply]; simp

/-- A function of three indices that is antisymmetric under the two adjacent swaps and vanishes
on increasing triples vanishes. -/
theorem fun3_eq_zero (F : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (s01 : ∀ i j k, F i j k = - F j i k) (s12 : ∀ i j k, F i j k = - F i k j)
    (hinc : ∀ i j k, i < j → j < k → F i j k = 0) (i j k : Fin 7) : F i j k = 0 := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · rcases lt_trichotomy j k with h2 | h2 | h2
    · exact hinc _ _ _ h1 h2
    · subst h2; have := s12 i j j; linarith
    · rcases lt_trichotomy i k with h3 | h3 | h3
      · have := s12 i j k; have := hinc i k j h3 h2; linarith
      · subst h3; have := s01 i j i; have := s12 j i i; linarith
      · have := s12 i j k; have := s01 i k j; have := hinc k i j h3 h1; linarith
  · subst h1; have := s01 i i k; linarith
  · rcases lt_trichotomy j k with h2 | h2 | h2
    · rcases lt_trichotomy i k with h3 | h3 | h3
      · have := s01 i j k; have := hinc j i k h1 h3; linarith
      · subst h3; have := s12 j i i; have := s01 i j i; linarith
      · have := s01 i j k; have := s12 j i k; have := hinc j k i h2 h3; linarith
    · subst h2; have := s12 i j j; linarith
    · have := s12 i j k; have := s01 i k j; have := s12 k i j; have := hinc k j i h2 h1; linarith

/-- A 3-form on `ℝ⁷` vanishing on all increasing basis triples `(eᵢ,eⱼ,eₖ)`, `i<j<k`, is zero. -/
theorem alt3_eq_zero_of_increasing (b : Alt 3)
    (h : ∀ i j k : Fin 7, i < j → j < k → b ![e i, e j, e k] = 0) : b = 0 := by
  have swap : ∀ (i j k : Fin 7) (σ : Equiv.Perm (Fin 3)),
      b ((![e i, e j, e k] : Fin 3 → E7) ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * b ![e i, e j, e k] := by
    intro i j k σ
    have := b.toAlternatingMap.map_perm ![e i, e j, e k] σ
    simpa [Units.smul_def] using this
  set F : Fin 7 → Fin 7 → Fin 7 → ℝ := fun i j k => b ![e i, e j, e k] with hF
  have s01 : ∀ i j k, F i j k = - F j i k := by
    intro i j k
    have := swap j i k (Equiv.swap 0 1)
    have e : ((![e j, e i, e k] : Fin 3 → E7) ∘ (Equiv.swap (0 : Fin 3) 1)) = ![e i, e j, e k] := by
      funext x; fin_cases x <;> simp [Equiv.swap_apply_def]
    rw [e] at this
    simp only [hF]; rw [this]; simp
  have s12 : ∀ i j k, F i j k = - F i k j := by
    intro i j k
    have := swap i k j (Equiv.swap 1 2)
    have e : ((![e i, e k, e j] : Fin 3 → E7) ∘ (Equiv.swap (1 : Fin 3) 2)) = ![e i, e j, e k] := by
      funext x; fin_cases x <;> simp [Equiv.swap_apply_def]
    rw [e] at this
    simp only [hF]; rw [this]; simp
  ext v
  rw [multilinear_expand b v]
  show _ = (0 : ℝ)
  refine Finset.sum_eq_zero (fun a _ => ?_)
  have : ecoef b a = F (a 0) (a 1) (a 2) := by
    unfold ecoef; simp only [hF]; congr 1; funext x; fin_cases x <;> rfl
  rw [this, fun3_eq_zero F s01 s12 h]; simp

end Existence
end EinsteinSmallDiameter
