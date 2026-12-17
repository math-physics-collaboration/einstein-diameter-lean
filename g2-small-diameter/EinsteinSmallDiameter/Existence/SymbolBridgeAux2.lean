import EinsteinSmallDiameter.Existence.SymbolBridgeAux1
import EinsteinSmallDiameter.Existence.DTSymbolData
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Symbol bridge: the integer model and its finite checks

Integer matrices describing, on increasing coefficients, the three components of the flat linearised
operator at `φ₀`: `sbS = 6𝖲`, `sbT9 = 9𝖳` (`𝖲 = -1 + (7/3)π₁ + 2π₇`, `𝖳 = 1 - (7/9)π₁`), the star signs
`sbSg34`, `sbSg52`, the face tables `sbSub34`, `sbSub45`, and the composed matrices `sbM1`, `sbM2`, `sbM3`.
`SymbolBridge.lean` shows that the Lean operator has these coefficients; the identities with
`dTSym6` (the table of `DTSymbolData.lean`) are proved here, row by row (generated lemmas).
Also algebra lemmas on sums used by the real-valued assembly.
-/

open Finset

namespace EinsteinSmallDiameter
namespace Existence
open G2

/-! ### sums -/

def sbPhi (k : Fin 35) : ℤ := phiC (sbT 3 k 0) (sbT 3 k 1) (sbT 3 k 2)
def sbPsi (m : Fin 7) (k : Fin 35) : ℤ := psiC m (sbT 3 k 0) (sbT 3 k 1) (sbT 3 k 2)
def sbDl (n k : Fin 35) : ℤ := if n = k then 1 else 0
def sbS (n k : Fin 35) : ℤ := -6 * sbDl n k + 2 * sbPhi n * sbPhi k + 3 * ∑ m, sbPsi m n * sbPsi m k
def sbT9 (n k : Fin 35) : ℤ := 9 * sbDl n k - sbPhi n * sbPhi k
def sbPhi2 (i : Fin 7) (a : Fin 21) : ℤ := phiC i (sbT 2 a 0) (sbT 2 a 1)



theorem sb_opS_alg (c : Fin 35 → ℝ) (n : Fin 35) :
    -c n + 7 / 3 * ((∑ k, c k * (sbPhi k : ℝ)) / 7 * (sbPhi n : ℝ)) +
      2 * ∑ m, (∑ k, c k * (sbPsi m k : ℝ)) / 4 * (sbPsi m n : ℝ) =
    ∑ k, (sbS n k : ℝ) / 6 * c k := by
  have h1 : -c n = ∑ k, (-(if n = k then (1:ℝ) else 0)) * c k := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ k, c k * (sbPhi k : ℝ)) / 7 * (sbPhi n : ℝ) =
      ∑ k, ((sbPhi n : ℝ) * (sbPhi k : ℝ) / 7) * c k := by
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h3 : ∑ m, (∑ k, c k * (sbPsi m k : ℝ)) / 4 * (sbPsi m n : ℝ) =
      ∑ k, (∑ m, (sbPsi m n : ℝ) * (sbPsi m k : ℝ) / 4) * c k := by
    simp_rw [Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_congr rfl fun m _ => by ring
  rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [sbS, sbDl]
  push_cast
  have h5 : (∑ m, (sbPsi m n : ℝ) * (sbPsi m k : ℝ) / 4) =
      (∑ m, (sbPsi m n : ℝ) * (sbPsi m k : ℝ)) / 4 := by
    rw [Finset.sum_div]
  rw [h5]
  split_ifs <;> ring

theorem sb_opT_alg (c : Fin 35 → ℝ) (n : Fin 35) :
    c n - 7 / 9 * ((∑ k, c k * (sbPhi k : ℝ)) / 7 * (sbPhi n : ℝ)) =
    ∑ k, (sbT9 n k : ℝ) / 9 * c k := by
  have h1 : c n = ∑ k, (if n = k then (1:ℝ) else 0) * c k := by
    simp [Finset.sum_ite_eq]
  have h2 : (∑ k, c k * (sbPhi k : ℝ)) / 7 * (sbPhi n : ℝ) =
      ∑ k, ((sbPhi n : ℝ) * (sbPhi k : ℝ) / 7) * c k := by
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [sbT9, sbDl]
  push_cast
  split_ifs <;> ring

/-! ### model -/

def sbSub34 (m : Fin 35) (r : Fin 4) : Fin 35 :=
  ((List.finRange 35).find? (fun n => decide (sbIdx3.t n = fun i => sbIdx4.t m (r.succAbove i)))).getD 0
def sbSub45 (p : Fin 21) (r : Fin 5) : Fin 35 :=
  ((List.finRange 35).find? (fun n => decide (sbIdx4.t n = fun i => sbIdx5.t p (r.succAbove i)))).getD 0

theorem sbSub34_spec : ∀ m r, sbIdx3.t (sbSub34 m r) = fun i => sbIdx4.t m (r.succAbove i) := by
  decide +kernel
theorem sbSub45_spec : ∀ p r, sbIdx4.t (sbSub45 p r) = fun i => sbIdx5.t p (r.succAbove i) := by
  decide +kernel

def sbSg34 (n m : Fin 35) : ℤ := sbSg (rfl : 3 + 4 = 7) (sbIdx3.t n) (sbIdx4.t m)
def sbSg52 (p a : Fin 21) : ℤ := sbSg (rfl : 5 + 2 = 7) (sbIdx5.t p) (sbIdx2.t a)

def sbQS (m k : Fin 35) : ℤ := ∑ n, sbSg34 n m * sbS n k
def sbQT (m k : Fin 35) : ℤ := ∑ n, sbSg34 n m * sbT9 n k

def sbM1 (j : Fin 7) (m k : Fin 35) : ℤ :=
  ∑ r : Fin 4, if sbIdx4.t m r = j ∧ sbSub34 m r = k then (-1) ^ (r : ℕ) else 0
def sbM2 (j : Fin 7) (p : Fin 21) (k : Fin 35) : ℤ :=
  ∑ r : Fin 5, if sbIdx5.t p r = j then (-1) ^ (r : ℕ) * sbQS (sbSub45 p r) k else 0
/-- `sbQT` as a table of rows (row `m`, column `k`). -/
def sbQTdata : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0], [0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, -8, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0], [0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -8, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 8, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 8, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0], [0, 0, 0, 0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -8, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0], [0, 0, 0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Memoised `sbQT`. -/
def sbQTd (m k : Fin 35) : ℤ := (sbQTdata.getD m.val []).getD k.val 0

/-- `sbD5` without memoisation (the form produced by the real-valued computation). -/
def sbD5q (j : Fin 7) (p : Fin 21) (k : Fin 35) : ℤ :=
  ∑ r : Fin 5, if sbIdx5.t p r = j then (-1) ^ (r : ℕ) * sbQT (sbSub45 p r) k else 0

def sbD5 (j : Fin 7) (p : Fin 21) (k : Fin 35) : ℤ :=
  ∑ r : Fin 5, if sbIdx5.t p r = j then (-1) ^ (r : ℕ) * sbQTd (sbSub45 p r) k else 0
/-- `sbSg52` as a flat table (generated). -/
def sbSg52data : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- Memoised `sbSg52`. -/
def sbSg52d (p a : Fin 21) : ℤ := sbSg52data.getD (p.val * 21 + a.val) 0

/-- `sbPhi2` as a flat table (generated). -/
def sbPhi2data : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0]

/-- Memoised `sbPhi2`. -/
def sbPhi2d (i : Fin 7) (a : Fin 21) : ℤ := sbPhi2data.getD (i.val * 21 + a.val) 0

def sbM3 (j : Fin 7) (i : Fin 7) (k : Fin 35) : ℤ :=
  ∑ a : Fin 21, (-sbPhi2d i a) * ∑ p : Fin 21, sbSg52d p a * sbD5 j p k



/-- Sparse sum to dense coefficient sum. -/
theorem sb_sparse1 {R K : ℕ} (cond : Fin R → Prop) [DecidablePred cond] (s : Fin R → ℤ)
    (σ : Fin R → Fin K) (c : Fin K → ℝ) :
    ∑ r, (if cond r then (s r : ℝ) * c (σ r) else 0) =
      ∑ k, ((∑ r, if cond r ∧ σ r = k then s r else 0 : ℤ) : ℝ) * c k := by
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : cond r
  · simp [h, Finset.sum_ite_eq']
  · simp [h]

/-- Sparse sum of a linear form. -/
theorem sb_sparse2 {R K A : ℕ} (cond : Fin R → Prop) [DecidablePred cond] (s : Fin R → ℤ)
    (σ : Fin R → Fin A) (a : Fin A → Fin K → ℤ) (d : ℝ) (c : Fin K → ℝ) :
    ∑ r, (if cond r then (s r : ℝ) * ∑ k, (a (σ r) k : ℝ) / d * c k else 0) =
      ∑ k, ((∑ r, if cond r then s r * a (σ r) k else 0 : ℤ) : ℝ) / d * c k := by
  have h1 : ∀ r : Fin R, (if cond r then (s r : ℝ) * ∑ k, (a (σ r) k : ℝ) / d * c k else 0) =
      ∑ k : Fin K, (if cond r then (s r : ℝ) * ((a (σ r) k : ℝ) / d * c k) else 0) := by
    intro r
    by_cases h : cond r
    · simp [h, Finset.mul_sum]
    · simp [h]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : cond r
  · simp [h]; ring
  · simp [h]

/-- Composition of linear forms. -/
theorem sb_lin {A K : ℕ} (b : Fin A → ℤ) (a : Fin A → Fin K → ℤ) (d : ℝ) (c : Fin K → ℝ) :
    ∑ i, (b i : ℝ) * (∑ k, (a i k : ℝ) / d * c k) =
      ∑ k, ((∑ i, b i * a i k : ℤ) : ℝ) / d * c k := by
  push_cast
  simp only [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- `sbM3` with short-circuit guards (cheap in the kernel); equal to `sbM3`. -/
def sbM3g (j : Fin 7) (i : Fin 7) (k : Fin 35) : ℤ :=
  ∑ a : Fin 21, if sbPhi2d i a = 0 then 0 else (-sbPhi2d i a) *
    ∑ p : Fin 21, if sbSg52d p a = 0 then 0 else sbSg52d p a * sbD5 j p k

theorem sbM3_eq_g (j i : Fin 7) (k : Fin 35) : sbM3 j i k = sbM3g j i k := by
  unfold sbM3 sbM3g
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : sbPhi2d i a = 0
  · simp [h]
  · rw [if_neg h]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h' : sbSg52d p a = 0 <;> simp [h']

end Existence
end EinsteinSmallDiameter
