import EinsteinSmallDiameter.Existence.SymbolBridgeAux2
import EinsteinSmallDiameter.Existence.DiracFactor

/-!
# Pair bridge: integer model (generated)
-/

namespace EinsteinSmallDiameter
namespace Existence
open G2

/-- `sbSg` for (increasing quadruple, increasing triple). -/
def pbSg43 (p n : Fin 35) : ℤ := sbSg (rfl : 4 + 3 = 7) (sbIdx4.t p) (sbIdx3.t n)

def pbSgdata : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def pbSgd (p n : Fin 35) : ℤ := (pbSgdata.getD p.val []).getD n.val 0

theorem pbSg_eq_0 : ∀ n, pbSg43 0 n = pbSgd 0 n := by decide +kernel

theorem pbSg_eq_1 : ∀ n, pbSg43 1 n = pbSgd 1 n := by decide +kernel

theorem pbSg_eq_2 : ∀ n, pbSg43 2 n = pbSgd 2 n := by decide +kernel

theorem pbSg_eq_3 : ∀ n, pbSg43 3 n = pbSgd 3 n := by decide +kernel

theorem pbSg_eq_4 : ∀ n, pbSg43 4 n = pbSgd 4 n := by decide +kernel

theorem pbSg_eq_5 : ∀ n, pbSg43 5 n = pbSgd 5 n := by decide +kernel

theorem pbSg_eq_6 : ∀ n, pbSg43 6 n = pbSgd 6 n := by decide +kernel

theorem pbSg_eq_7 : ∀ n, pbSg43 7 n = pbSgd 7 n := by decide +kernel

theorem pbSg_eq_8 : ∀ n, pbSg43 8 n = pbSgd 8 n := by decide +kernel

theorem pbSg_eq_9 : ∀ n, pbSg43 9 n = pbSgd 9 n := by decide +kernel

theorem pbSg_eq_10 : ∀ n, pbSg43 10 n = pbSgd 10 n := by decide +kernel

theorem pbSg_eq_11 : ∀ n, pbSg43 11 n = pbSgd 11 n := by decide +kernel

theorem pbSg_eq_12 : ∀ n, pbSg43 12 n = pbSgd 12 n := by decide +kernel

theorem pbSg_eq_13 : ∀ n, pbSg43 13 n = pbSgd 13 n := by decide +kernel

theorem pbSg_eq_14 : ∀ n, pbSg43 14 n = pbSgd 14 n := by decide +kernel

theorem pbSg_eq_15 : ∀ n, pbSg43 15 n = pbSgd 15 n := by decide +kernel

theorem pbSg_eq_16 : ∀ n, pbSg43 16 n = pbSgd 16 n := by decide +kernel

theorem pbSg_eq_17 : ∀ n, pbSg43 17 n = pbSgd 17 n := by decide +kernel

theorem pbSg_eq_18 : ∀ n, pbSg43 18 n = pbSgd 18 n := by decide +kernel

theorem pbSg_eq_19 : ∀ n, pbSg43 19 n = pbSgd 19 n := by decide +kernel

theorem pbSg_eq_20 : ∀ n, pbSg43 20 n = pbSgd 20 n := by decide +kernel

theorem pbSg_eq_21 : ∀ n, pbSg43 21 n = pbSgd 21 n := by decide +kernel

theorem pbSg_eq_22 : ∀ n, pbSg43 22 n = pbSgd 22 n := by decide +kernel

theorem pbSg_eq_23 : ∀ n, pbSg43 23 n = pbSgd 23 n := by decide +kernel

theorem pbSg_eq_24 : ∀ n, pbSg43 24 n = pbSgd 24 n := by decide +kernel

theorem pbSg_eq_25 : ∀ n, pbSg43 25 n = pbSgd 25 n := by decide +kernel

theorem pbSg_eq_26 : ∀ n, pbSg43 26 n = pbSgd 26 n := by decide +kernel

theorem pbSg_eq_27 : ∀ n, pbSg43 27 n = pbSgd 27 n := by decide +kernel

theorem pbSg_eq_28 : ∀ n, pbSg43 28 n = pbSgd 28 n := by decide +kernel

theorem pbSg_eq_29 : ∀ n, pbSg43 29 n = pbSgd 29 n := by decide +kernel

theorem pbSg_eq_30 : ∀ n, pbSg43 30 n = pbSgd 30 n := by decide +kernel

theorem pbSg_eq_31 : ∀ n, pbSg43 31 n = pbSgd 31 n := by decide +kernel

theorem pbSg_eq_32 : ∀ n, pbSg43 32 n = pbSgd 32 n := by decide +kernel

theorem pbSg_eq_33 : ∀ n, pbSg43 33 n = pbSgd 33 n := by decide +kernel

theorem pbSg_eq_34 : ∀ n, pbSg43 34 n = pbSgd 34 n := by decide +kernel

theorem pbSg_eq (p n : Fin 35) : pbSg43 p n = pbSgd p n := by
  fin_cases p
  · exact pbSg_eq_0 n
  · exact pbSg_eq_1 n
  · exact pbSg_eq_2 n
  · exact pbSg_eq_3 n
  · exact pbSg_eq_4 n
  · exact pbSg_eq_5 n
  · exact pbSg_eq_6 n
  · exact pbSg_eq_7 n
  · exact pbSg_eq_8 n
  · exact pbSg_eq_9 n
  · exact pbSg_eq_10 n
  · exact pbSg_eq_11 n
  · exact pbSg_eq_12 n
  · exact pbSg_eq_13 n
  · exact pbSg_eq_14 n
  · exact pbSg_eq_15 n
  · exact pbSg_eq_16 n
  · exact pbSg_eq_17 n
  · exact pbSg_eq_18 n
  · exact pbSg_eq_19 n
  · exact pbSg_eq_20 n
  · exact pbSg_eq_21 n
  · exact pbSg_eq_22 n
  · exact pbSg_eq_23 n
  · exact pbSg_eq_24 n
  · exact pbSg_eq_25 n
  · exact pbSg_eq_26 n
  · exact pbSg_eq_27 n
  · exact pbSg_eq_28 n
  · exact pbSg_eq_29 n
  · exact pbSg_eq_30 n
  · exact pbSg_eq_31 n
  · exact pbSg_eq_32 n
  · exact pbSg_eq_33 n
  · exact pbSg_eq_34 n

def pbPsidata : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0], [0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

def pbPsid (m : Fin 7) (n : Fin 35) : ℤ := (pbPsidata.getD m.val []).getD n.val 0

theorem pbPsi_eq : ∀ m n, sbPsi m n = pbPsid m n := by decide +kernel

def pbPhidata : List ℤ := [0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0]

def pbPhid (n : Fin 35) : ℤ := pbPhidata.getD n.val 0

theorem pbPhi_eq : ∀ n, sbPhi n = pbPhid n := by decide +kernel

/-- `U m p = ∑ₙ ψ(m, tₙ) · vol(e_{t4 p}, e_{tₙ})`, the `p`-th increasing coefficient of `∗ ι_mψ`. -/
def pbU (m : Fin 7) (p : Fin 35) : ℤ := ∑ n, pbPsid m n * pbSgd p n

def pbUdata : List (List ℤ) := [[-1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]]

def pbUd (m : Fin 7) (p : Fin 35) : ℤ := (pbUdata.getD m.val []).getD p.val 0

theorem pbU_eq_0 : ∀ p, pbU 0 p = pbUd 0 p := by decide +kernel

theorem pbU_eq_1 : ∀ p, pbU 1 p = pbUd 1 p := by decide +kernel

theorem pbU_eq_2 : ∀ p, pbU 2 p = pbUd 2 p := by decide +kernel

theorem pbU_eq_3 : ∀ p, pbU 3 p = pbUd 3 p := by decide +kernel

theorem pbU_eq_4 : ∀ p, pbU 4 p = pbUd 4 p := by decide +kernel

theorem pbU_eq_5 : ∀ p, pbU 5 p = pbUd 5 p := by decide +kernel

theorem pbU_eq_6 : ∀ p, pbU 6 p = pbUd 6 p := by decide +kernel

theorem pbU_eq (m : Fin 7) (p : Fin 35) : pbU m p = pbUd m p := by
  fin_cases m
  · exact pbU_eq_0 p
  · exact pbU_eq_1 p
  · exact pbU_eq_2 p
  · exact pbU_eq_3 p
  · exact pbU_eq_4 p
  · exact pbU_eq_5 p
  · exact pbU_eq_6 p

def pbT4data : List (List ℕ) := [[0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 6], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 3, 6], [0, 1, 4, 5], [0, 1, 4, 6], [0, 1, 5, 6], [0, 2, 3, 4], [0, 2, 3, 5], [0, 2, 3, 6], [0, 2, 4, 5], [0, 2, 4, 6], [0, 2, 5, 6], [0, 3, 4, 5], [0, 3, 4, 6], [0, 3, 5, 6], [0, 4, 5, 6], [1, 2, 3, 4], [1, 2, 3, 5], [1, 2, 3, 6], [1, 2, 4, 5], [1, 2, 4, 6], [1, 2, 5, 6], [1, 3, 4, 5], [1, 3, 4, 6], [1, 3, 5, 6], [1, 4, 5, 6], [2, 3, 4, 5], [2, 3, 4, 6], [2, 3, 5, 6], [2, 4, 5, 6], [3, 4, 5, 6]]

def pbT4 (p : Fin 35) (r : Fin 4) : Fin 7 := ⟨((pbT4data.getD p.val []).getD r.val 0) % 7, Nat.mod_lt _ (by norm_num)⟩

theorem pbT4_eq : ∀ p r, sbIdx4.t p r = pbT4 p r := by decide +kernel

def pbSubdata : List (List ℕ) := [[15, 5, 1, 0], [16, 6, 2, 0], [17, 7, 3, 0], [18, 8, 4, 0], [19, 9, 2, 1], [20, 10, 3, 1], [21, 11, 4, 1], [22, 12, 3, 2], [23, 13, 4, 2], [24, 14, 4, 3], [25, 9, 6, 5], [26, 10, 7, 5], [27, 11, 8, 5], [28, 12, 7, 6], [29, 13, 8, 6], [30, 14, 8, 7], [31, 12, 10, 9], [32, 13, 11, 9], [33, 14, 11, 10], [34, 14, 13, 12], [25, 19, 16, 15], [26, 20, 17, 15], [27, 21, 18, 15], [28, 22, 17, 16], [29, 23, 18, 16], [30, 24, 18, 17], [31, 22, 20, 19], [32, 23, 21, 19], [33, 24, 21, 20], [34, 24, 23, 22], [31, 28, 26, 25], [32, 29, 27, 25], [33, 30, 27, 26], [34, 30, 29, 28], [34, 33, 32, 31]]

def pbSub (p : Fin 35) (r : Fin 4) : Fin 35 := ⟨((pbSubdata.getD p.val []).getD r.val 0) % 35, Nat.mod_lt _ (by norm_num)⟩

theorem pbSub_eq : ∀ p r, sbSub34 p r = pbSub p r := by decide +kernel

/-- the integer model of `ω ↦ ⟨ι_mψ, ∗(dx^j ∧ ω)⟩` -/
def pbE (j m : Fin 7) (c : Fin 35 → ℤ) : ℤ :=
  ∑ p : Fin 35, pbUd m p * ∑ r : Fin 4, if pbT4 p r = j then (-1) ^ (r : ℕ) * c (pbSub p r) else 0

theorem pbE_psi_0 : ∀ (m b : Fin 7), pbE 0 m (pbPsid b) = 2 * phiC m 0 b := by decide +kernel

theorem pbE_phi_0 : ∀ (m : Fin 7), pbE 0 m pbPhid = if m = 0 then -4 else 0 := by decide +kernel

theorem pbE_psi_1 : ∀ (m b : Fin 7), pbE 1 m (pbPsid b) = 2 * phiC m 1 b := by decide +kernel

theorem pbE_phi_1 : ∀ (m : Fin 7), pbE 1 m pbPhid = if m = 1 then -4 else 0 := by decide +kernel

theorem pbE_psi_2 : ∀ (m b : Fin 7), pbE 2 m (pbPsid b) = 2 * phiC m 2 b := by decide +kernel

theorem pbE_phi_2 : ∀ (m : Fin 7), pbE 2 m pbPhid = if m = 2 then -4 else 0 := by decide +kernel

theorem pbE_psi_3 : ∀ (m b : Fin 7), pbE 3 m (pbPsid b) = 2 * phiC m 3 b := by decide +kernel

theorem pbE_phi_3 : ∀ (m : Fin 7), pbE 3 m pbPhid = if m = 3 then -4 else 0 := by decide +kernel

theorem pbE_psi_4 : ∀ (m b : Fin 7), pbE 4 m (pbPsid b) = 2 * phiC m 4 b := by decide +kernel

theorem pbE_phi_4 : ∀ (m : Fin 7), pbE 4 m pbPhid = if m = 4 then -4 else 0 := by decide +kernel

theorem pbE_psi_5 : ∀ (m b : Fin 7), pbE 5 m (pbPsid b) = 2 * phiC m 5 b := by decide +kernel

theorem pbE_phi_5 : ∀ (m : Fin 7), pbE 5 m pbPhid = if m = 5 then -4 else 0 := by decide +kernel

theorem pbE_psi_6 : ∀ (m b : Fin 7), pbE 6 m (pbPsid b) = 2 * phiC m 6 b := by decide +kernel

theorem pbE_phi_6 : ∀ (m : Fin 7), pbE 6 m pbPhid = if m = 6 then -4 else 0 := by decide +kernel

end Existence
end EinsteinSmallDiameter
