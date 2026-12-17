import EinsteinSmallDiameter.NearlyParallel.AlgebraDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
/-!
# P2 helpers: one lemma per row of the torsion matrix

Generated helper lemmas (exact rational certificates found by a script) for
`EinsteinSmallDiameter/NearlyParallel/Algebra.lean`; all statements are about real arrays indexed
by `Fin 7` and the coefficient tables `phiR`, `psiR` of `AlgebraDefs.lean`.
-/

namespace EinsteinSmallDiameter
namespace NearlyParallel
namespace Alg

open G2

/-- Row `0` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_0 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 0 m = τ / 4 * Alg.dl 0 m := by
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_3_4 := hφ 1 2 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_4
  have hphi_1_2_3_5 := hφ 1 2 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_5
  have hphi_1_2_3_6 := hφ 1 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_6
  have hphi_1_2_4_5 := hφ 1 2 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_5
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_2_5_6 := hφ 1 2 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_5_6
  have hphi_1_3_4_5 := hφ 1 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_4_5
  have hphi_1_3_4_6 := hφ 1 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_4_6
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_1_4_5_6 := hφ 1 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_4_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hphi_2_3_4_6 := hφ 2 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_6
  have hphi_2_3_5_6 := hφ 2 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_5_6
  have hphi_2_4_5_6 := hφ 2 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_4_5_6
  have hphi_3_4_5_6 := hφ 3 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_3_4_5_6
  have hpsi_0_1_2_3_4 := hψ 0 1 2 3 4
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_4
  have hpsi_0_1_2_3_5 := hψ 0 1 2 3 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_5
  have hpsi_0_1_2_3_6 := hψ 0 1 2 3 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_6
  have hpsi_0_1_2_4_5 := hψ 0 1 2 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_5
  have hpsi_0_1_2_5_6 := hψ 0 1 2 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_5_6
  have hpsi_0_1_3_4_5 := hψ 0 1 3 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_5
  have hpsi_0_1_3_4_6 := hψ 0 1 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_6
  have hpsi_0_1_4_5_6 := hψ 0 1 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_4_5_6
  have hpsi_0_2_3_4_6 := hψ 0 2 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_4_6
  have hpsi_0_2_3_5_6 := hψ 0 2 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_5_6
  have hpsi_0_2_4_5_6 := hψ 0 2 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_4_5_6
  have hpsi_0_3_4_5_6 := hψ 0 3 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_3_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_1_2_3_6, hphi_1_4_5_6, hpsi_0_1_2_5_6, hpsi_0_1_3_4_6]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_1_2_3_4, hphi_2_4_5_6, hpsi_0_1_2_4_5, hpsi_0_2_3_4_6]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_1_2_3_5, hphi_3_4_5_6, hpsi_0_1_3_4_5, hpsi_0_2_3_5_6]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_1_2_4_5, hphi_2_3_4_6, hpsi_0_1_2_3_4, hpsi_0_2_4_5_6]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_1_3_4_5, hphi_2_3_5_6, hpsi_0_1_2_3_5, hpsi_0_3_4_5_6]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_1_2_5_6, hphi_1_3_4_6, hpsi_0_1_2_3_6, hpsi_0_1_4_5_6]

/-- Row `1` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_1 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 1 m = τ / 4 * Alg.dl 1 m := by
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_2_6 := hφ 0 1 2 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_6
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_1_3_6 := hφ 0 1 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_6
  have hphi_0_1_4_6 := hφ 0 1 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_4_6
  have hphi_0_1_5_6 := hφ 0 1 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_5_6
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_2_4_6 := hφ 0 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_4_6
  have hphi_0_2_5_6 := hφ 0 2 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_5_6
  have hphi_0_3_4_6 := hφ 0 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_4_6
  have hphi_0_3_5_6 := hφ 0 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_5_6
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_3_4 := hφ 1 2 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_4
  have hphi_1_2_3_5 := hφ 1 2 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_5
  have hphi_1_2_4_5 := hφ 1 2 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_5
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_3_4_5 := hφ 1 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_4_5
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hpsi_0_1_2_4_6 := hψ 0 1 2 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_6
  have hpsi_0_1_2_5_6 := hψ 0 1 2 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_5_6
  have hpsi_0_1_3_4_6 := hψ 0 1 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_6
  have hpsi_0_1_3_5_6 := hψ 0 1 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_5_6
  have hpsi_0_2_3_4_6 := hψ 0 2 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_4_6
  have hpsi_0_2_3_5_6 := hψ 0 2 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_5_6
  have hpsi_0_2_4_5_6 := hψ 0 2 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_4_5_6
  have hpsi_0_3_4_5_6 := hψ 0 3 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_3_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_2_4_6, hphi_0_3_5_6, hpsi_0_1_2_5_6, hpsi_0_1_3_4_6]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_0_1_3_6, hphi_1_3_4_5, hpsi_0_3_4_5_6]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_6, hphi_1_2_4_5, hpsi_0_2_4_5_6]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_0_1_5_6, hphi_1_2_3_5, hpsi_0_2_3_5_6]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_0_1_4_6, hphi_1_2_3_4, hpsi_0_2_3_4_6]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_0_2_5_6, hphi_0_3_4_6, hpsi_0_1_2_4_6, hpsi_0_1_3_5_6]

/-- Row `2` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_2 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 2 m = τ / 4 * Alg.dl 2 m := by
  have hphi_0_1_2_3 := hφ 0 1 2 3
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_3
  have hphi_0_1_2_4 := hφ 0 1 2 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_4
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_1_4_6 := hφ 0 1 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_4_6
  have hphi_0_2_3_4 := hφ 0 2 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_4
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_2_4_5 := hφ 0 2 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_4_5
  have hphi_0_2_4_6 := hφ 0 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_4_6
  have hphi_0_2_5_6 := hφ 0 2 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_5_6
  have hphi_0_3_4_5 := hφ 0 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_4_5
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_3_5 := hφ 1 2 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_5
  have hphi_1_2_3_6 := hφ 1 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_6
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_2_5_6 := hφ 1 2 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_5_6
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hphi_2_3_5_6 := hφ 2 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_5_6
  have hpsi_0_1_2_4_5 := hψ 0 1 2 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_5
  have hpsi_0_1_3_4_5 := hψ 0 1 3 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_5
  have hpsi_0_1_3_4_6 := hψ 0 1 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_6
  have hpsi_0_1_3_5_6 := hψ 0 1 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_5_6
  have hpsi_0_1_4_5_6 := hψ 0 1 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_4_5_6
  have hpsi_0_2_3_4_6 := hψ 0 2 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_4_6
  have hpsi_0_3_4_5_6 := hψ 0 3 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_3_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_1_4_6, hphi_0_3_4_5, hpsi_0_1_2_4_5, hpsi_0_2_3_4_6]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_0_2_3_4, hphi_2_3_5_6, hpsi_0_3_4_5_6]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_4, hphi_1_2_5_6, hpsi_0_1_4_5_6]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_3, hphi_0_2_5_6, hpsi_0_1_3_5_6]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_0_2_4_6, hphi_1_2_3_6, hpsi_0_1_3_4_6]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_0_2_4_5, hphi_1_2_3_5, hpsi_0_1_3_4_5]

/-- Row `3` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_3 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 3 m = τ / 4 * Alg.dl 3 m := by
  have hphi_0_1_2_3 := hφ 0 1 2 3
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_3
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_1_3_5 := hφ 0 1 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_5
  have hphi_0_1_5_6 := hφ 0 1 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_5_6
  have hphi_0_2_3_5 := hφ 0 2 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_5
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_2_4_5 := hφ 0 2 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_4_5
  have hphi_0_3_4_5 := hφ 0 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_4_5
  have hphi_0_3_4_6 := hφ 0 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_4_6
  have hphi_0_3_5_6 := hφ 0 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_5_6
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_3_4 := hφ 1 2 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_4
  have hphi_1_2_3_6 := hφ 1 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_3_6
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_3_4_6 := hφ 1 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_4_6
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hphi_2_3_4_6 := hφ 2 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_6
  have hpsi_0_1_2_4_5 := hψ 0 1 2 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_5
  have hpsi_0_1_2_4_6 := hψ 0 1 2 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_6
  have hpsi_0_1_2_5_6 := hψ 0 1 2 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_5_6
  have hpsi_0_1_3_4_5 := hψ 0 1 3 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_5
  have hpsi_0_1_4_5_6 := hψ 0 1 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_4_5_6
  have hpsi_0_2_3_5_6 := hψ 0 2 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_5_6
  have hpsi_0_2_4_5_6 := hψ 0 2 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_1_5_6, hphi_0_2_4_5, hpsi_0_1_3_4_5, hpsi_0_2_3_5_6]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_0_2_3_5, hphi_2_3_4_6, hpsi_0_2_4_5_6]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_0_1_3_5, hphi_1_3_4_6, hpsi_0_1_4_5_6]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_0_3_5_6, hphi_1_2_3_6, hpsi_0_1_2_5_6]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_3, hphi_0_3_4_6, hpsi_0_1_2_4_6]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_0_3_4_5, hphi_1_2_3_4, hpsi_0_1_2_4_5]

/-- Row `4` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_4 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 4 m = τ / 4 * Alg.dl 4 m := by
  have hphi_0_1_2_4 := hφ 0 1 2 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_4
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_2_6 := hφ 0 1 2 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_6
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_1_4_5 := hφ 0 1 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_4_5
  have hphi_0_2_3_4 := hφ 0 2 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_4
  have hphi_0_2_3_5 := hφ 0 2 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_5
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_2_4_5 := hφ 0 2 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_4_5
  have hphi_0_2_4_6 := hφ 0 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_4_6
  have hphi_0_3_4_6 := hφ 0 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_4_6
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_3_4_5 := hφ 1 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_4_5
  have hphi_1_3_4_6 := hφ 1 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_4_6
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_1_4_5_6 := hφ 1 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_4_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hphi_3_4_5_6 := hφ 3 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_3_4_5_6
  have hpsi_0_1_2_3_4 := hψ 0 1 2 3 4
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_4
  have hpsi_0_1_2_3_5 := hψ 0 1 2 3 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_5
  have hpsi_0_1_2_3_6 := hψ 0 1 2 3 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_6
  have hpsi_0_1_2_5_6 := hψ 0 1 2 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_5_6
  have hpsi_0_1_3_5_6 := hψ 0 1 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_5_6
  have hpsi_0_2_3_5_6 := hψ 0 2 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_5_6
  have hpsi_0_2_4_5_6 := hψ 0 2 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_6, hphi_0_2_3_5, hpsi_0_1_2_3_4, hpsi_0_2_4_5_6]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_0_2_4_5, hphi_3_4_5_6, hpsi_0_2_3_5_6]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_0_1_4_5, hphi_0_3_4_6, hpsi_0_1_3_5_6]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_0_2_4_6, hphi_1_4_5_6, hpsi_0_1_2_5_6]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_4, hphi_1_3_4_6, hpsi_0_1_2_3_6]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_0_2_3_4, hphi_1_3_4_5, hpsi_0_1_2_3_5]

/-- Row `5` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_5 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 5 m = τ / 4 * Alg.dl 5 m := by
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_1_3_5 := hφ 0 1 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_5
  have hphi_0_1_3_6 := hφ 0 1 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_6
  have hphi_0_1_4_5 := hφ 0 1 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_4_5
  have hphi_0_2_3_4 := hφ 0 2 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_4
  have hphi_0_2_3_5 := hφ 0 2 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_5
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_2_5_6 := hφ 0 2 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_5_6
  have hphi_0_3_4_5 := hφ 0 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_4_5
  have hphi_0_3_5_6 := hφ 0 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_3_5_6
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_4_5 := hφ 1 2 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_5
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_2_5_6 := hφ 1 2 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_5_6
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_1_4_5_6 := hφ 1 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_4_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hphi_2_4_5_6 := hφ 2 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_4_5_6
  have hpsi_0_1_2_3_4 := hψ 0 1 2 3 4
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_4
  have hpsi_0_1_2_3_5 := hψ 0 1 2 3 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_5
  have hpsi_0_1_2_3_6 := hψ 0 1 2 3 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_6
  have hpsi_0_1_2_4_6 := hψ 0 1 2 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_6
  have hpsi_0_1_3_4_6 := hψ 0 1 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_6
  have hpsi_0_2_3_4_6 := hψ 0 2 3 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_2_3_4_6
  have hpsi_0_3_4_5_6 := hψ 0 3 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_3_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_1_3_6, hphi_0_2_3_4, hpsi_0_1_2_3_5, hpsi_0_3_4_5_6]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_0_3_4_5, hphi_2_4_5_6, hpsi_0_2_3_4_6]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_0_3_5_6, hphi_1_4_5_6, hpsi_0_1_3_4_6]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_0_1_4_5, hphi_0_2_5_6, hpsi_0_1_2_4_6]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_0_1_3_5, hphi_1_2_5_6, hpsi_0_1_2_3_6]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_0_2_3_5, hphi_1_2_4_5, hpsi_0_1_2_3_4]

/-- Row `6` of `torsion_eq_smul_id` (helper: keeps each declaration cheap). -/
theorem torsion_row_6 (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (m : Fin 7) : T 6 m = τ / 4 * Alg.dl 6 m := by
  have hphi_0_1_2_3 := hφ 0 1 2 3
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_3
  have hphi_0_1_2_4 := hφ 0 1 2 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_4
  have hphi_0_1_2_5 := hφ 0 1 2 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_5
  have hphi_0_1_2_6 := hφ 0 1 2 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_2_6
  have hphi_0_1_3_4 := hφ 0 1 3 4
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_4
  have hphi_0_1_3_5 := hφ 0 1 3 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_5
  have hphi_0_1_3_6 := hφ 0 1 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_3_6
  have hphi_0_1_4_5 := hφ 0 1 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_4_5
  have hphi_0_1_4_6 := hφ 0 1 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_4_6
  have hphi_0_1_5_6 := hφ 0 1 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_1_5_6
  have hphi_0_2_3_6 := hφ 0 2 3 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_2_3_6
  have hphi_0_4_5_6 := hφ 0 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_0_4_5_6
  have hphi_1_2_4_6 := hφ 1 2 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_2_4_6
  have hphi_1_3_5_6 := hφ 1 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_1_3_5_6
  have hphi_2_3_4_5 := hφ 2 3 4 5
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_5
  have hphi_2_3_4_6 := hφ 2 3 4 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_4_6
  have hphi_2_3_5_6 := hφ 2 3 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_3_5_6
  have hphi_2_4_5_6 := hφ 2 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_2_4_5_6
  have hphi_3_4_5_6 := hφ 3 4 5 6
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] at hphi_3_4_5_6
  have hpsi_0_1_2_3_4 := hψ 0 1 2 3 4
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_4
  have hpsi_0_1_2_3_5 := hψ 0 1 2 3 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_5
  have hpsi_0_1_2_3_6 := hψ 0 1 2 3 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_3_6
  have hpsi_0_1_2_4_5 := hψ 0 1 2 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_5
  have hpsi_0_1_2_4_6 := hψ 0 1 2 4 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_2_4_6
  have hpsi_0_1_3_4_5 := hψ 0 1 3 4 5
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_4_5
  have hpsi_0_1_3_5_6 := hψ 0 1 3 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_3_5_6
  have hpsi_0_1_4_5_6 := hψ 0 1 4 5 6
  simp [W, Alg.dl, phiR, phiC] at hpsi_0_1_4_5_6
  match m with
  | 0 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_4, hphi_0_1_3_5, hpsi_0_1_2_3_6, hpsi_0_1_4_5_6]
  | 1 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_3, hphi_0_1_4_5, hpsi_0_1_2_4_6, hpsi_0_1_3_5_6]
  | 2 =>
    simp [Alg.dl]
    linarith [hphi_0_1_5_6, hphi_3_4_5_6, hpsi_0_1_3_4_5]
  | 3 =>
    simp [Alg.dl]
    linarith [hphi_0_1_4_6, hphi_2_4_5_6, hpsi_0_1_2_4_5]
  | 4 =>
    simp [Alg.dl]
    linarith [hphi_0_1_3_6, hphi_2_3_5_6, hpsi_0_1_2_3_5]
  | 5 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_6, hphi_2_3_4_6, hpsi_0_1_2_3_4]
  | 6 =>
    simp [Alg.dl]
    linarith [hphi_0_1_2_5, hphi_0_1_3_4, hphi_0_2_3_6, hphi_0_4_5_6, hphi_1_2_4_6, hphi_1_3_5_6, hphi_2_3_4_5]


/-- Core of `torsion_eq_smul_id` (P2), proved here to keep files small. -/
theorem torsion_eq_smul_id_core (T : Fin 7 → Fin 7 → ℝ) (τ : ℝ)
    (hφ : ∀ a i j k : Fin 7,
      (∑ m, T a m * psiR m i j k) - (∑ m, T i m * psiR m a j k) + (∑ m, T j m * psiR m a i k)
        - (∑ m, T k m * psiR m a i j) = τ * psiR a i j k)
    (hψ : ∀ a i j k l : Fin 7,
      -(∑ m, T a m * W m i j k l) + (∑ m, T i m * W m a j k l) - (∑ m, T j m * W m a i k l)
        + (∑ m, T k m * W m a i j l) - (∑ m, T l m * W m a i j k) = 0)
    (a m : Fin 7) : T a m = τ / 4 * dl a m := by
  match a with
  | 0 => exact torsion_row_0 T τ hφ hψ m
  | 1 => exact torsion_row_1 T τ hφ hψ m
  | 2 => exact torsion_row_2 T τ hφ hψ m
  | 3 => exact torsion_row_3 T τ hφ hψ m
  | 4 => exact torsion_row_4 T τ hφ hψ m
  | 5 => exact torsion_row_5 T τ hφ hψ m
  | 6 => exact torsion_row_6 T τ hφ hψ m

end Alg
end NearlyParallel
end EinsteinSmallDiameter
