import EinsteinSmallDiameter.NearlyParallel.AlgebraDefs
import EinsteinSmallDiameter.NearlyParallel.AlgebraP1A
/-!
# P1 helpers: certificates at increasing triples, part 2, and the core proof

Generated helper lemmas (exact rational certificates found by a script) for
`EinsteinSmallDiameter/NearlyParallel/Algebra.lean`; all statements are about real arrays indexed
by `Fin 7` and the coefficient tables `phiR`, `psiR` of `AlgebraDefs.lean`.
-/

namespace EinsteinSmallDiameter
namespace NearlyParallel
namespace Alg

open G2

/-- Helper for P1: the identity at the increasing triple `(1, 2, 6)`. -/
theorem p1_c_1_2_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 2 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_2 := p1_lin_0_2 ξ hlin
  have hlin_1_5 := p1_lin_1_5 ξ hlin
  have hlin_3_6 := p1_lin_3_6 ξ hlin
  have s : ∑ m, w m * psiR m 1 2 6 = (1 : ℝ) * w 4 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 8) * h12 0 0 4 + ((1 : ℝ) / 4) * h12 0 1 3 + ((1 : ℝ) / 12) * h12 0 3 1 + ((1 : ℝ) / 6) * h12 0 6 5 + ((1 : ℝ) / 8) * h12 1 1 4 + ((1 : ℝ) / 2) * h12 1 2 6 + ((-1 : ℝ) / 12) * h12 1 3 0 + ((-1 : ℝ) / 6) * h12 1 6 2 + ((1 : ℝ) / 8) * h12 2 2 4 + ((-1 : ℝ) / 4) * h12 2 3 5 + ((1 : ℝ) / 12) * h12 2 5 3 + ((1 : ℝ) / 6) * h12 2 6 1 + ((-1 : ℝ) / 8) * h12 3 3 4 + ((-1 : ℝ) / 12) * h12 3 5 2 + ((1 : ℝ) / 8) * h12 4 5 5 + ((-1 : ℝ) / 8) * h12 4 6 6 + ((-1 : ℝ) / 16) * h12 5 5 4 + ((-1 : ℝ) / 6) * h12 5 6 0 + ((1 : ℝ) / 16) * h12 6 6 4 + ((1 : ℝ) / 8) * h23 0 0 4 + ((-1 : ℝ) / 6) * h23 0 1 3 + ((-1 : ℝ) / 12) * h23 0 5 6 + ((-1 : ℝ) / 12) * h23 1 0 3 + ((-1 : ℝ) / 8) * h23 1 1 4 + ((1 : ℝ) / 3) * h23 1 2 6 + ((-1 : ℝ) / 3) * h23 2 1 6 + ((-1 : ℝ) / 8) * h23 2 2 4 + ((1 : ℝ) / 12) * h23 2 3 5 + ((1 : ℝ) / 6) * h23 3 2 5 + ((1 : ℝ) / 8) * h23 3 3 4 + ((-1 : ℝ) / 16) * h23 4 5 5 + ((1 : ℝ) / 16) * h23 4 6 6 + ((1 : ℝ) / 12) * h23 5 0 6 + ((1 : ℝ) / 8) * hlin_0_2 + ((-1 : ℝ) / 8) * hlin_1_5 + ((1 : ℝ) / 8) * hlin_3_6 + (-1 : ℝ) * hw4

/-- Helper for P1: the identity at the increasing triple `(1, 3, 4)`. -/
theorem p1_c_1_3_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 3 4 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_1_6 := p1_lin_1_6 ξ hlin
  have hlin_2_4 := p1_lin_2_4 ξ hlin
  have hlin_3_5 := p1_lin_3_5 ξ hlin
  have s : ∑ m, w m * psiR m 1 3 4 = (-1 : ℝ) * w 0 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 1 1 + ((-1 : ℝ) / 8) * h12 0 2 2 + ((1 : ℝ) / 8) * h12 0 3 3 + ((1 : ℝ) / 8) * h12 0 4 4 + ((-1 : ℝ) / 8) * h12 0 5 5 + ((-1 : ℝ) / 8) * h12 0 6 6 + ((-1 : ℝ) / 16) * h12 1 1 0 + ((-1 : ℝ) / 4) * h12 1 2 5 + ((1 : ℝ) / 2) * h12 1 3 4 + ((-1 : ℝ) / 6) * h12 1 4 3 + ((1 : ℝ) / 12) * h12 1 5 2 + ((1 : ℝ) / 16) * h12 2 2 0 + ((-1 : ℝ) / 4) * h12 2 3 6 + ((-1 : ℝ) / 12) * h12 2 5 1 + ((-1 : ℝ) / 12) * h12 2 6 3 + ((-1 : ℝ) / 16) * h12 3 3 0 + ((1 : ℝ) / 6) * h12 3 4 1 + ((1 : ℝ) / 12) * h12 3 6 2 + ((-1 : ℝ) / 16) * h12 4 4 0 + ((1 : ℝ) / 4) * h12 4 5 6 + ((-1 : ℝ) / 12) * h12 4 6 5 + ((1 : ℝ) / 16) * h12 5 5 0 + ((1 : ℝ) / 12) * h12 5 6 4 + ((1 : ℝ) / 16) * h12 6 6 0 + ((-1 : ℝ) / 16) * h23 0 1 1 + ((1 : ℝ) / 16) * h23 0 2 2 + ((-1 : ℝ) / 16) * h23 0 3 3 + ((-1 : ℝ) / 16) * h23 0 4 4 + ((1 : ℝ) / 16) * h23 0 5 5 + ((1 : ℝ) / 16) * h23 0 6 6 + ((1 : ℝ) / 12) * h23 1 2 5 + ((1 : ℝ) / 3) * h23 1 3 4 + ((1 : ℝ) / 6) * h23 2 1 5 + ((1 : ℝ) / 6) * h23 2 3 6 + ((-1 : ℝ) / 3) * h23 3 1 4 + ((1 : ℝ) / 12) * h23 3 2 6 + ((-1 : ℝ) / 12) * h23 4 5 6 + ((-1 : ℝ) / 6) * h23 5 4 6 + ((1 : ℝ) / 8) * hlin_1_6 + ((-1 : ℝ) / 8) * hlin_2_4 + ((-1 : ℝ) / 8) * hlin_3_5 + (1 : ℝ) * hw0

/-- Helper for P1: the identity at the increasing triple `(1, 3, 5)`. -/
theorem p1_c_1_3_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 3 5 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_1 := p1_lin_0_1 ξ hlin
  have hlin_2_5 := p1_lin_2_5 ξ hlin
  have hlin_3_4 := p1_lin_3_4 ξ hlin
  have s : ∑ m, w m * psiR m 1 3 5 = (1 : ℝ) * w 6 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 8) * h12 0 0 6 + ((1 : ℝ) / 6) * h12 0 3 2 + ((1 : ℝ) / 6) * h12 0 5 4 + ((1 : ℝ) / 8) * h12 1 1 6 + ((1 : ℝ) / 4) * h12 1 2 4 + ((1 : ℝ) / 2) * h12 1 3 5 + ((-1 : ℝ) / 12) * h12 1 4 2 + ((-1 : ℝ) / 6) * h12 1 5 3 + ((-1 : ℝ) / 8) * h12 2 2 6 + ((-1 : ℝ) / 6) * h12 2 3 0 + ((1 : ℝ) / 12) * h12 2 4 1 + ((1 : ℝ) / 8) * h12 3 3 6 + ((1 : ℝ) / 6) * h12 3 5 1 + ((-1 : ℝ) / 8) * h12 4 4 6 + ((-1 : ℝ) / 6) * h12 4 5 0 + ((1 : ℝ) / 8) * h12 5 5 6 + ((1 : ℝ) / 8) * h23 0 0 6 + ((-1 : ℝ) / 12) * h23 0 2 3 + ((-1 : ℝ) / 12) * h23 0 4 5 + ((-1 : ℝ) / 8) * h23 1 1 6 + ((-1 : ℝ) / 12) * h23 1 2 4 + ((1 : ℝ) / 3) * h23 1 3 5 + ((1 : ℝ) / 12) * h23 2 0 3 + ((-1 : ℝ) / 6) * h23 2 1 4 + ((1 : ℝ) / 8) * h23 2 2 6 + ((-1 : ℝ) / 3) * h23 3 1 5 + ((-1 : ℝ) / 8) * h23 3 3 6 + ((1 : ℝ) / 12) * h23 4 0 5 + ((1 : ℝ) / 8) * h23 4 4 6 + ((-1 : ℝ) / 8) * h23 5 5 6 + ((1 : ℝ) / 8) * hlin_0_1 + ((-1 : ℝ) / 8) * hlin_2_5 + ((1 : ℝ) / 8) * hlin_3_4 + (-1 : ℝ) * hw6

/-- Helper for P1: the identity at the increasing triple `(1, 3, 6)`. -/
theorem p1_c_1_3_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 3 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_3 := p1_lin_0_3 ξ hlin
  have hlin_1_4 := p1_lin_1_4 ξ hlin
  have hlin_2_6 := p1_lin_2_6 ξ hlin
  have s : ∑ m, w m * psiR m 1 3 6 = (-1 : ℝ) * w 5 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 0 5 + ((-1 : ℝ) / 4) * h12 0 1 2 + ((-1 : ℝ) / 12) * h12 0 2 1 + ((1 : ℝ) / 6) * h12 0 6 4 + ((-1 : ℝ) / 8) * h12 1 1 5 + ((1 : ℝ) / 12) * h12 1 2 0 + ((1 : ℝ) / 2) * h12 1 3 6 + ((-1 : ℝ) / 6) * h12 1 6 3 + ((1 : ℝ) / 8) * h12 2 2 5 + ((1 : ℝ) / 4) * h12 2 3 4 + ((1 : ℝ) / 12) * h12 2 4 3 + ((-1 : ℝ) / 8) * h12 3 3 5 + ((-1 : ℝ) / 12) * h12 3 4 2 + ((1 : ℝ) / 6) * h12 3 6 1 + ((1 : ℝ) / 8) * h12 4 4 5 + ((-1 : ℝ) / 6) * h12 4 6 0 + ((1 : ℝ) / 8) * h12 5 6 6 + ((-1 : ℝ) / 16) * h12 6 6 5 + ((-1 : ℝ) / 8) * h23 0 0 5 + ((1 : ℝ) / 6) * h23 0 1 2 + ((-1 : ℝ) / 12) * h23 0 4 6 + ((1 : ℝ) / 12) * h23 1 0 2 + ((1 : ℝ) / 8) * h23 1 1 5 + ((1 : ℝ) / 3) * h23 1 3 6 + ((-1 : ℝ) / 8) * h23 2 2 5 + ((-1 : ℝ) / 6) * h23 2 3 4 + ((-1 : ℝ) / 3) * h23 3 1 6 + ((-1 : ℝ) / 12) * h23 3 2 4 + ((1 : ℝ) / 8) * h23 3 3 5 + ((1 : ℝ) / 12) * h23 4 0 6 + ((-1 : ℝ) / 8) * h23 4 4 5 + ((-1 : ℝ) / 16) * h23 5 6 6 + ((1 : ℝ) / 8) * hlin_0_3 + ((-1 : ℝ) / 8) * hlin_1_4 + ((-1 : ℝ) / 8) * hlin_2_6 + (1 : ℝ) * hw5

/-- Helper for P1: the identity at the increasing triple `(1, 4, 5)`. -/
theorem p1_c_1_4_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 4 5 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_0 := p1_lin_0_0 ξ hlin
  have hlin_1_1 := p1_lin_1_1 ξ hlin
  have hlin_2_2 := p1_lin_2_2 ξ hlin
  have hlin_3_3 := p1_lin_3_3 ξ hlin
  have hlin_4_4 := p1_lin_4_4 ξ hlin
  have hlin_5_5 := p1_lin_5_5 ξ hlin
  have hlin_6_6 := p1_lin_6_6 ξ hlin
  have s : ∑ m, w m * psiR m 1 4 5 = 0 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 4) * h12 0 1 6 + ((1 : ℝ) / 6) * h12 0 4 2 + ((-1 : ℝ) / 6) * h12 0 5 3 + ((-1 : ℝ) / 12) * h12 0 6 1 + ((-1 : ℝ) / 4) * h12 1 2 3 + ((1 : ℝ) / 12) * h12 1 3 2 + ((1 : ℝ) / 2) * h12 1 4 5 + ((-1 : ℝ) / 6) * h12 1 5 4 + ((1 : ℝ) / 12) * h12 1 6 0 + ((-1 : ℝ) / 12) * h12 2 3 1 + ((-1 : ℝ) / 6) * h12 2 4 0 + ((1 : ℝ) / 4) * h12 2 5 6 + ((1 : ℝ) / 12) * h12 2 6 5 + ((1 : ℝ) / 4) * h12 3 4 6 + ((1 : ℝ) / 6) * h12 3 5 0 + ((1 : ℝ) / 12) * h12 3 6 4 + ((1 : ℝ) / 6) * h12 4 5 1 + ((-1 : ℝ) / 12) * h12 4 6 3 + ((-1 : ℝ) / 12) * h12 5 6 2 + ((1 : ℝ) / 6) * h23 0 1 6 + ((-1 : ℝ) / 12) * h23 0 2 4 + ((1 : ℝ) / 12) * h23 0 3 5 + ((1 : ℝ) / 12) * h23 1 0 6 + ((1 : ℝ) / 12) * h23 1 2 3 + ((1 : ℝ) / 3) * h23 1 4 5 + ((1 : ℝ) / 12) * h23 2 0 4 + ((1 : ℝ) / 6) * h23 2 1 3 + ((-1 : ℝ) / 6) * h23 2 5 6 + ((-1 : ℝ) / 12) * h23 3 0 5 + ((-1 : ℝ) / 6) * h23 3 4 6 + ((-1 : ℝ) / 3) * h23 4 1 5 + ((-1 : ℝ) / 12) * h23 4 3 6 + ((-1 : ℝ) / 12) * h23 5 2 6 + ((-1 : ℝ) / 24) * hlin_0_0 + ((1 : ℝ) / 12) * hlin_1_1 + ((-1 : ℝ) / 24) * hlin_2_2 + ((-1 : ℝ) / 24) * hlin_3_3 + ((1 : ℝ) / 12) * hlin_4_4 + ((1 : ℝ) / 12) * hlin_5_5 + ((-1 : ℝ) / 24) * hlin_6_6

/-- Helper for P1: the identity at the increasing triple `(1, 4, 6)`. -/
theorem p1_c_1_4_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 4 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_4 := p1_lin_0_4 ξ hlin
  have hlin_1_3 := p1_lin_1_3 ξ hlin
  have hlin_5_6 := p1_lin_5_6 ξ hlin
  have s : ∑ m, w m * psiR m 1 4 6 = (-1 : ℝ) * w 2 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 0 2 + ((1 : ℝ) / 4) * h12 0 1 5 + ((1 : ℝ) / 12) * h12 0 5 1 + ((-1 : ℝ) / 6) * h12 0 6 3 + ((-1 : ℝ) / 8) * h12 1 1 2 + ((1 : ℝ) / 2) * h12 1 4 6 + ((-1 : ℝ) / 12) * h12 1 5 0 + ((-1 : ℝ) / 6) * h12 1 6 4 + ((-1 : ℝ) / 8) * h12 2 3 3 + ((1 : ℝ) / 8) * h12 2 4 4 + ((-1 : ℝ) / 8) * h12 2 5 5 + ((1 : ℝ) / 8) * h12 2 6 6 + ((1 : ℝ) / 16) * h12 3 3 2 + ((-1 : ℝ) / 4) * h12 3 4 5 + ((-1 : ℝ) / 12) * h12 3 5 4 + ((1 : ℝ) / 6) * h12 3 6 0 + ((-1 : ℝ) / 16) * h12 4 4 2 + ((1 : ℝ) / 12) * h12 4 5 3 + ((1 : ℝ) / 6) * h12 4 6 1 + ((1 : ℝ) / 16) * h12 5 5 2 + ((-1 : ℝ) / 16) * h12 6 6 2 + ((-1 : ℝ) / 8) * h23 0 0 2 + ((-1 : ℝ) / 6) * h23 0 1 5 + ((1 : ℝ) / 12) * h23 0 3 6 + ((-1 : ℝ) / 12) * h23 1 0 5 + ((1 : ℝ) / 8) * h23 1 1 2 + ((1 : ℝ) / 3) * h23 1 4 6 + ((1 : ℝ) / 16) * h23 2 3 3 + ((-1 : ℝ) / 16) * h23 2 4 4 + ((1 : ℝ) / 16) * h23 2 5 5 + ((-1 : ℝ) / 16) * h23 2 6 6 + ((-1 : ℝ) / 12) * h23 3 0 6 + ((1 : ℝ) / 6) * h23 3 4 5 + ((-1 : ℝ) / 3) * h23 4 1 6 + ((1 : ℝ) / 12) * h23 4 3 5 + ((1 : ℝ) / 8) * hlin_0_4 + ((1 : ℝ) / 8) * hlin_1_3 + ((1 : ℝ) / 8) * hlin_5_6 + (1 : ℝ) * hw2

/-- Helper for P1: the identity at the increasing triple `(1, 5, 6)`. -/
theorem p1_c_1_5_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 1 5 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_5 := p1_lin_0_5 ξ hlin
  have hlin_1_2 := p1_lin_1_2 ξ hlin
  have hlin_4_6 := p1_lin_4_6 ξ hlin
  have s : ∑ m, w m * psiR m 1 5 6 = (1 : ℝ) * w 3 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 8) * h12 0 0 3 + ((-1 : ℝ) / 4) * h12 0 1 4 + ((-1 : ℝ) / 12) * h12 0 4 1 + ((-1 : ℝ) / 6) * h12 0 6 2 + ((1 : ℝ) / 8) * h12 1 1 3 + ((1 : ℝ) / 12) * h12 1 4 0 + ((1 : ℝ) / 2) * h12 1 5 6 + ((-1 : ℝ) / 6) * h12 1 6 5 + ((-1 : ℝ) / 8) * h12 2 2 3 + ((1 : ℝ) / 6) * h12 2 5 4 + ((1 : ℝ) / 6) * h12 2 6 0 + ((1 : ℝ) / 8) * h12 3 4 4 + ((-1 : ℝ) / 8) * h12 3 5 5 + ((-1 : ℝ) / 8) * h12 3 6 6 + ((-1 : ℝ) / 16) * h12 4 4 3 + ((-1 : ℝ) / 6) * h12 4 5 2 + ((1 : ℝ) / 16) * h12 5 5 3 + ((1 : ℝ) / 6) * h12 5 6 1 + ((1 : ℝ) / 16) * h12 6 6 3 + ((1 : ℝ) / 8) * h23 0 0 3 + ((1 : ℝ) / 6) * h23 0 1 4 + ((1 : ℝ) / 12) * h23 0 2 6 + ((1 : ℝ) / 12) * h23 1 0 4 + ((-1 : ℝ) / 8) * h23 1 1 3 + ((1 : ℝ) / 3) * h23 1 5 6 + ((-1 : ℝ) / 12) * h23 2 0 6 + ((1 : ℝ) / 8) * h23 2 2 3 + ((-1 : ℝ) / 12) * h23 2 4 5 + ((-1 : ℝ) / 16) * h23 3 4 4 + ((1 : ℝ) / 16) * h23 3 5 5 + ((1 : ℝ) / 16) * h23 3 6 6 + ((1 : ℝ) / 12) * h23 4 2 5 + ((-1 : ℝ) / 3) * h23 5 1 6 + ((1 : ℝ) / 8) * hlin_0_5 + ((1 : ℝ) / 8) * hlin_1_2 + ((-1 : ℝ) / 8) * hlin_4_6 + (-1 : ℝ) * hw3

/-- Helper for P1: the identity at the increasing triple `(2, 3, 4)`. -/
theorem p1_c_2_3_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 2 3 4 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_3 := p1_lin_0_3 ξ hlin
  have hlin_1_4 := p1_lin_1_4 ξ hlin
  have hlin_2_6 := p1_lin_2_6 ξ hlin
  have s : ∑ m, w m * psiR m 2 3 4 = (-1 : ℝ) * w 5 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 0 5 + ((1 : ℝ) / 6) * h12 0 2 1 + ((-1 : ℝ) / 4) * h12 0 4 6 + ((-1 : ℝ) / 12) * h12 0 6 4 + ((1 : ℝ) / 8) * h12 1 1 5 + ((-1 : ℝ) / 6) * h12 1 2 0 + ((1 : ℝ) / 4) * h12 1 3 6 + ((1 : ℝ) / 12) * h12 1 6 3 + ((-1 : ℝ) / 8) * h12 2 2 5 + ((1 : ℝ) / 2) * h12 2 3 4 + ((-1 : ℝ) / 6) * h12 2 4 3 + ((-1 : ℝ) / 8) * h12 3 3 5 + ((1 : ℝ) / 6) * h12 3 4 2 + ((-1 : ℝ) / 12) * h12 3 6 1 + ((-1 : ℝ) / 8) * h12 4 4 5 + ((1 : ℝ) / 12) * h12 4 6 0 + ((-1 : ℝ) / 8) * h12 5 6 6 + ((1 : ℝ) / 16) * h12 6 6 5 + ((-1 : ℝ) / 8) * h23 0 0 5 + ((-1 : ℝ) / 12) * h23 0 1 2 + ((1 : ℝ) / 6) * h23 0 4 6 + ((1 : ℝ) / 12) * h23 1 0 2 + ((-1 : ℝ) / 8) * h23 1 1 5 + ((-1 : ℝ) / 6) * h23 1 3 6 + ((1 : ℝ) / 8) * h23 2 2 5 + ((1 : ℝ) / 3) * h23 2 3 4 + ((-1 : ℝ) / 12) * h23 3 1 6 + ((-1 : ℝ) / 3) * h23 3 2 4 + ((1 : ℝ) / 8) * h23 3 3 5 + ((1 : ℝ) / 12) * h23 4 0 6 + ((1 : ℝ) / 8) * h23 4 4 5 + ((1 : ℝ) / 16) * h23 5 6 6 + ((1 : ℝ) / 8) * hlin_0_3 + ((1 : ℝ) / 8) * hlin_1_4 + ((1 : ℝ) / 8) * hlin_2_6 + (1 : ℝ) * hw5

/-- Helper for P1: the identity at the increasing triple `(2, 3, 5)`. -/
theorem p1_c_2_3_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 2 3 5 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_2 := p1_lin_0_2 ξ hlin
  have hlin_1_5 := p1_lin_1_5 ξ hlin
  have hlin_3_6 := p1_lin_3_6 ξ hlin
  have s : ∑ m, w m * psiR m 2 3 5 = (1 : ℝ) * w 4 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 8) * h12 0 0 4 + ((-1 : ℝ) / 6) * h12 0 3 1 + ((-1 : ℝ) / 4) * h12 0 5 6 + ((-1 : ℝ) / 12) * h12 0 6 5 + ((-1 : ℝ) / 8) * h12 1 1 4 + ((1 : ℝ) / 4) * h12 1 2 6 + ((1 : ℝ) / 6) * h12 1 3 0 + ((1 : ℝ) / 12) * h12 1 6 2 + ((1 : ℝ) / 8) * h12 2 2 4 + ((1 : ℝ) / 2) * h12 2 3 5 + ((-1 : ℝ) / 6) * h12 2 5 3 + ((-1 : ℝ) / 12) * h12 2 6 1 + ((1 : ℝ) / 8) * h12 3 3 4 + ((1 : ℝ) / 6) * h12 3 5 2 + ((-1 : ℝ) / 8) * h12 4 5 5 + ((1 : ℝ) / 8) * h12 4 6 6 + ((1 : ℝ) / 16) * h12 5 5 4 + ((1 : ℝ) / 12) * h12 5 6 0 + ((-1 : ℝ) / 16) * h12 6 6 4 + ((1 : ℝ) / 8) * h23 0 0 4 + ((1 : ℝ) / 12) * h23 0 1 3 + ((1 : ℝ) / 6) * h23 0 5 6 + ((-1 : ℝ) / 12) * h23 1 0 3 + ((1 : ℝ) / 8) * h23 1 1 4 + ((-1 : ℝ) / 6) * h23 1 2 6 + ((-1 : ℝ) / 12) * h23 2 1 6 + ((-1 : ℝ) / 8) * h23 2 2 4 + ((1 : ℝ) / 3) * h23 2 3 5 + ((-1 : ℝ) / 3) * h23 3 2 5 + ((-1 : ℝ) / 8) * h23 3 3 4 + ((1 : ℝ) / 16) * h23 4 5 5 + ((-1 : ℝ) / 16) * h23 4 6 6 + ((1 : ℝ) / 12) * h23 5 0 6 + ((1 : ℝ) / 8) * hlin_0_2 + ((1 : ℝ) / 8) * hlin_1_5 + ((-1 : ℝ) / 8) * hlin_3_6 + (-1 : ℝ) * hw4

/-- Helper for P1: the identity at the increasing triple `(2, 3, 6)`. -/
theorem p1_c_2_3_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 2 3 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_1_6 := p1_lin_1_6 ξ hlin
  have hlin_2_4 := p1_lin_2_4 ξ hlin
  have hlin_3_5 := p1_lin_3_5 ξ hlin
  have s : ∑ m, w m * psiR m 2 3 6 = (1 : ℝ) * w 0 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 1 1 + ((-1 : ℝ) / 8) * h12 0 2 2 + ((-1 : ℝ) / 8) * h12 0 3 3 + ((1 : ℝ) / 8) * h12 0 4 4 + ((1 : ℝ) / 8) * h12 0 5 5 + ((-1 : ℝ) / 8) * h12 0 6 6 + ((-1 : ℝ) / 16) * h12 1 1 0 + ((-1 : ℝ) / 4) * h12 1 2 5 + ((-1 : ℝ) / 4) * h12 1 3 4 + ((-1 : ℝ) / 12) * h12 1 4 3 + ((-1 : ℝ) / 12) * h12 1 5 2 + ((1 : ℝ) / 16) * h12 2 2 0 + ((1 : ℝ) / 2) * h12 2 3 6 + ((1 : ℝ) / 12) * h12 2 5 1 + ((-1 : ℝ) / 6) * h12 2 6 3 + ((1 : ℝ) / 16) * h12 3 3 0 + ((1 : ℝ) / 12) * h12 3 4 1 + ((1 : ℝ) / 6) * h12 3 6 2 + ((-1 : ℝ) / 16) * h12 4 4 0 + ((-1 : ℝ) / 6) * h12 4 6 5 + ((-1 : ℝ) / 16) * h12 5 5 0 + ((1 : ℝ) / 6) * h12 5 6 4 + ((1 : ℝ) / 16) * h12 6 6 0 + ((-1 : ℝ) / 16) * h23 0 1 1 + ((1 : ℝ) / 16) * h23 0 2 2 + ((1 : ℝ) / 16) * h23 0 3 3 + ((-1 : ℝ) / 16) * h23 0 4 4 + ((-1 : ℝ) / 16) * h23 0 5 5 + ((1 : ℝ) / 16) * h23 0 6 6 + ((1 : ℝ) / 6) * h23 1 2 5 + ((1 : ℝ) / 6) * h23 1 3 4 + ((1 : ℝ) / 12) * h23 2 1 5 + ((1 : ℝ) / 3) * h23 2 3 6 + ((1 : ℝ) / 12) * h23 3 1 4 + ((-1 : ℝ) / 3) * h23 3 2 6 + ((1 : ℝ) / 12) * h23 4 5 6 + ((-1 : ℝ) / 12) * h23 5 4 6 + ((1 : ℝ) / 8) * hlin_1_6 + ((-1 : ℝ) / 8) * hlin_2_4 + ((1 : ℝ) / 8) * hlin_3_5 + (-1 : ℝ) * hw0

/-- Helper for P1: the identity at the increasing triple `(2, 4, 5)`. -/
theorem p1_c_2_4_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 2 4 5 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_5 := p1_lin_0_5 ξ hlin
  have hlin_1_2 := p1_lin_1_2 ξ hlin
  have hlin_4_6 := p1_lin_4_6 ξ hlin
  have s : ∑ m, w m * psiR m 2 4 5 = (-1 : ℝ) * w 3 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 0 3 + ((-1 : ℝ) / 4) * h12 0 2 6 + ((-1 : ℝ) / 6) * h12 0 4 1 + ((-1 : ℝ) / 12) * h12 0 6 2 + ((1 : ℝ) / 8) * h12 1 1 3 + ((1 : ℝ) / 6) * h12 1 4 0 + ((-1 : ℝ) / 4) * h12 1 5 6 + ((-1 : ℝ) / 12) * h12 1 6 5 + ((-1 : ℝ) / 8) * h12 2 2 3 + ((1 : ℝ) / 2) * h12 2 4 5 + ((-1 : ℝ) / 6) * h12 2 5 4 + ((1 : ℝ) / 12) * h12 2 6 0 + ((1 : ℝ) / 8) * h12 3 4 4 + ((1 : ℝ) / 8) * h12 3 5 5 + ((-1 : ℝ) / 8) * h12 3 6 6 + ((-1 : ℝ) / 16) * h12 4 4 3 + ((1 : ℝ) / 6) * h12 4 5 2 + ((-1 : ℝ) / 16) * h12 5 5 3 + ((1 : ℝ) / 12) * h12 5 6 1 + ((1 : ℝ) / 16) * h12 6 6 3 + ((-1 : ℝ) / 8) * h23 0 0 3 + ((1 : ℝ) / 12) * h23 0 1 4 + ((1 : ℝ) / 6) * h23 0 2 6 + ((-1 : ℝ) / 12) * h23 1 0 4 + ((-1 : ℝ) / 8) * h23 1 1 3 + ((1 : ℝ) / 6) * h23 1 5 6 + ((1 : ℝ) / 12) * h23 2 0 6 + ((1 : ℝ) / 8) * h23 2 2 3 + ((1 : ℝ) / 3) * h23 2 4 5 + ((-1 : ℝ) / 16) * h23 3 4 4 + ((-1 : ℝ) / 16) * h23 3 5 5 + ((1 : ℝ) / 16) * h23 3 6 6 + ((-1 : ℝ) / 3) * h23 4 2 5 + ((1 : ℝ) / 12) * h23 5 1 6 + ((-1 : ℝ) / 8) * hlin_0_5 + ((1 : ℝ) / 8) * hlin_1_2 + ((-1 : ℝ) / 8) * hlin_4_6 + (1 : ℝ) * hw3

/-- Helper for P1: the identity at the increasing triple `(2, 4, 6)`. -/
theorem p1_c_2_4_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 2 4 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_6 := p1_lin_0_6 ξ hlin
  have hlin_2_3 := p1_lin_2_3 ξ hlin
  have hlin_4_5 := p1_lin_4_5 ξ hlin
  have s : ∑ m, w m * psiR m 2 4 6 = (1 : ℝ) * w 1 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 8) * h12 0 0 1 + ((1 : ℝ) / 4) * h12 0 2 5 + ((-1 : ℝ) / 6) * h12 0 4 3 + ((1 : ℝ) / 12) * h12 0 5 2 + ((-1 : ℝ) / 8) * h12 1 2 2 + ((1 : ℝ) / 8) * h12 1 3 3 + ((-1 : ℝ) / 8) * h12 1 4 4 + ((1 : ℝ) / 8) * h12 1 5 5 + ((-1 : ℝ) / 8) * h12 1 6 6 + ((1 : ℝ) / 16) * h12 2 2 1 + ((1 : ℝ) / 2) * h12 2 4 6 + ((-1 : ℝ) / 12) * h12 2 5 0 + ((-1 : ℝ) / 6) * h12 2 6 4 + ((-1 : ℝ) / 16) * h12 3 3 1 + ((1 : ℝ) / 6) * h12 3 4 0 + ((1 : ℝ) / 6) * h12 3 6 5 + ((1 : ℝ) / 16) * h12 4 4 1 + ((1 : ℝ) / 6) * h12 4 6 2 + ((-1 : ℝ) / 16) * h12 5 5 1 + ((-1 : ℝ) / 6) * h12 5 6 3 + ((1 : ℝ) / 16) * h12 6 6 1 + ((1 : ℝ) / 8) * h23 0 0 1 + ((-1 : ℝ) / 6) * h23 0 2 5 + ((1 : ℝ) / 12) * h23 0 3 4 + ((1 : ℝ) / 16) * h23 1 2 2 + ((-1 : ℝ) / 16) * h23 1 3 3 + ((1 : ℝ) / 16) * h23 1 4 4 + ((-1 : ℝ) / 16) * h23 1 5 5 + ((1 : ℝ) / 16) * h23 1 6 6 + ((-1 : ℝ) / 12) * h23 2 0 5 + ((1 : ℝ) / 3) * h23 2 4 6 + ((-1 : ℝ) / 12) * h23 3 0 4 + ((-1 : ℝ) / 12) * h23 3 5 6 + ((-1 : ℝ) / 3) * h23 4 2 6 + ((1 : ℝ) / 12) * h23 5 3 6 + ((-1 : ℝ) / 8) * hlin_0_6 + ((1 : ℝ) / 8) * hlin_2_3 + ((1 : ℝ) / 8) * hlin_4_5 + (-1 : ℝ) * hw1

/-- Helper for P1: the identity at the increasing triple `(2, 5, 6)`. -/
theorem p1_c_2_5_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 2 5 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_0 := p1_lin_0_0 ξ hlin
  have hlin_1_1 := p1_lin_1_1 ξ hlin
  have hlin_2_2 := p1_lin_2_2 ξ hlin
  have hlin_3_3 := p1_lin_3_3 ξ hlin
  have hlin_4_4 := p1_lin_4_4 ξ hlin
  have hlin_5_5 := p1_lin_5_5 ξ hlin
  have hlin_6_6 := p1_lin_6_6 ξ hlin
  have s : ∑ m, w m * psiR m 2 5 6 = 0 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 4) * h12 0 2 4 + ((-1 : ℝ) / 12) * h12 0 4 2 + ((-1 : ℝ) / 6) * h12 0 5 3 + ((1 : ℝ) / 6) * h12 0 6 1 + ((1 : ℝ) / 4) * h12 1 2 3 + ((1 : ℝ) / 12) * h12 1 3 2 + ((-1 : ℝ) / 6) * h12 1 5 4 + ((-1 : ℝ) / 6) * h12 1 6 0 + ((-1 : ℝ) / 12) * h12 2 3 1 + ((1 : ℝ) / 12) * h12 2 4 0 + ((1 : ℝ) / 2) * h12 2 5 6 + ((-1 : ℝ) / 6) * h12 2 6 5 + ((1 : ℝ) / 6) * h12 3 5 0 + ((-1 : ℝ) / 6) * h12 3 6 4 + ((1 : ℝ) / 6) * h12 4 5 1 + ((1 : ℝ) / 6) * h12 4 6 3 + ((1 : ℝ) / 6) * h12 5 6 2 + ((-1 : ℝ) / 12) * h23 0 1 6 + ((1 : ℝ) / 6) * h23 0 2 4 + ((1 : ℝ) / 12) * h23 0 3 5 + ((1 : ℝ) / 12) * h23 1 0 6 + ((-1 : ℝ) / 6) * h23 1 2 3 + ((1 : ℝ) / 12) * h23 1 4 5 + ((1 : ℝ) / 12) * h23 2 0 4 + ((-1 : ℝ) / 12) * h23 2 1 3 + ((1 : ℝ) / 3) * h23 2 5 6 + ((-1 : ℝ) / 12) * h23 3 0 5 + ((1 : ℝ) / 12) * h23 3 4 6 + ((-1 : ℝ) / 12) * h23 4 1 5 + ((-1 : ℝ) / 12) * h23 4 3 6 + ((-1 : ℝ) / 3) * h23 5 2 6 + ((-1 : ℝ) / 24) * hlin_0_0 + ((-1 : ℝ) / 24) * hlin_1_1 + ((1 : ℝ) / 12) * hlin_2_2 + ((-1 : ℝ) / 24) * hlin_3_3 + ((-1 : ℝ) / 24) * hlin_4_4 + ((1 : ℝ) / 12) * hlin_5_5 + ((1 : ℝ) / 12) * hlin_6_6

/-- Helper for P1: the identity at the increasing triple `(3, 4, 5)`. -/
theorem p1_c_3_4_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 3 4 5 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_4 := p1_lin_0_4 ξ hlin
  have hlin_1_3 := p1_lin_1_3 ξ hlin
  have hlin_5_6 := p1_lin_5_6 ξ hlin
  have s : ∑ m, w m * psiR m 3 4 5 = (1 : ℝ) * w 2 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((-1 : ℝ) / 8) * h12 0 0 2 + ((-1 : ℝ) / 4) * h12 0 3 6 + ((1 : ℝ) / 6) * h12 0 5 1 + ((-1 : ℝ) / 12) * h12 0 6 3 + ((-1 : ℝ) / 8) * h12 1 1 2 + ((-1 : ℝ) / 4) * h12 1 4 6 + ((-1 : ℝ) / 6) * h12 1 5 0 + ((-1 : ℝ) / 12) * h12 1 6 4 + ((-1 : ℝ) / 8) * h12 2 3 3 + ((-1 : ℝ) / 8) * h12 2 4 4 + ((-1 : ℝ) / 8) * h12 2 5 5 + ((1 : ℝ) / 8) * h12 2 6 6 + ((1 : ℝ) / 16) * h12 3 3 2 + ((1 : ℝ) / 2) * h12 3 4 5 + ((-1 : ℝ) / 6) * h12 3 5 4 + ((1 : ℝ) / 12) * h12 3 6 0 + ((1 : ℝ) / 16) * h12 4 4 2 + ((1 : ℝ) / 6) * h12 4 5 3 + ((1 : ℝ) / 12) * h12 4 6 1 + ((1 : ℝ) / 16) * h12 5 5 2 + ((-1 : ℝ) / 16) * h12 6 6 2 + ((1 : ℝ) / 8) * h23 0 0 2 + ((-1 : ℝ) / 12) * h23 0 1 5 + ((1 : ℝ) / 6) * h23 0 3 6 + ((1 : ℝ) / 12) * h23 1 0 5 + ((1 : ℝ) / 8) * h23 1 1 2 + ((1 : ℝ) / 6) * h23 1 4 6 + ((1 : ℝ) / 16) * h23 2 3 3 + ((1 : ℝ) / 16) * h23 2 4 4 + ((1 : ℝ) / 16) * h23 2 5 5 + ((-1 : ℝ) / 16) * h23 2 6 6 + ((1 : ℝ) / 12) * h23 3 0 6 + ((1 : ℝ) / 3) * h23 3 4 5 + ((1 : ℝ) / 12) * h23 4 1 6 + ((-1 : ℝ) / 3) * h23 4 3 5 + ((-1 : ℝ) / 8) * hlin_0_4 + ((1 : ℝ) / 8) * hlin_1_3 + ((1 : ℝ) / 8) * hlin_5_6 + (-1 : ℝ) * hw2

/-- Helper for P1: the identity at the increasing triple `(3, 4, 6)`. -/
theorem p1_c_3_4_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 3 4 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_0 := p1_lin_0_0 ξ hlin
  have hlin_1_1 := p1_lin_1_1 ξ hlin
  have hlin_2_2 := p1_lin_2_2 ξ hlin
  have hlin_3_3 := p1_lin_3_3 ξ hlin
  have hlin_4_4 := p1_lin_4_4 ξ hlin
  have hlin_5_5 := p1_lin_5_5 ξ hlin
  have hlin_6_6 := p1_lin_6_6 ξ hlin
  have s : ∑ m, w m * psiR m 3 4 6 = 0 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 4) * h12 0 3 5 + ((1 : ℝ) / 6) * h12 0 4 2 + ((1 : ℝ) / 12) * h12 0 5 3 + ((1 : ℝ) / 6) * h12 0 6 1 + ((-1 : ℝ) / 6) * h12 1 3 2 + ((1 : ℝ) / 4) * h12 1 4 5 + ((1 : ℝ) / 12) * h12 1 5 4 + ((-1 : ℝ) / 6) * h12 1 6 0 + ((1 : ℝ) / 6) * h12 2 3 1 + ((-1 : ℝ) / 6) * h12 2 4 0 + ((-1 : ℝ) / 6) * h12 2 6 5 + ((1 : ℝ) / 2) * h12 3 4 6 + ((-1 : ℝ) / 12) * h12 3 5 0 + ((-1 : ℝ) / 6) * h12 3 6 4 + ((-1 : ℝ) / 12) * h12 4 5 1 + ((1 : ℝ) / 6) * h12 4 6 3 + ((1 : ℝ) / 6) * h12 5 6 2 + ((-1 : ℝ) / 12) * h23 0 1 6 + ((-1 : ℝ) / 12) * h23 0 2 4 + ((-1 : ℝ) / 6) * h23 0 3 5 + ((1 : ℝ) / 12) * h23 1 0 6 + ((1 : ℝ) / 12) * h23 1 2 3 + ((-1 : ℝ) / 6) * h23 1 4 5 + ((1 : ℝ) / 12) * h23 2 0 4 + ((-1 : ℝ) / 12) * h23 2 1 3 + ((1 : ℝ) / 12) * h23 2 5 6 + ((-1 : ℝ) / 12) * h23 3 0 5 + ((1 : ℝ) / 3) * h23 3 4 6 + ((-1 : ℝ) / 12) * h23 4 1 5 + ((-1 : ℝ) / 3) * h23 4 3 6 + ((-1 : ℝ) / 12) * h23 5 2 6 + ((-1 : ℝ) / 24) * hlin_0_0 + ((-1 : ℝ) / 24) * hlin_1_1 + ((-1 : ℝ) / 24) * hlin_2_2 + ((1 : ℝ) / 12) * hlin_3_3 + ((1 : ℝ) / 12) * hlin_4_4 + ((-1 : ℝ) / 24) * hlin_5_5 + ((1 : ℝ) / 12) * hlin_6_6

/-- Helper for P1: the identity at the increasing triple `(3, 5, 6)`. -/
theorem p1_c_3_5_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 3 5 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_0_6 := p1_lin_0_6 ξ hlin
  have hlin_2_3 := p1_lin_2_3 ξ hlin
  have hlin_4_5 := p1_lin_4_5 ξ hlin
  have s : ∑ m, w m * psiR m 3 5 6 = (-1 : ℝ) * w 1 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 0 1 + ((-1 : ℝ) / 4) * h12 0 3 4 + ((-1 : ℝ) / 12) * h12 0 4 3 + ((1 : ℝ) / 6) * h12 0 5 2 + ((-1 : ℝ) / 8) * h12 1 2 2 + ((1 : ℝ) / 8) * h12 1 3 3 + ((-1 : ℝ) / 8) * h12 1 4 4 + ((1 : ℝ) / 8) * h12 1 5 5 + ((1 : ℝ) / 8) * h12 1 6 6 + ((1 : ℝ) / 16) * h12 2 2 1 + ((-1 : ℝ) / 6) * h12 2 5 0 + ((1 : ℝ) / 6) * h12 2 6 4 + ((-1 : ℝ) / 16) * h12 3 3 1 + ((1 : ℝ) / 12) * h12 3 4 0 + ((1 : ℝ) / 2) * h12 3 5 6 + ((-1 : ℝ) / 6) * h12 3 6 5 + ((1 : ℝ) / 16) * h12 4 4 1 + ((-1 : ℝ) / 6) * h12 4 6 2 + ((-1 : ℝ) / 16) * h12 5 5 1 + ((1 : ℝ) / 6) * h12 5 6 3 + ((-1 : ℝ) / 16) * h12 6 6 1 + ((-1 : ℝ) / 8) * h23 0 0 1 + ((-1 : ℝ) / 12) * h23 0 2 5 + ((1 : ℝ) / 6) * h23 0 3 4 + ((1 : ℝ) / 16) * h23 1 2 2 + ((-1 : ℝ) / 16) * h23 1 3 3 + ((1 : ℝ) / 16) * h23 1 4 4 + ((-1 : ℝ) / 16) * h23 1 5 5 + ((-1 : ℝ) / 16) * h23 1 6 6 + ((1 : ℝ) / 12) * h23 2 0 5 + ((-1 : ℝ) / 12) * h23 2 4 6 + ((1 : ℝ) / 12) * h23 3 0 4 + ((1 : ℝ) / 3) * h23 3 5 6 + ((1 : ℝ) / 12) * h23 4 2 6 + ((-1 : ℝ) / 3) * h23 5 3 6 + ((1 : ℝ) / 8) * hlin_0_6 + ((1 : ℝ) / 8) * hlin_2_3 + ((1 : ℝ) / 8) * hlin_4_5 + (1 : ℝ) * hw1

/-- Helper for P1: the identity at the increasing triple `(4, 5, 6)`. -/
theorem p1_c_4_5_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) (w : Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0)
    (hw : ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r)
    (D : Fin 7 → Fin 7 → Fin 7 → ℝ) (hD : ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k) :
    D 4 5 6 = 0 := by
  rw [hD]
  have hw0 := hw 0
  rw [p1_psi_0] at hw0
  have hw1 := hw 1
  rw [p1_psi_1] at hw1
  have hw2 := hw 2
  rw [p1_psi_2] at hw2
  have hw3 := hw 3
  rw [p1_psi_3] at hw3
  have hw4 := hw 4
  rw [p1_psi_4] at hw4
  have hw5 := hw 5
  rw [p1_psi_5] at hw5
  have hw6 := hw 6
  rw [p1_psi_6] at hw6
  have hlin_1_6 := p1_lin_1_6 ξ hlin
  have hlin_2_4 := p1_lin_2_4 ξ hlin
  have hlin_3_5 := p1_lin_3_5 ξ hlin
  have s : ∑ m, w m * psiR m 4 5 6 = (1 : ℝ) * w 0 := by
    simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6] <;> ring
  rw [s]
  linear_combination ((1 : ℝ) / 8) * h12 0 1 1 + ((1 : ℝ) / 8) * h12 0 2 2 + ((1 : ℝ) / 8) * h12 0 3 3 + ((-1 : ℝ) / 8) * h12 0 4 4 + ((-1 : ℝ) / 8) * h12 0 5 5 + ((-1 : ℝ) / 8) * h12 0 6 6 + ((-1 : ℝ) / 16) * h12 1 1 0 + ((1 : ℝ) / 6) * h12 1 4 3 + ((1 : ℝ) / 6) * h12 1 5 2 + ((-1 : ℝ) / 16) * h12 2 2 0 + ((-1 : ℝ) / 6) * h12 2 5 1 + ((-1 : ℝ) / 6) * h12 2 6 3 + ((-1 : ℝ) / 16) * h12 3 3 0 + ((-1 : ℝ) / 6) * h12 3 4 1 + ((1 : ℝ) / 6) * h12 3 6 2 + ((1 : ℝ) / 16) * h12 4 4 0 + ((1 : ℝ) / 2) * h12 4 5 6 + ((-1 : ℝ) / 6) * h12 4 6 5 + ((1 : ℝ) / 16) * h12 5 5 0 + ((1 : ℝ) / 6) * h12 5 6 4 + ((1 : ℝ) / 16) * h12 6 6 0 + ((-1 : ℝ) / 16) * h23 0 1 1 + ((-1 : ℝ) / 16) * h23 0 2 2 + ((-1 : ℝ) / 16) * h23 0 3 3 + ((1 : ℝ) / 16) * h23 0 4 4 + ((1 : ℝ) / 16) * h23 0 5 5 + ((1 : ℝ) / 16) * h23 0 6 6 + ((-1 : ℝ) / 12) * h23 1 2 5 + ((-1 : ℝ) / 12) * h23 1 3 4 + ((1 : ℝ) / 12) * h23 2 1 5 + ((1 : ℝ) / 12) * h23 2 3 6 + ((1 : ℝ) / 12) * h23 3 1 4 + ((-1 : ℝ) / 12) * h23 3 2 6 + ((1 : ℝ) / 3) * h23 4 5 6 + ((-1 : ℝ) / 3) * h23 5 4 6 + ((1 : ℝ) / 8) * hlin_1_6 + ((1 : ℝ) / 8) * hlin_2_4 + ((-1 : ℝ) / 8) * hlin_3_5 + (-1 : ℝ) * hw0



/-- Core of `eq_iota_psi_of_linT1` (P1), proved here to keep files small. -/
theorem eq_iota_psi_of_linT1_core (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (h12 : ∀ i j k, ξ j i k = -ξ i j k) (h23 : ∀ i j k, ξ i k j = -ξ i j k)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) (i j k : Fin 7) :
    ξ i j k = ∑ m, ((1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r) * psiR m i j k := by
  obtain ⟨w, hw⟩ : ∃ w : Fin 7 → ℝ, ∀ m, w m = (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r :=
    ⟨fun m => (1 / 24) * ∑ p, ∑ q, ∑ r, ξ p q r * psiR m p q r, fun _ => rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin 7 → Fin 7 → Fin 7 → ℝ,
      ∀ i j k, D i j k = ξ i j k - ∑ m, w m * psiR m i j k :=
    ⟨fun i j k => ξ i j k - ∑ m, w m * psiR m i j k, fun _ _ _ => rfl⟩
  have hc : ∀ i j k : Fin 7, i < j → j < k → D i j k = 0 := by
    intro i j k hij hjk
    fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;> fin_cases k <;>
      (try (exfalso; revert hjk; decide)) <;> first
      | exact p1_c_0_1_2 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_1_3 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_1_4 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_1_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_1_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_2_3 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_2_4 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_2_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_2_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_3_4 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_3_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_3_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_4_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_4_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_0_5_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_2_3 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_2_4 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_2_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_2_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_3_4 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_3_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_3_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_4_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_4_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_1_5_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_2_3_4 ξ w h12 h23 hlin hw D hD
      | exact p1_c_2_3_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_2_3_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_2_4_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_2_4_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_2_5_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_3_4_5 ξ w h12 h23 hlin hw D hD
      | exact p1_c_3_4_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_3_5_6 ξ w h12 h23 hlin hw D hD
      | exact p1_c_4_5_6 ξ w h12 h23 hlin hw D hD
  have key := antisym_extend D
    (fun i j k => by
      have : ∑ m, w m * psiR m j i k = - ∑ m, w m * psiR m i j k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun m _ => by rw [psiR_s12 m i j k]; ring)
      rw [hD, hD, h12 i j k, this]; ring)
    (fun i j k => by
      have : ∑ m, w m * psiR m i k j = - ∑ m, w m * psiR m i j k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl (fun m _ => by rw [psiR_s23 m i j k]; ring)
      rw [hD, hD, h23 i j k, this]; ring)
    hc i j k
  rw [hD] at key
  simp only [← hw]
  linarith

end Alg
end NearlyParallel
end EinsteinSmallDiameter
