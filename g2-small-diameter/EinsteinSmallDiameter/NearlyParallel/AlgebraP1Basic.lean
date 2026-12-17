import EinsteinSmallDiameter.NearlyParallel.AlgebraDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
/-!
# P1 helpers: antisymmetry extension and expanded identities

Generated helper lemmas (exact rational certificates found by a script) for
`EinsteinSmallDiameter/NearlyParallel/Algebra.lean`; all statements are about real arrays indexed
by `Fin 7` and the coefficient tables `phiR`, `psiR` of `AlgebraDefs.lean`.
-/

namespace EinsteinSmallDiameter
namespace NearlyParallel
namespace Alg

open G2

/-- `psiR` is antisymmetric under swapping the 2nd and 3rd slots. -/
theorem psiR_s12 (a b c d : Fin 7) : psiR a c b d = - psiR a b c d := by
  have h := G2.psiC_swap₁₂ a b c d
  simp only [psiR]; rw [h]; push_cast; ring

/-- `psiR` is antisymmetric under swapping the 3rd and 4th slots. -/
theorem psiR_s23 (a b c d : Fin 7) : psiR a b d c = - psiR a b c d := by
  have h := G2.psiC_swap₂₃ a b c d
  simp only [psiR]; rw [h]; push_cast; ring

/-- A three-index array which is antisymmetric in its first two and last two slots and vanishes
at strictly increasing triples vanishes everywhere. -/
theorem antisym_extend (D : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (h12 : ∀ i j k, D j i k = -D i j k) (h23 : ∀ i j k, D i k j = -D i j k)
    (hc : ∀ i j k, i < j → j < k → D i j k = 0) (i j k : Fin 7) : D i j k = 0 := by
  rcases lt_trichotomy i j with hij | hij | hij
  · rcases lt_trichotomy j k with hjk | hjk | hjk
    · exact hc i j k hij hjk
    · subst hjk; linarith [h23 i j j]
    · rcases lt_trichotomy i k with hik | hik | hik
      · linarith [h23 i j k, hc i k j hik hjk]
      · subst hik; linarith [h23 i j i, h12 i i j, h23 i i j]
      · linarith [h23 i j k, h12 k i j, h12 i k j, hc k i j hik hij]
  · subst hij; linarith [h12 i i k]
  · rcases lt_trichotomy i k with hik | hik | hik
    · linarith [h12 i j k, hc j i k hij hik]
    · subst hik; linarith [h12 i j i, h23 j i i, h12 j i i, h23 i j i]
    · rcases lt_trichotomy j k with hjk | hjk | hjk
      · linarith [h12 i j k, h23 j i k, h23 j k i, hc j k i hjk hik]
      · subst hjk; linarith [h23 i j j]
      · linarith [h12 i j k, h23 j i k, h12 j k i, h12 k j i, hc k j i hjk hij]

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{0pqr}` written out (24 terms). -/
theorem p1_psi_0 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 0 p q r = (-1 : ℝ) * ξ 1 2 5 + (-1 : ℝ) * ξ 1 3 4 + (1 : ℝ) * ξ 1 4 3 + (1 : ℝ) * ξ 1 5 2 + (1 : ℝ) * ξ 2 1 5 + (1 : ℝ) * ξ 2 3 6 + (-1 : ℝ) * ξ 2 5 1 + (-1 : ℝ) * ξ 2 6 3 + (1 : ℝ) * ξ 3 1 4 + (-1 : ℝ) * ξ 3 2 6 + (-1 : ℝ) * ξ 3 4 1 + (1 : ℝ) * ξ 3 6 2 + (-1 : ℝ) * ξ 4 1 3 + (1 : ℝ) * ξ 4 3 1 + (1 : ℝ) * ξ 4 5 6 + (-1 : ℝ) * ξ 4 6 5 + (-1 : ℝ) * ξ 5 1 2 + (1 : ℝ) * ξ 5 2 1 + (-1 : ℝ) * ξ 5 4 6 + (1 : ℝ) * ξ 5 6 4 + (1 : ℝ) * ξ 6 2 3 + (-1 : ℝ) * ξ 6 3 2 + (1 : ℝ) * ξ 6 4 5 + (-1 : ℝ) * ξ 6 5 4 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{1pqr}` written out (24 terms). -/
theorem p1_psi_1 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 1 p q r = (1 : ℝ) * ξ 0 2 5 + (1 : ℝ) * ξ 0 3 4 + (-1 : ℝ) * ξ 0 4 3 + (-1 : ℝ) * ξ 0 5 2 + (-1 : ℝ) * ξ 2 0 5 + (1 : ℝ) * ξ 2 4 6 + (1 : ℝ) * ξ 2 5 0 + (-1 : ℝ) * ξ 2 6 4 + (-1 : ℝ) * ξ 3 0 4 + (1 : ℝ) * ξ 3 4 0 + (-1 : ℝ) * ξ 3 5 6 + (1 : ℝ) * ξ 3 6 5 + (1 : ℝ) * ξ 4 0 3 + (-1 : ℝ) * ξ 4 2 6 + (-1 : ℝ) * ξ 4 3 0 + (1 : ℝ) * ξ 4 6 2 + (1 : ℝ) * ξ 5 0 2 + (-1 : ℝ) * ξ 5 2 0 + (1 : ℝ) * ξ 5 3 6 + (-1 : ℝ) * ξ 5 6 3 + (1 : ℝ) * ξ 6 2 4 + (-1 : ℝ) * ξ 6 3 5 + (-1 : ℝ) * ξ 6 4 2 + (1 : ℝ) * ξ 6 5 3 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{2pqr}` written out (24 terms). -/
theorem p1_psi_2 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 2 p q r = (-1 : ℝ) * ξ 0 1 5 + (-1 : ℝ) * ξ 0 3 6 + (1 : ℝ) * ξ 0 5 1 + (1 : ℝ) * ξ 0 6 3 + (1 : ℝ) * ξ 1 0 5 + (-1 : ℝ) * ξ 1 4 6 + (-1 : ℝ) * ξ 1 5 0 + (1 : ℝ) * ξ 1 6 4 + (1 : ℝ) * ξ 3 0 6 + (1 : ℝ) * ξ 3 4 5 + (-1 : ℝ) * ξ 3 5 4 + (-1 : ℝ) * ξ 3 6 0 + (1 : ℝ) * ξ 4 1 6 + (-1 : ℝ) * ξ 4 3 5 + (1 : ℝ) * ξ 4 5 3 + (-1 : ℝ) * ξ 4 6 1 + (-1 : ℝ) * ξ 5 0 1 + (1 : ℝ) * ξ 5 1 0 + (1 : ℝ) * ξ 5 3 4 + (-1 : ℝ) * ξ 5 4 3 + (-1 : ℝ) * ξ 6 0 3 + (-1 : ℝ) * ξ 6 1 4 + (1 : ℝ) * ξ 6 3 0 + (1 : ℝ) * ξ 6 4 1 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{3pqr}` written out (24 terms). -/
theorem p1_psi_3 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 3 p q r = (-1 : ℝ) * ξ 0 1 4 + (1 : ℝ) * ξ 0 2 6 + (1 : ℝ) * ξ 0 4 1 + (-1 : ℝ) * ξ 0 6 2 + (1 : ℝ) * ξ 1 0 4 + (-1 : ℝ) * ξ 1 4 0 + (1 : ℝ) * ξ 1 5 6 + (-1 : ℝ) * ξ 1 6 5 + (-1 : ℝ) * ξ 2 0 6 + (-1 : ℝ) * ξ 2 4 5 + (1 : ℝ) * ξ 2 5 4 + (1 : ℝ) * ξ 2 6 0 + (-1 : ℝ) * ξ 4 0 1 + (1 : ℝ) * ξ 4 1 0 + (1 : ℝ) * ξ 4 2 5 + (-1 : ℝ) * ξ 4 5 2 + (-1 : ℝ) * ξ 5 1 6 + (-1 : ℝ) * ξ 5 2 4 + (1 : ℝ) * ξ 5 4 2 + (1 : ℝ) * ξ 5 6 1 + (1 : ℝ) * ξ 6 0 2 + (1 : ℝ) * ξ 6 1 5 + (-1 : ℝ) * ξ 6 2 0 + (-1 : ℝ) * ξ 6 5 1 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{4pqr}` written out (24 terms). -/
theorem p1_psi_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 4 p q r = (1 : ℝ) * ξ 0 1 3 + (-1 : ℝ) * ξ 0 3 1 + (-1 : ℝ) * ξ 0 5 6 + (1 : ℝ) * ξ 0 6 5 + (-1 : ℝ) * ξ 1 0 3 + (1 : ℝ) * ξ 1 2 6 + (1 : ℝ) * ξ 1 3 0 + (-1 : ℝ) * ξ 1 6 2 + (-1 : ℝ) * ξ 2 1 6 + (1 : ℝ) * ξ 2 3 5 + (-1 : ℝ) * ξ 2 5 3 + (1 : ℝ) * ξ 2 6 1 + (1 : ℝ) * ξ 3 0 1 + (-1 : ℝ) * ξ 3 1 0 + (-1 : ℝ) * ξ 3 2 5 + (1 : ℝ) * ξ 3 5 2 + (1 : ℝ) * ξ 5 0 6 + (1 : ℝ) * ξ 5 2 3 + (-1 : ℝ) * ξ 5 3 2 + (-1 : ℝ) * ξ 5 6 0 + (-1 : ℝ) * ξ 6 0 5 + (1 : ℝ) * ξ 6 1 2 + (-1 : ℝ) * ξ 6 2 1 + (1 : ℝ) * ξ 6 5 0 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{5pqr}` written out (24 terms). -/
theorem p1_psi_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 5 p q r = (1 : ℝ) * ξ 0 1 2 + (-1 : ℝ) * ξ 0 2 1 + (1 : ℝ) * ξ 0 4 6 + (-1 : ℝ) * ξ 0 6 4 + (-1 : ℝ) * ξ 1 0 2 + (1 : ℝ) * ξ 1 2 0 + (-1 : ℝ) * ξ 1 3 6 + (1 : ℝ) * ξ 1 6 3 + (1 : ℝ) * ξ 2 0 1 + (-1 : ℝ) * ξ 2 1 0 + (-1 : ℝ) * ξ 2 3 4 + (1 : ℝ) * ξ 2 4 3 + (1 : ℝ) * ξ 3 1 6 + (1 : ℝ) * ξ 3 2 4 + (-1 : ℝ) * ξ 3 4 2 + (-1 : ℝ) * ξ 3 6 1 + (-1 : ℝ) * ξ 4 0 6 + (-1 : ℝ) * ξ 4 2 3 + (1 : ℝ) * ξ 4 3 2 + (1 : ℝ) * ξ 4 6 0 + (1 : ℝ) * ξ 6 0 4 + (-1 : ℝ) * ξ 6 1 3 + (1 : ℝ) * ξ 6 3 1 + (-1 : ℝ) * ξ 6 4 0 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the contraction `∑ ξ_{pqr} ψ_{6pqr}` written out (24 terms). -/
theorem p1_psi_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ) :
    ∑ p, ∑ q, ∑ r, ξ p q r * psiR 6 p q r = (-1 : ℝ) * ξ 0 2 3 + (1 : ℝ) * ξ 0 3 2 + (-1 : ℝ) * ξ 0 4 5 + (1 : ℝ) * ξ 0 5 4 + (-1 : ℝ) * ξ 1 2 4 + (1 : ℝ) * ξ 1 3 5 + (1 : ℝ) * ξ 1 4 2 + (-1 : ℝ) * ξ 1 5 3 + (1 : ℝ) * ξ 2 0 3 + (1 : ℝ) * ξ 2 1 4 + (-1 : ℝ) * ξ 2 3 0 + (-1 : ℝ) * ξ 2 4 1 + (-1 : ℝ) * ξ 3 0 2 + (-1 : ℝ) * ξ 3 1 5 + (1 : ℝ) * ξ 3 2 0 + (1 : ℝ) * ξ 3 5 1 + (1 : ℝ) * ξ 4 0 5 + (-1 : ℝ) * ξ 4 1 2 + (1 : ℝ) * ξ 4 2 1 + (-1 : ℝ) * ξ 4 5 0 + (-1 : ℝ) * ξ 5 0 4 + (1 : ℝ) * ξ 5 1 3 + (-1 : ℝ) * ξ 5 3 1 + (1 : ℝ) * ξ 5 4 0 := by
  simp [Fin.sum_univ_seven, psiR, psiC, psiRow0, psiRow1, psiRow2, psiRow3, psiRow4, psiRow5, psiRow6]; ring

/-- Helper: the linearised identity `hlin 0 0` written out. -/
theorem p1_lin_0_0 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-2 : ℝ) * ξ 0 1 6 + (-2 : ℝ) * ξ 0 2 4 + (2 : ℝ) * ξ 0 3 5 + (2 : ℝ) * ξ 0 4 2 + (-2 : ℝ) * ξ 0 5 3 + (2 : ℝ) * ξ 0 6 1 = 0 := by
  have h := hlin 0 0
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 0 1` written out. -/
theorem p1_lin_0_1 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 0 0 6 + (1 : ℝ) * ξ 0 2 3 + (-1 : ℝ) * ξ 0 3 2 + (1 : ℝ) * ξ 0 4 5 + (-1 : ℝ) * ξ 0 5 4 + (-1 : ℝ) * ξ 0 6 0 + (-1 : ℝ) * ξ 1 1 6 + (-1 : ℝ) * ξ 1 2 4 + (1 : ℝ) * ξ 1 3 5 + (1 : ℝ) * ξ 1 4 2 + (-1 : ℝ) * ξ 1 5 3 + (1 : ℝ) * ξ 1 6 1 = 0 := by
  have h := hlin 0 1
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 0 2` written out. -/
theorem p1_lin_0_2 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 0 0 4 + (-1 : ℝ) * ξ 0 1 3 + (1 : ℝ) * ξ 0 3 1 + (-1 : ℝ) * ξ 0 4 0 + (1 : ℝ) * ξ 0 5 6 + (-1 : ℝ) * ξ 0 6 5 + (-1 : ℝ) * ξ 2 1 6 + (-1 : ℝ) * ξ 2 2 4 + (1 : ℝ) * ξ 2 3 5 + (1 : ℝ) * ξ 2 4 2 + (-1 : ℝ) * ξ 2 5 3 + (1 : ℝ) * ξ 2 6 1 = 0 := by
  have h := hlin 0 2
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 0 3` written out. -/
theorem p1_lin_0_3 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 0 0 5 + (1 : ℝ) * ξ 0 1 2 + (-1 : ℝ) * ξ 0 2 1 + (1 : ℝ) * ξ 0 4 6 + (1 : ℝ) * ξ 0 5 0 + (-1 : ℝ) * ξ 0 6 4 + (-1 : ℝ) * ξ 3 1 6 + (-1 : ℝ) * ξ 3 2 4 + (1 : ℝ) * ξ 3 3 5 + (1 : ℝ) * ξ 3 4 2 + (-1 : ℝ) * ξ 3 5 3 + (1 : ℝ) * ξ 3 6 1 = 0 := by
  have h := hlin 0 3
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 0 4` written out. -/
theorem p1_lin_0_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 0 0 2 + (-1 : ℝ) * ξ 0 1 5 + (1 : ℝ) * ξ 0 2 0 + (-1 : ℝ) * ξ 0 3 6 + (1 : ℝ) * ξ 0 5 1 + (1 : ℝ) * ξ 0 6 3 + (-1 : ℝ) * ξ 4 1 6 + (-1 : ℝ) * ξ 4 2 4 + (1 : ℝ) * ξ 4 3 5 + (1 : ℝ) * ξ 4 4 2 + (-1 : ℝ) * ξ 4 5 3 + (1 : ℝ) * ξ 4 6 1 = 0 := by
  have h := hlin 0 4
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 0 5` written out. -/
theorem p1_lin_0_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 0 0 3 + (1 : ℝ) * ξ 0 1 4 + (-1 : ℝ) * ξ 0 2 6 + (-1 : ℝ) * ξ 0 3 0 + (-1 : ℝ) * ξ 0 4 1 + (1 : ℝ) * ξ 0 6 2 + (-1 : ℝ) * ξ 5 1 6 + (-1 : ℝ) * ξ 5 2 4 + (1 : ℝ) * ξ 5 3 5 + (1 : ℝ) * ξ 5 4 2 + (-1 : ℝ) * ξ 5 5 3 + (1 : ℝ) * ξ 5 6 1 = 0 := by
  have h := hlin 0 5
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 0 6` written out. -/
theorem p1_lin_0_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 0 0 1 + (1 : ℝ) * ξ 0 1 0 + (1 : ℝ) * ξ 0 2 5 + (1 : ℝ) * ξ 0 3 4 + (-1 : ℝ) * ξ 0 4 3 + (-1 : ℝ) * ξ 0 5 2 + (-1 : ℝ) * ξ 6 1 6 + (-1 : ℝ) * ξ 6 2 4 + (1 : ℝ) * ξ 6 3 5 + (1 : ℝ) * ξ 6 4 2 + (-1 : ℝ) * ξ 6 5 3 + (1 : ℝ) * ξ 6 6 1 = 0 := by
  have h := hlin 0 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 1 1` written out. -/
theorem p1_lin_1_1 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (2 : ℝ) * ξ 1 0 6 + (2 : ℝ) * ξ 1 2 3 + (-2 : ℝ) * ξ 1 3 2 + (2 : ℝ) * ξ 1 4 5 + (-2 : ℝ) * ξ 1 5 4 + (-2 : ℝ) * ξ 1 6 0 = 0 := by
  have h := hlin 1 1
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 1 2` written out. -/
theorem p1_lin_1_2 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 1 0 4 + (-1 : ℝ) * ξ 1 1 3 + (1 : ℝ) * ξ 1 3 1 + (-1 : ℝ) * ξ 1 4 0 + (1 : ℝ) * ξ 1 5 6 + (-1 : ℝ) * ξ 1 6 5 + (1 : ℝ) * ξ 2 0 6 + (1 : ℝ) * ξ 2 2 3 + (-1 : ℝ) * ξ 2 3 2 + (1 : ℝ) * ξ 2 4 5 + (-1 : ℝ) * ξ 2 5 4 + (-1 : ℝ) * ξ 2 6 0 = 0 := by
  have h := hlin 1 2
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 1 3` written out. -/
theorem p1_lin_1_3 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 1 0 5 + (1 : ℝ) * ξ 1 1 2 + (-1 : ℝ) * ξ 1 2 1 + (1 : ℝ) * ξ 1 4 6 + (1 : ℝ) * ξ 1 5 0 + (-1 : ℝ) * ξ 1 6 4 + (1 : ℝ) * ξ 3 0 6 + (1 : ℝ) * ξ 3 2 3 + (-1 : ℝ) * ξ 3 3 2 + (1 : ℝ) * ξ 3 4 5 + (-1 : ℝ) * ξ 3 5 4 + (-1 : ℝ) * ξ 3 6 0 = 0 := by
  have h := hlin 1 3
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 1 4` written out. -/
theorem p1_lin_1_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 1 0 2 + (-1 : ℝ) * ξ 1 1 5 + (1 : ℝ) * ξ 1 2 0 + (-1 : ℝ) * ξ 1 3 6 + (1 : ℝ) * ξ 1 5 1 + (1 : ℝ) * ξ 1 6 3 + (1 : ℝ) * ξ 4 0 6 + (1 : ℝ) * ξ 4 2 3 + (-1 : ℝ) * ξ 4 3 2 + (1 : ℝ) * ξ 4 4 5 + (-1 : ℝ) * ξ 4 5 4 + (-1 : ℝ) * ξ 4 6 0 = 0 := by
  have h := hlin 1 4
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 1 5` written out. -/
theorem p1_lin_1_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 1 0 3 + (1 : ℝ) * ξ 1 1 4 + (-1 : ℝ) * ξ 1 2 6 + (-1 : ℝ) * ξ 1 3 0 + (-1 : ℝ) * ξ 1 4 1 + (1 : ℝ) * ξ 1 6 2 + (1 : ℝ) * ξ 5 0 6 + (1 : ℝ) * ξ 5 2 3 + (-1 : ℝ) * ξ 5 3 2 + (1 : ℝ) * ξ 5 4 5 + (-1 : ℝ) * ξ 5 5 4 + (-1 : ℝ) * ξ 5 6 0 = 0 := by
  have h := hlin 1 5
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 1 6` written out. -/
theorem p1_lin_1_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 1 0 1 + (1 : ℝ) * ξ 1 1 0 + (1 : ℝ) * ξ 1 2 5 + (1 : ℝ) * ξ 1 3 4 + (-1 : ℝ) * ξ 1 4 3 + (-1 : ℝ) * ξ 1 5 2 + (1 : ℝ) * ξ 6 0 6 + (1 : ℝ) * ξ 6 2 3 + (-1 : ℝ) * ξ 6 3 2 + (1 : ℝ) * ξ 6 4 5 + (-1 : ℝ) * ξ 6 5 4 + (-1 : ℝ) * ξ 6 6 0 = 0 := by
  have h := hlin 1 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 2 2` written out. -/
theorem p1_lin_2_2 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (2 : ℝ) * ξ 2 0 4 + (-2 : ℝ) * ξ 2 1 3 + (2 : ℝ) * ξ 2 3 1 + (-2 : ℝ) * ξ 2 4 0 + (2 : ℝ) * ξ 2 5 6 + (-2 : ℝ) * ξ 2 6 5 = 0 := by
  have h := hlin 2 2
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 2 3` written out. -/
theorem p1_lin_2_3 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 2 0 5 + (1 : ℝ) * ξ 2 1 2 + (-1 : ℝ) * ξ 2 2 1 + (1 : ℝ) * ξ 2 4 6 + (1 : ℝ) * ξ 2 5 0 + (-1 : ℝ) * ξ 2 6 4 + (1 : ℝ) * ξ 3 0 4 + (-1 : ℝ) * ξ 3 1 3 + (1 : ℝ) * ξ 3 3 1 + (-1 : ℝ) * ξ 3 4 0 + (1 : ℝ) * ξ 3 5 6 + (-1 : ℝ) * ξ 3 6 5 = 0 := by
  have h := hlin 2 3
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 2 4` written out. -/
theorem p1_lin_2_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 2 0 2 + (-1 : ℝ) * ξ 2 1 5 + (1 : ℝ) * ξ 2 2 0 + (-1 : ℝ) * ξ 2 3 6 + (1 : ℝ) * ξ 2 5 1 + (1 : ℝ) * ξ 2 6 3 + (1 : ℝ) * ξ 4 0 4 + (-1 : ℝ) * ξ 4 1 3 + (1 : ℝ) * ξ 4 3 1 + (-1 : ℝ) * ξ 4 4 0 + (1 : ℝ) * ξ 4 5 6 + (-1 : ℝ) * ξ 4 6 5 = 0 := by
  have h := hlin 2 4
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 2 5` written out. -/
theorem p1_lin_2_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 2 0 3 + (1 : ℝ) * ξ 2 1 4 + (-1 : ℝ) * ξ 2 2 6 + (-1 : ℝ) * ξ 2 3 0 + (-1 : ℝ) * ξ 2 4 1 + (1 : ℝ) * ξ 2 6 2 + (1 : ℝ) * ξ 5 0 4 + (-1 : ℝ) * ξ 5 1 3 + (1 : ℝ) * ξ 5 3 1 + (-1 : ℝ) * ξ 5 4 0 + (1 : ℝ) * ξ 5 5 6 + (-1 : ℝ) * ξ 5 6 5 = 0 := by
  have h := hlin 2 5
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 2 6` written out. -/
theorem p1_lin_2_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 2 0 1 + (1 : ℝ) * ξ 2 1 0 + (1 : ℝ) * ξ 2 2 5 + (1 : ℝ) * ξ 2 3 4 + (-1 : ℝ) * ξ 2 4 3 + (-1 : ℝ) * ξ 2 5 2 + (1 : ℝ) * ξ 6 0 4 + (-1 : ℝ) * ξ 6 1 3 + (1 : ℝ) * ξ 6 3 1 + (-1 : ℝ) * ξ 6 4 0 + (1 : ℝ) * ξ 6 5 6 + (-1 : ℝ) * ξ 6 6 5 = 0 := by
  have h := hlin 2 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 3 3` written out. -/
theorem p1_lin_3_3 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-2 : ℝ) * ξ 3 0 5 + (2 : ℝ) * ξ 3 1 2 + (-2 : ℝ) * ξ 3 2 1 + (2 : ℝ) * ξ 3 4 6 + (2 : ℝ) * ξ 3 5 0 + (-2 : ℝ) * ξ 3 6 4 = 0 := by
  have h := hlin 3 3
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 3 4` written out. -/
theorem p1_lin_3_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 3 0 2 + (-1 : ℝ) * ξ 3 1 5 + (1 : ℝ) * ξ 3 2 0 + (-1 : ℝ) * ξ 3 3 6 + (1 : ℝ) * ξ 3 5 1 + (1 : ℝ) * ξ 3 6 3 + (-1 : ℝ) * ξ 4 0 5 + (1 : ℝ) * ξ 4 1 2 + (-1 : ℝ) * ξ 4 2 1 + (1 : ℝ) * ξ 4 4 6 + (1 : ℝ) * ξ 4 5 0 + (-1 : ℝ) * ξ 4 6 4 = 0 := by
  have h := hlin 3 4
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 3 5` written out. -/
theorem p1_lin_3_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 3 0 3 + (1 : ℝ) * ξ 3 1 4 + (-1 : ℝ) * ξ 3 2 6 + (-1 : ℝ) * ξ 3 3 0 + (-1 : ℝ) * ξ 3 4 1 + (1 : ℝ) * ξ 3 6 2 + (-1 : ℝ) * ξ 5 0 5 + (1 : ℝ) * ξ 5 1 2 + (-1 : ℝ) * ξ 5 2 1 + (1 : ℝ) * ξ 5 4 6 + (1 : ℝ) * ξ 5 5 0 + (-1 : ℝ) * ξ 5 6 4 = 0 := by
  have h := hlin 3 5
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 3 6` written out. -/
theorem p1_lin_3_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 3 0 1 + (1 : ℝ) * ξ 3 1 0 + (1 : ℝ) * ξ 3 2 5 + (1 : ℝ) * ξ 3 3 4 + (-1 : ℝ) * ξ 3 4 3 + (-1 : ℝ) * ξ 3 5 2 + (-1 : ℝ) * ξ 6 0 5 + (1 : ℝ) * ξ 6 1 2 + (-1 : ℝ) * ξ 6 2 1 + (1 : ℝ) * ξ 6 4 6 + (1 : ℝ) * ξ 6 5 0 + (-1 : ℝ) * ξ 6 6 4 = 0 := by
  have h := hlin 3 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 4 4` written out. -/
theorem p1_lin_4_4 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-2 : ℝ) * ξ 4 0 2 + (-2 : ℝ) * ξ 4 1 5 + (2 : ℝ) * ξ 4 2 0 + (-2 : ℝ) * ξ 4 3 6 + (2 : ℝ) * ξ 4 5 1 + (2 : ℝ) * ξ 4 6 3 = 0 := by
  have h := hlin 4 4
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 4 5` written out. -/
theorem p1_lin_4_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (1 : ℝ) * ξ 4 0 3 + (1 : ℝ) * ξ 4 1 4 + (-1 : ℝ) * ξ 4 2 6 + (-1 : ℝ) * ξ 4 3 0 + (-1 : ℝ) * ξ 4 4 1 + (1 : ℝ) * ξ 4 6 2 + (-1 : ℝ) * ξ 5 0 2 + (-1 : ℝ) * ξ 5 1 5 + (1 : ℝ) * ξ 5 2 0 + (-1 : ℝ) * ξ 5 3 6 + (1 : ℝ) * ξ 5 5 1 + (1 : ℝ) * ξ 5 6 3 = 0 := by
  have h := hlin 4 5
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 4 6` written out. -/
theorem p1_lin_4_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 4 0 1 + (1 : ℝ) * ξ 4 1 0 + (1 : ℝ) * ξ 4 2 5 + (1 : ℝ) * ξ 4 3 4 + (-1 : ℝ) * ξ 4 4 3 + (-1 : ℝ) * ξ 4 5 2 + (-1 : ℝ) * ξ 6 0 2 + (-1 : ℝ) * ξ 6 1 5 + (1 : ℝ) * ξ 6 2 0 + (-1 : ℝ) * ξ 6 3 6 + (1 : ℝ) * ξ 6 5 1 + (1 : ℝ) * ξ 6 6 3 = 0 := by
  have h := hlin 4 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 5 5` written out. -/
theorem p1_lin_5_5 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (2 : ℝ) * ξ 5 0 3 + (2 : ℝ) * ξ 5 1 4 + (-2 : ℝ) * ξ 5 2 6 + (-2 : ℝ) * ξ 5 3 0 + (-2 : ℝ) * ξ 5 4 1 + (2 : ℝ) * ξ 5 6 2 = 0 := by
  have h := hlin 5 5
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 5 6` written out. -/
theorem p1_lin_5_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-1 : ℝ) * ξ 5 0 1 + (1 : ℝ) * ξ 5 1 0 + (1 : ℝ) * ξ 5 2 5 + (1 : ℝ) * ξ 5 3 4 + (-1 : ℝ) * ξ 5 4 3 + (-1 : ℝ) * ξ 5 5 2 + (1 : ℝ) * ξ 6 0 3 + (1 : ℝ) * ξ 6 1 4 + (-1 : ℝ) * ξ 6 2 6 + (-1 : ℝ) * ξ 6 3 0 + (-1 : ℝ) * ξ 6 4 1 + (1 : ℝ) * ξ 6 6 2 = 0 := by
  have h := hlin 5 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

/-- Helper: the linearised identity `hlin 6 6` written out. -/
theorem p1_lin_6_6 (ξ : Fin 7 → Fin 7 → Fin 7 → ℝ)
    (hlin : ∀ a c, ∑ k, ∑ l, (ξ a k l * phiR c k l + phiR a k l * ξ c k l) = 0) :
    (-2 : ℝ) * ξ 6 0 1 + (2 : ℝ) * ξ 6 1 0 + (2 : ℝ) * ξ 6 2 5 + (2 : ℝ) * ξ 6 3 4 + (-2 : ℝ) * ξ 6 4 3 + (-2 : ℝ) * ξ 6 5 2 = 0 := by
  have h := hlin 6 6
  simp [Fin.sum_univ_seven, phiR, phiC] at h
  linarith

end Alg
end NearlyParallel
end EinsteinSmallDiameter
