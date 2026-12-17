import EinsteinSmallDiameter.AHClassical.Defs

/-!
# The algebra `(M_l + ⋆M_l)/2 = S_l` (pure real arithmetic)
-/

namespace EinsteinSmallDiameter.AHClassical.TransferEcAux2

open EinsteinSmallDiameter.AHClassical

/-- If `st` is antisymmetric and satisfies the six star identities with `s = −1` against the values
`B a b = ∑ R_l (M_l)_ab`, then `(B + st)/2 = ∑ R_l (S_l)_ab`. -/
theorem alg (R : Fin 3 → ℝ) (t : ℝ) (st : Fin 4 → Fin 4 → ℝ) (hanti : ∀ a b, st a b = -st b a)
    (h01 : st 0 1 = -1 * ∑ l, R l * Mstd l t 2 3) (h02 : st 0 2 = -1 * ∑ l, R l * Mstd l t 3 1)
    (h03 : st 0 3 = -1 * ∑ l, R l * Mstd l t 1 2) (h23 : st 2 3 = -1 * ∑ l, R l * Mstd l t 0 1)
    (h31 : st 3 1 = -1 * ∑ l, R l * Mstd l t 0 2) (h12 : st 1 2 = -1 * ∑ l, R l * Mstd l t 0 3)
    (a b : Fin 4) :
    2⁻¹ * (∑ l, R l * Mstd l t a b + st a b) = ∑ l, R l * Sstd l a b := by
  have h10 := hanti 1 0
  have h20 := hanti 2 0
  have h30 := hanti 3 0
  have h32 := hanti 3 2
  have h13 := hanti 1 3
  have h21 := hanti 2 1
  have h00 := hanti 0 0
  have h11 := hanti 1 1
  have h22 := hanti 2 2
  have h33 := hanti 3 3
  simp only [Fin.sum_univ_three, Mstd, unitAlt] at h01 h02 h03 h23 h31 h12
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, Mstd, Sstd, unitAlt] at h01 h02 h03 h23 h31 h12 h10 h20 h30 h32 h13 h21 h00 h11 h22 h33 ⊢ <;>
    linarith

end EinsteinSmallDiameter.AHClassical.TransferEcAux2
