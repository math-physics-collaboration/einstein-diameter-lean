import EinsteinSmallDiameter.Approx.ExtGammaMatchAux30

/-!
# `ExtGammaMatchAux31`: evaluation of `oc`-expressions on basis vectors, and equality of
three-forms of `ℝ⁷` from their values on sorted basis triples
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace EGM9

open Construction Existence Nil AHEndModel Models ShellReduceAux Phi1RR2 EndDefs

theorem oc_e (c : Fin 7 → ℝ) (b : Fin 7) : oc c ![E7.e b] = c b := by
  simp [oc, tfm, ContinuousAlternatingMap.sum_apply]

theorem ev11 (p q : Fin 7 → ℝ) (a b : Fin 7) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 1) (oc p) (oc q) ![E7.e a, E7.e b] = p a * q b - p b * q a := by
  rw [ContinuousAlternatingMap.wedge_apply_one_one, oc_e, oc_e, oc_e, oc_e]

theorem ev2 (Q : Fin 7 → Fin 7 → ℝ) (a b : Fin 7) : oc2 Q ![E7.e a, E7.e b] = Q a b - Q b a := by
  simp only [oc2, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have : ∀ i j : Fin 7, (ContinuousAlternatingMap.wedge (tfm i) (tfm j) : Alt 2) ![E7.e a, E7.e b] =
      (if i = a then 1 else 0) * (if j = b then 1 else 0) - (if i = b then 1 else 0) * (if j = a then 1 else 0) := by
    intro i j
    rw [ContinuousAlternatingMap.wedge_apply_one_one]
    simp [tfm]
  simp only [this]
  simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq]

theorem ev3 (p : Fin 7 → ℝ) (ψ : Alt 2) (a b c : Fin 7) :
    ContinuousAlternatingMap.wedge (k := 1) (l := 2) (oc p) ψ ![E7.e a, E7.e b, E7.e c] =
      p a * ψ ![E7.e b, E7.e c] - p b * ψ ![E7.e a, E7.e c] + p c * ψ ![E7.e a, E7.e b] := by
  rw [wedge12_apply, oc_e, oc_e, oc_e]

/-- two three-forms of `ℝ⁷` agreeing on sorted basis triples are equal. -/
theorem alt3_ext7 (η η' : Alt 3)
    (h : ∀ a b c : Fin 7, a < b → b < c → η ![E7.e a, E7.e b, E7.e c] = η' ![E7.e a, E7.e b, E7.e c]) : η = η' := by
  have zero : ∀ (θ : Alt 3) (a b c : Fin 7), (a = b ∨ b = c ∨ a = c) → θ ![E7.e a, E7.e b, E7.e c] = 0 := by
    intro θ a b c hh
    rcases hh with rfl | rfl | rfl
    · exact θ.map_eq_zero_of_eq ![E7.e a, E7.e a, E7.e c] (i := 0) (j := 1) rfl (by decide)
    · exact θ.map_eq_zero_of_eq ![E7.e a, E7.e b, E7.e b] (i := 1) (j := 2) rfl (by decide)
    · exact θ.map_eq_zero_of_eq ![E7.e a, E7.e b, E7.e a] (i := 0) (j := 2) rfl (by decide)
  have six := fun (θ : Alt 3) (x y z : E7) => ExtGammaMatch.alt3_six θ x y z
  apply Phi1RRAux.altEv_inj
  funext t
  have ht : (fun i ↦ E7.e (t i)) = ![E7.e (t 0), E7.e (t 1), E7.e (t 2)] := by
    funext i; fin_cases i <;> rfl
  show η (fun i ↦ E7.e (t i)) = η' (fun i ↦ E7.e (t i))
  rw [ht]
  generalize t 0 = a
  generalize t 1 = b
  generalize t 2 = c
  have key : ∀ x y z : Fin 7, x < y → y < z → (η ![E7.e y, E7.e x, E7.e z] = η' ![E7.e y, E7.e x, E7.e z]) ∧
      (η ![E7.e x, E7.e z, E7.e y] = η' ![E7.e x, E7.e z, E7.e y]) ∧
      (η ![E7.e y, E7.e z, E7.e x] = η' ![E7.e y, E7.e z, E7.e x]) ∧
      (η ![E7.e z, E7.e x, E7.e y] = η' ![E7.e z, E7.e x, E7.e y]) ∧
      (η ![E7.e z, E7.e y, E7.e x] = η' ![E7.e z, E7.e y, E7.e x]) := by
    intro x y z hxy hyz
    have h0 := h x y z hxy hyz
    obtain ⟨a1, a2, a3, a4, a5⟩ := six η (E7.e x) (E7.e y) (E7.e z)
    obtain ⟨b1, b2, b3, b4, b5⟩ := six η' (E7.e x) (E7.e y) (E7.e z)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  by_cases hab : a = b
  · rw [zero η a b c (Or.inl hab), zero η' a b c (Or.inl hab)]
  by_cases hbc : b = c
  · rw [zero η a b c (Or.inr (Or.inl hbc)), zero η' a b c (Or.inr (Or.inl hbc))]
  by_cases hac : a = c
  · rw [zero η a b c (Or.inr (Or.inr hac)), zero η' a b c (Or.inr (Or.inr hac))]
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2 <;>
    rcases lt_or_gt_of_ne hac with h3 | h3
  · exact h a b c h1 h2
  · exact absurd (h1.trans h2) (not_lt_of_gt h3)
  · exact (key a c b h3 h2).2.1
  · exact (key c a b h3 h1).2.2.1
  · exact (key b a c h1 h3).1
  · exact (key b c a h2 h3).2.2.2.1
  · exact absurd h3 (not_lt_of_gt (h2.trans h1))
  · exact (key c b a h2 h1).2.2.2.2

end EGM9
end Approx
end EinsteinSmallDiameter
