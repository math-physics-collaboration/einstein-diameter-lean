import EinsteinSmallDiameter.Existence.Pointwise
import TauCeti.Analysis.Normed.Module.Alternating.Wedge.Specializations
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Pointwise algebra for the core model form `φ_N`

* `quat_core`: two anticommuting skew `4 × 4` real matrices with Pfaffians `s = ±1` that are
  orthogonal for the wedge pairing both square to `-1` (via self-dual / anti-self-dual
  coordinates). This is the step "`I₁I₂ = −I₃` and `Wᵢ ∧ Wⱼ = 2δᵢⱼ vol` imply that the `Iᵢ` are
  complex structures" in the proof of `phiN_positive`.
* `sum_perm3`, `sum_perm4`: explicit signed sums over `Perm (Fin 3)`, `Perm (Fin 4)`.
* `wedge12_apply`, `wedge21_apply`: evaluation of real wedges of degrees `(1,2)`, `(2,1)`.
-/

namespace EinsteinSmallDiameter
namespace Existence

/-- A skew matrix of self-dual or anti-self-dual shape with unit norm squares to `-1`. -/
theorem quat_shape (M : Fin 4 → Fin 4 → ℝ) : (∀ a b, M a b = -M b a) →
      ((M 2 3 = M 0 1 ∧ M 1 3 = -M 0 2 ∧ M 1 2 = M 0 3) ∨
        (M 2 3 = -M 0 1 ∧ M 1 3 = M 0 2 ∧ M 1 2 = -M 0 3)) →
      M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 = 1 →
      ∀ a d, ∑ c, M a c * M d c = if a = d then 1 else 0 := by
  intro hM hshape hn a d
  have d0 : ∀ a, M a a = 0 := fun a => by linarith [hM a a]
  have e10 := hM 1 0; have e20 := hM 2 0; have e30 := hM 3 0
  have e21 := hM 2 1; have e31 := hM 3 1; have e32 := hM 3 2
  rcases hshape with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
  fin_cases a <;> fin_cases d <;>
    simp [Fin.sum_univ_four, d0, e10, e20, e30, e21, e31, e32, h1, h2, h3] <;>
    first | ring1 | linear_combination hn

/-- Real core: two anticommuting skew `4 × 4` matrices with Pfaffians `s = ±1` and orthogonal
for the wedge pairing square to `-1`. -/
theorem quat_core (A B : Fin 4 → Fin 4 → ℝ) (s : ℝ) (hA : ∀ a b, A a b = -A b a)
    (hB : ∀ a b, B a b = -B b a)
    (hN : ∀ a d, ∑ c, (B a c * A d c + A a c * B d c) = 0)
    (hpA : A 0 1 * A 2 3 - A 0 2 * A 1 3 + A 0 3 * A 1 2 = s)
    (hpB : B 0 1 * B 2 3 - B 0 2 * B 1 3 + B 0 3 * B 1 2 = s)
    (hAB : A 0 1 * B 2 3 + A 2 3 * B 0 1 - A 0 2 * B 1 3 - A 1 3 * B 0 2 + A 0 3 * B 1 2 +
      A 1 2 * B 0 3 = 0)
    (hs : s = 1 ∨ s = -1) :
    (∀ a d, ∑ c, A a c * A d c = if a = d then 1 else 0) ∧
      (∀ a d, ∑ c, B a c * B d c = if a = d then 1 else 0) := by
  have dA : ∀ a, A a a = 0 := fun a => by linarith [hA a a]
  have dB : ∀ a, B a a = 0 := fun a => by linarith [hB a a]
  have lA : ∀ a b, b < a → A a b = -A b a := fun a b _ => hA a b
  -- name the entries
  have eA10 := hA 1 0; have eA20 := hA 2 0; have eA30 := hA 3 0
  have eA21 := hA 2 1; have eA31 := hA 3 1; have eA32 := hA 3 2
  have eB10 := hB 1 0; have eB20 := hB 2 0; have eB30 := hB 3 0
  have eB21 := hB 2 1; have eB31 := hB 3 1; have eB32 := hB 3 2
  have N : ∀ a d, ∑ c, (B a c * A d c + A a c * B d c) = 0 := hN
  simp only [Fin.sum_univ_four] at N
  have N00 := N 0 0; have N11 := N 1 1; have N22 := N 2 2; have N33 := N 3 3
  have N01 := N 0 1; have N02 := N 0 2; have N03 := N 0 3; have N12 := N 1 2
  have N13 := N 1 3; have N23 := N 2 3
  simp only [dA, dB, eA10, eA20, eA30, eA21, eA31, eA32, eB10, eB20, eB30, eB21, eB31, eB32]
    at N00 N11 N22 N33 N01 N02 N03 N12 N13 N23
  -- self-dual / anti-self-dual coordinates (twice): a = (A01+A23, A02-A13, A03+A12), c = ...
  have K1 : (A 0 1 + A 2 3) * (B 0 1 + B 2 3) + (A 0 2 - A 1 3) * (B 0 2 - B 1 3) + (A 0 3 + A 1 2) * (B 0 3 + B 1 2) - ((A 0 1 - A 2 3) * (B 0 1 - B 2 3) + (A 0 2 + A 1 3) * (B 0 2 + B 1 3) + (A 0 3 - A 1 2) * (B 0 3 - B 1 2)) = 0 := by
    linear_combination 2 * hAB
  have K2 : (A 0 1 + A 2 3) * (B 0 1 + B 2 3) + (A 0 2 - A 1 3) * (B 0 2 - B 1 3) + (A 0 3 + A 1 2) * (B 0 3 + B 1 2) + ((A 0 1 - A 2 3) * (B 0 1 - B 2 3) + (A 0 2 + A 1 3) * (B 0 2 + B 1 3) + (A 0 3 - A 1 2) * (B 0 3 - B 1 2)) = 0 := by
    linear_combination (1/2 : ℝ) * (N00 + N11 + N22 + N33)
  have K00 : (A 0 1 + A 2 3) * (B 0 1 - B 2 3) + (B 0 1 + B 2 3) * (A 0 1 - A 2 3) = 0 := by linear_combination (1/2 : ℝ) * (N00 + N11 - N22 - N33)
  have K01 : (A 0 1 + A 2 3) * (B 0 2 + B 1 3) + (B 0 1 + B 2 3) * (A 0 2 + A 1 3) = 0 := by linear_combination (-1 : ℝ) * N03  + N12
  have K02 : (A 0 1 + A 2 3) * (B 0 3 - B 1 2) + (B 0 1 + B 2 3) * (A 0 3 - A 1 2) = 0 := by linear_combination N02  + N13
  have K10 : (A 0 2 - A 1 3) * (B 0 1 - B 2 3) + (B 0 2 - B 1 3) * (A 0 1 - A 2 3) = 0 := by linear_combination N03  + N12
  have K11 : (A 0 2 - A 1 3) * (B 0 2 + B 1 3) + (B 0 2 - B 1 3) * (A 0 2 + A 1 3) = 0 := by linear_combination (1/2 : ℝ) * (N00 - N11 + N22 - N33)
  have K12 : (A 0 2 - A 1 3) * (B 0 3 - B 1 2) + (B 0 2 - B 1 3) * (A 0 3 - A 1 2) = 0 := by linear_combination (-1 : ℝ) * N01  + N23
  have K20 : (A 0 3 + A 1 2) * (B 0 1 - B 2 3) + (B 0 3 + B 1 2) * (A 0 1 - A 2 3) = 0 := by linear_combination (-1 : ℝ) * N02  + N13
  have K21 : (A 0 3 + A 1 2) * (B 0 2 + B 1 3) + (B 0 3 + B 1 2) * (A 0 2 + A 1 3) = 0 := by linear_combination N01  + N23
  have K22 : (A 0 3 + A 1 2) * (B 0 3 - B 1 2) + (B 0 3 + B 1 2) * (A 0 3 - A 1 2) = 0 := by linear_combination (1/2 : ℝ) * (N00 - N11 - N22 + N33)
  have PA : (A 0 1 + A 2 3) ^ 2 + (A 0 2 - A 1 3) ^ 2 + (A 0 3 + A 1 2) ^ 2 - ((A 0 1 - A 2 3) ^ 2 + (A 0 2 + A 1 3) ^ 2 + (A 0 3 - A 1 2) ^ 2) = 4 * s := by
    linear_combination 4 * hpA
  have PB : (B 0 1 + B 2 3) ^ 2 + (B 0 2 - B 1 3) ^ 2 + (B 0 3 + B 1 2) ^ 2 - ((B 0 1 - B 2 3) ^ 2 + (B 0 2 + B 1 3) ^ 2 + (B 0 3 - B 1 2) ^ 2) = 4 * s := by
    linear_combination 4 * hpB
  have IP : (A 0 1 + A 2 3) * (B 0 1 + B 2 3) + (A 0 2 - A 1 3) * (B 0 2 - B 1 3) + (A 0 3 + A 1 2) * (B 0 3 + B 1 2) = 0 := by linear_combination (K1 + K2) / 2
  have IQ : (A 0 1 - A 2 3) * (B 0 1 - B 2 3) + (A 0 2 + A 1 3) * (B 0 2 + B 1 3) + (A 0 3 - A 1 2) * (B 0 3 - B 1 2) = 0 := by linear_combination (K2 - K1) / 2
  rcases hs with rfl | rfl
  · -- self-dual case: `c = d = 0`
    have ha : 4 ≤ (A 0 1 + A 2 3) ^ 2 + (A 0 2 - A 1 3) ^ 2 + (A 0 3 + A 1 2) ^ 2 := by linarith [PA, PB, sq_nonneg (A 0 1 - A 2 3), sq_nonneg (A 0 2 + A 1 3), sq_nonneg (A 0 3 - A 1 2)]
    have hb : 4 ≤ (B 0 1 + B 2 3) ^ 2 + (B 0 2 - B 1 3) ^ 2 + (B 0 3 + B 1 2) ^ 2 := by linarith [PA, PB, sq_nonneg (B 0 1 - B 2 3), sq_nonneg (B 0 2 + B 1 3), sq_nonneg (B 0 3 - B 1 2)]
    have hd1 : (B 0 1 - B 2 3) = 0 := by
      have : ((A 0 1 + A 2 3) ^ 2 + (A 0 2 - A 1 3) ^ 2 + (A 0 3 + A 1 2) ^ 2) * (B 0 1 - B 2 3) = 0 := by
        linear_combination (A 0 1 + A 2 3) * K00 + (A 0 2 - A 1 3) * K10 + (A 0 3 + A 1 2) * K20 - (A 0 1 - A 2 3) * IP
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hd2 : (B 0 2 + B 1 3) = 0 := by
      have : ((A 0 1 + A 2 3) ^ 2 + (A 0 2 - A 1 3) ^ 2 + (A 0 3 + A 1 2) ^ 2) * (B 0 2 + B 1 3) = 0 := by
        linear_combination (A 0 1 + A 2 3) * K01 + (A 0 2 - A 1 3) * K11 + (A 0 3 + A 1 2) * K21 - (A 0 2 + A 1 3) * IP
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hd3 : (B 0 3 - B 1 2) = 0 := by
      have : ((A 0 1 + A 2 3) ^ 2 + (A 0 2 - A 1 3) ^ 2 + (A 0 3 + A 1 2) ^ 2) * (B 0 3 - B 1 2) = 0 := by
        linear_combination (A 0 1 + A 2 3) * K02 + (A 0 2 - A 1 3) * K12 + (A 0 3 + A 1 2) * K22 - (A 0 3 - A 1 2) * IP
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hc1 : (A 0 1 - A 2 3) = 0 := by
      have : ((B 0 1 + B 2 3) ^ 2 + (B 0 2 - B 1 3) ^ 2 + (B 0 3 + B 1 2) ^ 2) * (A 0 1 - A 2 3) = 0 := by
        linear_combination (B 0 1 + B 2 3) * K00 + (B 0 2 - B 1 3) * K10 + (B 0 3 + B 1 2) * K20 - (B 0 1 - B 2 3) * IP
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hc2 : (A 0 2 + A 1 3) = 0 := by
      have : ((B 0 1 + B 2 3) ^ 2 + (B 0 2 - B 1 3) ^ 2 + (B 0 3 + B 1 2) ^ 2) * (A 0 2 + A 1 3) = 0 := by
        linear_combination (B 0 1 + B 2 3) * K01 + (B 0 2 - B 1 3) * K11 + (B 0 3 + B 1 2) * K21 - (B 0 2 + B 1 3) * IP
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hc3 : (A 0 3 - A 1 2) = 0 := by
      have : ((B 0 1 + B 2 3) ^ 2 + (B 0 2 - B 1 3) ^ 2 + (B 0 3 + B 1 2) ^ 2) * (A 0 3 - A 1 2) = 0 := by
        linear_combination (B 0 1 + B 2 3) * K02 + (B 0 2 - B 1 3) * K12 + (B 0 3 + B 1 2) * K22 - (B 0 3 - B 1 2) * IP
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    refine ⟨quat_shape A hA (Or.inl ⟨?_, ?_, ?_⟩) ?_, quat_shape B hB (Or.inl ⟨?_, ?_, ?_⟩) ?_⟩
    · linear_combination -hc1
    · linear_combination hc2
    · linear_combination -hc3
    · linear_combination hpA + A 0 1 * hc1 + A 0 2 * hc2 + A 0 3 * hc3
    · linear_combination -hd1
    · linear_combination hd2
    · linear_combination -hd3
    · linear_combination hpB + B 0 1 * hd1 + B 0 2 * hd2 + B 0 3 * hd3
  · -- anti-self-dual case: `a = b = 0`
    have hc : 4 ≤ (A 0 1 - A 2 3) ^ 2 + (A 0 2 + A 1 3) ^ 2 + (A 0 3 - A 1 2) ^ 2 := by linarith [PA, PB, sq_nonneg (A 0 1 + A 2 3), sq_nonneg (A 0 2 - A 1 3), sq_nonneg (A 0 3 + A 1 2)]
    have hd : 4 ≤ (B 0 1 - B 2 3) ^ 2 + (B 0 2 + B 1 3) ^ 2 + (B 0 3 - B 1 2) ^ 2 := by linarith [PA, PB, sq_nonneg (B 0 1 + B 2 3), sq_nonneg (B 0 2 - B 1 3), sq_nonneg (B 0 3 + B 1 2)]
    have hb1 : (B 0 1 + B 2 3) = 0 := by
      have : ((A 0 1 - A 2 3) ^ 2 + (A 0 2 + A 1 3) ^ 2 + (A 0 3 - A 1 2) ^ 2) * (B 0 1 + B 2 3) = 0 := by
        linear_combination (A 0 1 - A 2 3) * K00 + (A 0 2 + A 1 3) * K01 + (A 0 3 - A 1 2) * K02 - (A 0 1 + A 2 3) * IQ
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hb2 : (B 0 2 - B 1 3) = 0 := by
      have : ((A 0 1 - A 2 3) ^ 2 + (A 0 2 + A 1 3) ^ 2 + (A 0 3 - A 1 2) ^ 2) * (B 0 2 - B 1 3) = 0 := by
        linear_combination (A 0 1 - A 2 3) * K10 + (A 0 2 + A 1 3) * K11 + (A 0 3 - A 1 2) * K12 - (A 0 2 - A 1 3) * IQ
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have hb3 : (B 0 3 + B 1 2) = 0 := by
      have : ((A 0 1 - A 2 3) ^ 2 + (A 0 2 + A 1 3) ^ 2 + (A 0 3 - A 1 2) ^ 2) * (B 0 3 + B 1 2) = 0 := by
        linear_combination (A 0 1 - A 2 3) * K20 + (A 0 2 + A 1 3) * K21 + (A 0 3 - A 1 2) * K22 - (A 0 3 + A 1 2) * IQ
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have ha1 : (A 0 1 + A 2 3) = 0 := by
      have : ((B 0 1 - B 2 3) ^ 2 + (B 0 2 + B 1 3) ^ 2 + (B 0 3 - B 1 2) ^ 2) * (A 0 1 + A 2 3) = 0 := by
        linear_combination (B 0 1 - B 2 3) * K00 + (B 0 2 + B 1 3) * K01 + (B 0 3 - B 1 2) * K02 - (B 0 1 + B 2 3) * IQ
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have ha2 : (A 0 2 - A 1 3) = 0 := by
      have : ((B 0 1 - B 2 3) ^ 2 + (B 0 2 + B 1 3) ^ 2 + (B 0 3 - B 1 2) ^ 2) * (A 0 2 - A 1 3) = 0 := by
        linear_combination (B 0 1 - B 2 3) * K10 + (B 0 2 + B 1 3) * K11 + (B 0 3 - B 1 2) * K12 - (B 0 2 - B 1 3) * IQ
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    have ha3 : (A 0 3 + A 1 2) = 0 := by
      have : ((B 0 1 - B 2 3) ^ 2 + (B 0 2 + B 1 3) ^ 2 + (B 0 3 - B 1 2) ^ 2) * (A 0 3 + A 1 2) = 0 := by
        linear_combination (B 0 1 - B 2 3) * K20 + (B 0 2 + B 1 3) * K21 + (B 0 3 - B 1 2) * K22 - (B 0 3 + B 1 2) * IQ
      rcases mul_eq_zero.1 this with h | h <;> [linarith; exact h]
    refine ⟨quat_shape A hA (Or.inr ⟨?_, ?_, ?_⟩) ?_, quat_shape B hB (Or.inr ⟨?_, ?_, ?_⟩) ?_⟩
    · linear_combination ha1
    · linear_combination -ha2
    · linear_combination ha3
    · linear_combination -hpA + A 0 1 * ha1 + A 0 2 * ha2 + A 0 3 * ha3
    · linear_combination hb1
    · linear_combination -hb2
    · linear_combination hb3
    · linear_combination -hpB + B 0 1 * hb1 + B 0 2 * hb2 + B 0 3 * hb3

/-- Signed sum over the six permutations of `Fin 3`. -/
theorem sum_perm3 (F : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 3), (Equiv.Perm.sign σ : ℤ) • F (σ 0) (σ 1) (σ 2) =
      F 0 1 2 - F 0 2 1 - F 1 0 2 + F 1 2 0 + F 2 0 1 - F 2 1 0 := by
  have h : ∀ σ : Equiv.Perm (Fin 3), F (σ 0) (σ 1) (σ 2) =
      F (σ 0) (σ (Fin.succ 0)) (σ (Fin.succ (Fin.succ 0))) := fun _ => rfl
  simp only [h]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Equiv.toEmbedding_apply, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp (config := {decide := true}) [Equiv.swap_apply_def]
  ring

/-- Signed sum over the 24 permutations of `Fin 4`. -/
theorem sum_perm4 (F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℤ) • F (σ 0) (σ 1) (σ 2) (σ 3) =
      F 0 1 2 3 + -F 0 1 3 2 + (-F 0 2 1 3 + F 0 2 3 1 + (-F 0 3 2 1 + F 0 3 1 2)) +
      (-F 1 0 2 3 + F 1 0 3 2 + (F 1 2 0 3 + -F 1 2 3 0 + (F 1 3 2 0 + -F 1 3 0 2)) +
        (-F 2 1 0 3 + F 2 1 3 0 + (F 2 0 1 3 + -F 2 0 3 1 + (F 2 3 0 1 + -F 2 3 1 0)) +
          (-F 3 1 2 0 + F 3 1 0 2 + (F 3 2 1 0 + -F 3 2 0 1 + (F 3 0 2 1 + -F 3 0 1 2))))) := by
  have h : ∀ σ : Equiv.Perm (Fin 4), F (σ 0) (σ 1) (σ 2) (σ 3) =
      F (σ 0) (σ (Fin.succ 0)) (σ (Fin.succ (Fin.succ 0))) (σ (Fin.succ (Fin.succ (Fin.succ 0)))) :=
    fun _ => rfl
  simp only [h]
  simp only [Finset.univ_perm_fin_succ, Finset.sum_map, Fintype.sum_prod_type, Fin.sum_univ_succ,
    Fin.sum_univ_zero, Equiv.toEmbedding_apply, Equiv.Perm.decomposeFin.symm_sign,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ]
  simp (config := {decide := true}) [Equiv.swap_apply_def]

/-- Antisymmetry of a `2`-form on a pair. -/
theorem alt2_swap {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (b : V [⋀^Fin 2]→L[ℝ] ℝ) (x y : V) : b ![y, x] = - b ![x, y] := by
  have h := b.toAlternatingMap.map_swap ![x, y] (i := 0) (j := 1) (by decide)
  have e : (![x, y] ∘ Equiv.swap (0 : Fin 2) 1) = ![y, x] := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h

theorem wedge12_apply (a : E7 [⋀^Fin 1]→L[ℝ] ℝ) (b : E7 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 3 → E7) :
    (ContinuousAlternatingMap.wedge a b : Alt 3) v = a ![v 0] * b ![v 1, v 2]
      - a ![v 1] * b ![v 0, v 2] + a ![v 2] * b ![v 0, v 1] := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (1 + 2)), (fun i : Fin 1 => v (σ (Fin.castAdd 2 i))) = ![v (σ 0)] := by
    intro σ; funext i; fin_cases i; rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (1 + 2)),
      (fun j : Fin 2 => v (σ (Fin.natAdd 1 j))) = ![v (σ 1), v (σ 2)] := by
    intro σ; funext j; fin_cases j <;> rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def]
  have := sum_perm3 (fun i j k => a ![v i] * b ![v j, v k])
  rw [this]
  have e1 : b ![v 2, v 1] = - b ![v 1, v 2] := by
    exact alt2_swap b (v 1) (v 2)
  have e2 : b ![v 2, v 0] = - b ![v 0, v 2] := by
    exact alt2_swap b (v 0) (v 2)
  have e3 : b ![v 1, v 0] = - b ![v 0, v 1] := by
    exact alt2_swap b (v 0) (v 1)
  simp only [Nat.factorial, smul_eq_mul]
  rw [e1, e2, e3]
  norm_num
  ring


/-- The wedge `(a ∧ b) ∧ c` of three `1`-forms, as a `3 × 3` determinant. -/
theorem wedge111_apply (a b c : E7 [⋀^Fin 1]→L[ℝ] ℝ) (v : Fin 3 → E7) :
    (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge a b) c : Alt 3) v =
      a ![v 0] * (b ![v 1] * c ![v 2] - b ![v 2] * c ![v 1])
      - a ![v 1] * (b ![v 0] * c ![v 2] - b ![v 2] * c ![v 0])
      + a ![v 2] * (b ![v 0] * c ![v 1] - b ![v 1] * c ![v 0]) := by
  rw [ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply]
  have h1 : ∀ σ : Equiv.Perm (Fin (2 + 1)),
      (fun i : Fin 2 => v (σ (Fin.castAdd 1 i))) = ![v (σ 0), v (σ 1)] := by
    intro σ; funext i; fin_cases i <;> rfl
  have h2 : ∀ σ : Equiv.Perm (Fin (2 + 1)), (fun j : Fin 1 => v (σ (Fin.natAdd 2 j))) = ![v (σ 2)] := by
    intro σ; funext j; fin_cases j; rfl
  simp only [h1, h2, ContinuousLinearMap.mul_apply', Units.smul_def,
    ContinuousAlternatingMap.wedge_apply_one_one]
  have := sum_perm3 (fun i j k => (a ![v i] * b ![v j] - a ![v j] * b ![v i]) * c ![v k])
  rw [this]
  simp only [Nat.factorial, smul_eq_mul]
  norm_num
  ring

end Existence
end EinsteinSmallDiameter
