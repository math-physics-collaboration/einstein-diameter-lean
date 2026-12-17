import EinsteinSmallDiameter.G2.E7Basic
import EinsteinSmallDiameter.G2.StandardCoeff
import Mathlib.Topology.Algebra.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
# The standard forms `φ₀` and `ψ₀` on `ℝ⁷`

Continuous alternating maps `phi0 : E7 [⋀^Fin 3]→L[ℝ] ℝ` and `psi0 : E7 [⋀^Fin 4]→L[ℝ] ℝ`
built from the coefficient arrays `phiC`, `psiC` of `StandardCoeff.lean`:
`φ₀(u,v,w) = ∑ phiC i j k uⁱ vʲ wᵏ` (this is `φ₀ = ∑_{i<j<k} phiC i j k eⁱ∧eʲ∧eᵏ`, the form
`φ₀ = θ∧J₀ + Im Ω₀`, with the index `k` of `eᵏ` being `k : Fin 7`),
and likewise for `ψ₀ = ∗φ₀`.

The construction goes through a generic "tensor form" `tensorForm k c` (a continuous multilinear
map with coefficient array `c : (Fin k → Fin 7) → ℝ`), which is alternating when `c` is
antisymmetric under transpositions of positions.
-/

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- The continuous multilinear map `v ↦ ∑ₐ c a ∏ₘ (v m)^{a m}` on `ℝ⁷` with coefficient array
`c : (Fin k → Fin 7) → ℝ`. -/
noncomputable def tensorForm (k : ℕ) (c : (Fin k → Fin 7) → ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => E7) ℝ :=
  ∑ a, c a • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℝ).compContinuousLinearMap
    (fun m => coord (a m))

/-- Value of `tensorForm` on a tuple of vectors. -/
theorem tensorForm_apply (k : ℕ) (c : (Fin k → Fin 7) → ℝ) (v : Fin k → E7) :
    tensorForm k c v = ∑ a, c a * ∏ m, coord (a m) (v m) := by
  simp [tensorForm, ContinuousMultilinearMap.mkPiAlgebra_apply]

attribute [irreducible] tensorForm

/-- If `c` changes sign under each transposition of positions then `tensorForm k c` vanishes on
tuples with two equal entries (i.e. it is alternating). -/
theorem tensorForm_eq_zero (k : ℕ) (c : (Fin k → Fin 7) → ℝ)
    (hc : ∀ (a : Fin k → Fin 7) (i j : Fin k), i ≠ j → c (a ∘ Equiv.swap i j) = - c a)
    (v : Fin k → E7) (i j : Fin k) (hij : i ≠ j) (hv : v i = v j) : tensorForm k c v = 0 := by
  rw [tensorForm_apply]
  set σ := Equiv.swap i j with hσ
  have hvσ : ∀ m, v (σ m) = v m := by
    intro m
    by_cases h1 : m = i
    · subst h1; simp [hσ, hv]
    by_cases h2 : m = j
    · subst h2; simp [hσ, hv]
    · simp [hσ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  let e : (Fin k → Fin 7) ≃ (Fin k → Fin 7) := Equiv.arrowCongr σ (Equiv.refl _)
  have key : ∀ a : Fin k → Fin 7, c (e a) * ∏ m, coord ((e a) m) (v m)
      = - (c a * ∏ m, coord (a m) (v m)) := by
    intro a
    have hea : e a = a ∘ σ := by
      funext m; simp [e, Equiv.arrowCongr_apply, hσ, Equiv.symm_swap]
    rw [hea, hc a i j hij]
    have : ∏ m, coord ((a ∘ σ) m) (v m) = ∏ m, coord (a m) (v m) := by
      rw [← Equiv.prod_comp σ (fun m => coord (a m) (v m))]
      simp [hvσ]
    rw [this]; ring
  have h2 : ∑ a, c a * ∏ m, coord (a m) (v m) = - ∑ a, c a * ∏ m, coord (a m) (v m) := by
    calc ∑ a, c a * ∏ m, coord (a m) (v m)
        = ∑ a, c (e a) * ∏ m, coord ((e a) m) (v m) :=
          (Equiv.sum_comp e (fun a => c a * ∏ m, coord (a m) (v m))).symm
      _ = ∑ a, - (c a * ∏ m, coord (a m) (v m)) := Finset.sum_congr rfl (fun a _ => key a)
      _ = _ := Finset.sum_neg_distrib _
  linarith


private theorem phiR_swap01 (x y z : Fin 7) : (phiC x y z : ℝ) = - phiC y x z := by
  exact_mod_cast phiC_swap₀₁ x y z
private theorem phiR_swap12 (x y z : Fin 7) : (phiC x y z : ℝ) = - phiC x z y := by
  exact_mod_cast phiC_swap₁₂ x y z
private theorem phiR_swap02 (x y z : Fin 7) : (phiC x y z : ℝ) = - phiC z y x := by
  exact_mod_cast phiC_swap₀₂ x y z

/-- The coefficient array of `φ₀` changes sign under each transposition of positions. -/
theorem phi_coeff_swap (a : Fin 3 → Fin 7) (i j : Fin 3) (hij : i ≠ j) :
    (fun a : Fin 3 → Fin 7 => (phiC (a 0) (a 1) (a 2) : ℝ)) (a ∘ Equiv.swap i j) =
      - (phiC (a 0) (a 1) (a 2) : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢
  · exact phiR_swap01 _ _ _
  · exact phiR_swap02 _ _ _
  · exact (phiR_swap01 _ _ _)
  · exact (phiR_swap12 _ _ _)
  · exact (phiR_swap02 _ _ _)
  · exact (phiR_swap12 _ _ _)


/-- Splitting off the first index in a sum over tuples. -/
theorem sum_pi_succ (n : ℕ) (g : (Fin (n + 1) → Fin 7) → ℝ) :
    ∑ a, g a = ∑ x : Fin 7, ∑ b : Fin n → Fin 7, g (Fin.cons x b) := by
  rw [← (Fin.consEquiv (fun _ => Fin 7)).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over `Fin 3 → Fin 7` as a triple sum. -/
theorem sum_pi_three (g : (Fin 3 → Fin 7) → ℝ) :
    ∑ a, g a = ∑ i, ∑ j, ∑ k, g ![i, j, k] := by
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- A sum over `Fin 4 → Fin 7` as a fourfold sum. -/
theorem sum_pi_four (g : (Fin 4 → Fin 7) → ℝ) :
    ∑ a, g a = ∑ i, ∑ j, ∑ k, ∑ l, g ![i, j, k, l] := by
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_pi_three]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rfl


private theorem psiR_swap01 (x y z w : Fin 7) : (psiC x y z w : ℝ) = - psiC y x z w := by
  exact_mod_cast psiC_swap₀₁ x y z w
private theorem psiR_swap12 (x y z w : Fin 7) : (psiC x y z w : ℝ) = - psiC x z y w := by
  exact_mod_cast psiC_swap₁₂ x y z w
private theorem psiR_swap23 (x y z w : Fin 7) : (psiC x y z w : ℝ) = - psiC x y w z := by
  exact_mod_cast psiC_swap₂₃ x y z w
private theorem psiR_swap02 (x y z w : Fin 7) : (psiC x y z w : ℝ) = - psiC z y x w := by
  exact_mod_cast psiC_swap₀₂ x y z w
private theorem psiR_swap03 (x y z w : Fin 7) : (psiC x y z w : ℝ) = - psiC w y z x := by
  exact_mod_cast psiC_swap₀₃ x y z w
private theorem psiR_swap13 (x y z w : Fin 7) : (psiC x y z w : ℝ) = - psiC x w z y := by
  exact_mod_cast psiC_swap₁₃ x y z w

/-- The coefficient array of `ψ₀` changes sign under each transposition of positions. -/
theorem psi_coeff_swap (a : Fin 4 → Fin 7) (i j : Fin 4) (hij : i ≠ j) :
    (fun a : Fin 4 → Fin 7 => (psiC (a 0) (a 1) (a 2) (a 3) : ℝ)) (a ∘ Equiv.swap i j) =
      - (psiC (a 0) (a 1) (a 2) (a 3) : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def] at hij ⊢ <;>
  first
    | exact psiR_swap01 _ _ _ _ | exact psiR_swap12 _ _ _ _ | exact psiR_swap23 _ _ _ _
    | exact psiR_swap02 _ _ _ _ | exact psiR_swap03 _ _ _ _ | exact psiR_swap13 _ _ _ _

/-- **The standard three-form `φ₀`** on `ℝ⁷`, `φ₀ = -e⁰¹⁶ - e⁰²⁴ + e⁰³⁵ + e¹²³ + e¹⁴⁵ + e³⁴⁶ + e²⁵⁶`
(`φ₀ = θ∧J₀ + Im Ω₀`, `θ = e⁰`). -/
noncomputable def phi0 : E7 [⋀^Fin 3]→L[ℝ] ℝ where
  toContinuousMultilinearMap := tensorForm 3 (fun a => (phiC (a 0) (a 1) (a 2) : ℝ))
  map_eq_zero_of_eq' v i j hv hij :=
    tensorForm_eq_zero 3 _ (fun a i j h => phi_coeff_swap a i j h) v i j hij hv

/-- **The standard four-form `ψ₀ = ∗φ₀`** on `ℝ⁷`,
`ψ₀ = e²³⁴⁵ - e¹³⁵⁶ + e¹²⁴⁶ + e⁰⁴⁵⁶ + e⁰²³⁶ - e⁰¹²⁵ - e⁰¹³⁴` (the Hodge dual of `φ₀` for the
orientation `vol = -e⁰¹²³⁴⁵⁶`, see `psiC_hodge`). -/
noncomputable def psi0 : E7 [⋀^Fin 4]→L[ℝ] ℝ where
  toContinuousMultilinearMap := tensorForm 4 (fun a => (psiC (a 0) (a 1) (a 2) (a 3) : ℝ))
  map_eq_zero_of_eq' v i j hv hij :=
    tensorForm_eq_zero 4 _ (fun a i j h => psi_coeff_swap a i j h) v i j hij hv

/-- The underlying multilinear map of `phi0`. -/
theorem phi0_toMultilinear : phi0.toContinuousMultilinearMap =
    tensorForm 3 (fun a => (phiC (a 0) (a 1) (a 2) : ℝ)) := rfl

/-- The underlying multilinear map of `psi0`. -/
theorem psi0_toMultilinear : psi0.toContinuousMultilinearMap =
    tensorForm 4 (fun a => (psiC (a 0) (a 1) (a 2) (a 3) : ℝ)) := rfl

/-- `φ₀(u,v,w) = ∑ᵢⱼₖ phiC i j k uⁱ vʲ wᵏ`. -/
theorem phi0_apply (u v w : E7) :
    phi0 ![u, v, w] = ∑ i, ∑ j, ∑ k, (phiC i j k : ℝ) * coord i u * coord j v * coord k w := by
  have h : phi0 ![u, v, w] = phi0.toContinuousMultilinearMap ![u, v, w] := rfl
  rw [h, phi0_toMultilinear]
  rw [tensorForm_apply, sum_pi_three]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => ?_)))
  simp [Fin.prod_univ_succ]
  ring

/-- `ψ₀(u,v,w,x) = ∑ᵢⱼₖₗ psiC i j k l uⁱ vʲ wᵏ xˡ`. -/
theorem psi0_apply (u v w x : E7) :
    psi0 ![u, v, w, x] = ∑ i, ∑ j, ∑ k, ∑ l,
      (psiC i j k l : ℝ) * coord i u * coord j v * coord k w * coord l x := by
  have h : psi0 ![u, v, w, x] = psi0.toContinuousMultilinearMap ![u, v, w, x] := rfl
  rw [h, psi0_toMultilinear]
  rw [tensorForm_apply, sum_pi_four]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
    Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
  simp [Fin.prod_univ_succ]
  ring

/-- `φ₀(eᵢ,eⱼ,eₖ) = phiC i j k`. -/
theorem phi0_e (i j k : Fin 7) : phi0 ![e i, e j, e k] = phiC i j k := by
  rw [phi0_apply]
  simp

/-- `ψ₀(eᵢ,eⱼ,eₖ,eₗ) = psiC i j k l`. -/
theorem psi0_e (i j k l : Fin 7) : psi0 ![e i, e j, e k, e l] = psiC i j k l := by
  rw [psi0_apply]
  simp

end G2
end EinsteinSmallDiameter
