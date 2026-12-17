import EinsteinSmallDiameter.G2.HodgeSign
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-!
# Expansion of alternating forms on `ℝ⁷` in the standard basis

For a `k`-form `α` on `E7` write `α_a = α(e_{a 0}, …, e_{a (k-1)})` for `a : Fin k → Fin 7`.
This file proves, for the library's identification `TauCeti.alternatingFormEquiv` of forms with
the exterior power:

* `multilinear_expand`: `α w = ∑ₐ α_a ∏ᵢ wᵢ^{aᵢ}`;
* `symm_expand`: the element of `⋀ᵏ ℝ⁷` representing `α` is `(1/k!) ∑ₐ α_a e_{a₀} ∧ ⋯ ∧ e_{aₖ₋₁}`.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- `α_a = α(e_{a 0}, …, e_{a (k-1)})`. -/
noncomputable def ecoef {k : ℕ} (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (a : Fin k → Fin 7) : ℝ :=
  α (fun i => e (a i))

/-- Multilinear expansion of a form in the standard basis. -/
theorem multilinear_expand {k : ℕ} (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (w : Fin k → E7) :
    α w = ∑ a : Fin k → Fin 7, ecoef α a * ∏ i, coord (a i) (w i) := by
  have hw : w = fun i => ∑ j : Fin 7, coord j (w i) • e j := by
    funext i; exact eq_sum_e (w i)
  conv_lhs => rw [hw]
  let f := α.toContinuousMultilinearMap.toMultilinearMap
  have := f.map_sum (fun (i : Fin k) (j : Fin 7) => coord j (w i) • e j)
  have h2 : α (fun i => ∑ j : Fin 7, coord j (w i) • e j) =
      f (fun i => ∑ j : Fin 7, coord j (w i) • e j) := rfl
  rw [h2, this]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [MultilinearMap.map_smul_univ]
  simp [f, ecoef, mul_comm]


/-- The pairing of a basis wedge with a wedge of vectors is a signed sum of products of
coordinates. -/
theorem inner_ιMulti_e {k : ℕ} (a : Fin k → Fin 7) (v : Fin k → E7) :
    ⟪ιMulti ℝ k (fun i => e (a i)), ιMulti ℝ k v⟫ =
      ∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, coord (a i) (v (σ i)) := by
  rw [inner_ιMulti_ιMulti, Matrix.det_apply]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp [Units.smul_def, inner_e_left]

/-- `∑ₐ α_a ∏ᵢ (v ∘ σ)ᵢ^{aᵢ}` is `sign σ · α v`. -/
theorem sum_ecoef_perm {k : ℕ} (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E7)
    (σ : Equiv.Perm (Fin k)) :
    ∑ a : Fin k → Fin 7, ecoef α a * ∏ i, coord (a i) (v (σ i)) =
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * α v := by
  have h := multilinear_expand α (v ∘ σ)
  simp only [Function.comp_apply] at h
  rw [← h]
  have := α.toAlternatingMap.map_perm v σ
  simpa [Units.smul_def] using this

/-- **The element of `⋀ᵏ ℝ⁷` representing a form** `α` is
`(1/k!) ∑ₐ α_a e_{a 0} ∧ ⋯ ∧ e_{a (k-1)}` (sum over all tuples `a : Fin k → Fin 7`). -/
theorem symm_expand {k : ℕ} (α : E7 [⋀^Fin k]→L[ℝ] ℝ) :
    (alternatingFormEquiv E7 k).symm α =
      ((k.factorial : ℝ)⁻¹) • ∑ a : Fin k → Fin 7, ecoef α a • ιMulti ℝ k (fun i => e (a i)) := by
  rw [LinearEquiv.symm_apply_eq]
  ext v
  rw [alternatingFormEquiv_apply, real_inner_smul_left, sum_inner]
  simp only [real_inner_smul_left, inner_ιMulti_e]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ σ : Equiv.Perm (Fin k), ∑ a : Fin k → Fin 7,
      ecoef α a * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, coord (a i) (v (σ i))) =
      α v := by
    intro σ
    have := sum_ecoef_perm α v σ
    calc _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ a : Fin k → Fin 7,
          ecoef α a * ∏ i, coord (a i) (v (σ i)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun a _ => by ring)
      _ = α v := by
          rw [this, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul]
          simp
  simp_rw [← Finset.mul_sum, h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]


/-- **Inner product of forms in components**: `⟨α, β⟩ = (1/k!) ∑ₐ α_a β_a`
(sum over all tuples `a : Fin k → Fin 7`). -/
theorem inner_expand {k : ℕ} (α β : E7 [⋀^Fin k]→L[ℝ] ℝ) :
    alternatingFormInner E7 k α β =
      ((k.factorial : ℝ)⁻¹) * ∑ a : Fin k → Fin 7, ecoef α a * ecoef β a := by
  rw [alternatingFormInner_apply, symm_expand β, real_inner_smul_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [real_inner_smul_right, inner_alternatingFormEquiv_symm_ιMulti]
  simp [ecoef, mul_comm]

/-- **Inner product of a wedge with a form, in components**: for a `k`-form `α`, an `l`-form `β`
and a `(k+l)`-form `δ`,
`⟨α ∧ β, δ⟩ = (1/(k! l!)) ∑_{b,c} α_b β_c δ(e_b, e_c)`. -/
theorem inner_wedge_expand {k l : ℕ} (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (β : E7 [⋀^Fin l]→L[ℝ] ℝ)
    (δ : E7 [⋀^Fin (k + l)]→L[ℝ] ℝ) :
    alternatingFormInner E7 (k + l) (α.wedge β) δ =
      ((k.factorial : ℝ)⁻¹) * ((l.factorial : ℝ)⁻¹) *
        ∑ b : Fin k → Fin 7, ∑ c : Fin l → Fin 7, ecoef α b * ecoef β c *
          δ (Fin.append (fun i => e (b i)) (fun i => e (c i))) := by
  have h : α.wedge β = alternatingFormEquiv E7 (k + l)
      (exteriorPower.wedge ℝ E7 k l ((alternatingFormEquiv E7 k).symm α)
        ((alternatingFormEquiv E7 l).symm β)) := by
    rw [alternatingFormEquiv_wedge]; simp
  rw [h, alternatingFormInner_apply, LinearEquiv.symm_apply_apply, symm_expand α, symm_expand β]
  simp only [map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply, wedge_ιMulti,
    sum_inner, real_inner_smul_left]
  simp_rw [real_inner_comm ((alternatingFormEquiv E7 (k + l)).symm δ),
    inner_alternatingFormEquiv_symm_ιMulti]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => ?_))
  ring

end G2
end EinsteinSmallDiameter
