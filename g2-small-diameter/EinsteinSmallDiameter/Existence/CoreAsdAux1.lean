import TauCeti.Analysis.InnerProductSpace.HodgeStar.AlternatingForm
import Mathlib.Analysis.InnerProductSpace.Orientation


/-!
# Linear algebra for `CoreAsd`

On an oriented 4-dimensional inner product space `V`: the Hodge star of the basis 2-forms
`E2 ![b p, b q]` of a positively oriented orthonormal basis, and the resulting anti-self-duality
relations `α01 = -α23`, `α02 = α13`, `α03 = -α12` (`asd_pt`).
-/

open Module TauCeti Set
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace AsdAux

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [_i : Fact (finrank ℝ V = 4)]

/-- The 2-form of the wedge `u₀ ∧ u₁`. -/
noncomputable def E2 (u : Fin 2 → V) : V [⋀^Fin 2]→L[ℝ] ℝ :=
  alternatingFormEquiv V 2 (exteriorPower.ιMulti ℝ 2 u)

theorem inner_E2 (γ : V [⋀^Fin 2]→L[ℝ] ℝ) (u : Fin 2 → V) :
    alternatingFormInner V 2 γ (E2 u) = γ u := by
  rw [alternatingFormInner_apply, E2, LinearEquiv.symm_apply_apply,
    inner_alternatingFormEquiv_symm_ιMulti]

theorem ext_basis2 {f g : V [⋀^Fin 2]→L[ℝ] ℝ} (b : OrthonormalBasis (Fin 4) ℝ V)
    (h : ∀ p q : Fin 4, p ≠ q → f ![b p, b q] = g ![b p, b q]) : f = g := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine b.toBasis.ext_alternating fun v hv => ?_
  have hne : v 0 ≠ v 1 := fun h' => by
    have := hv h'
    exact absurd this (by decide)
  have : (fun i => b.toBasis (v i)) = ![b (v 0), b (v 1)] := by
    funext i; fin_cases i <;> simp
  rw [this]
  exact h _ _ hne

theorem E2_apply (b : OrthonormalBasis (Fin 4) ℝ V) (p q r s : Fin 4) :
    E2 ![b p, b q] ![b r, b s] = (if p = r then 1 else 0) * (if q = s then 1 else 0)
      - (if p = s then 1 else 0) * (if q = r then 1 else 0) := by
  rw [E2, alternatingFormEquiv_ιMulti_apply, Matrix.det_fin_two]
  simp [b.inner_eq_ite]
  by_cases p = s <;> by_cases q = r <;> simp [*]


variable (o : Orientation ℝ V (Fin 4))

theorem vol_perm (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o)
    (σ : Equiv.Perm (Fin 4)) :
    o.volumeForm (fun i => b (σ i)) = (Equiv.Perm.sign σ : ℤ) := by
  have h := o.volumeForm.map_perm (⇑b) σ
  have h1 : o.volumeForm (⇑b) = 1 := by
    rw [o.volumeForm_robust b hb, ← OrthonormalBasis.coe_toBasis, Basis.det_self]
  simp only [Function.comp_def] at h
  rw [h, h1, Units.smul_def]
  simp

theorem vol_rep (f : Fin 4 → Fin 4) {i j : Fin 4} (hij : i ≠ j) (hf : f i = f j)
    (b : OrthonormalBasis (Fin 4) ℝ V) :
    o.volumeForm (fun k => b (f k)) = 0 :=
  o.volumeForm.map_eq_zero_of_eq _ (by simp [hf]) hij

theorem vol0123 (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    o.volumeForm ![b 0, b 1, b 2, b 3] = 1 := by
  have := vol_perm o b hb 1
  have e : (fun i => b ((1 : Equiv.Perm (Fin 4)) i)) = ![b 0, b 1, b 2, b 3] := by
    funext i; fin_cases i <;> rfl
  rw [e] at this
  simpa using this


theorem vol_swap (v : Fin 4 → V) {i j : Fin 4} (h : i ≠ j) :
    o.volumeForm (v ∘ Equiv.swap i j) = - o.volumeForm v :=
  o.volumeForm.map_swap v h

theorem vol0132 (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    o.volumeForm ![b 0, b 1, b 3, b 2] = -1 := by
  have := vol_swap o (![b 0, b 1, b 2, b 3]) (i := 2) (j := 3) (by decide)
  have e : (![b 0, b 1, b 2, b 3] ∘ Equiv.swap 2 3) = ![b 0, b 1, b 3, b 2] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, vol0123 o b hb] at this
  exact this

theorem vol0213 (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    o.volumeForm ![b 0, b 2, b 1, b 3] = -1 := by
  have := vol_swap o (![b 0, b 1, b 2, b 3]) (i := 1) (j := 2) (by decide)
  have e : (![b 0, b 1, b 2, b 3] ∘ Equiv.swap 1 2) = ![b 0, b 2, b 1, b 3] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, vol0123 o b hb] at this
  exact this

theorem vol0231 (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    o.volumeForm ![b 0, b 2, b 3, b 1] = 1 := by
  have := vol_swap o (![b 0, b 2, b 1, b 3]) (i := 2) (j := 3) (by decide)
  have e : (![b 0, b 2, b 1, b 3] ∘ Equiv.swap 2 3) = ![b 0, b 2, b 3, b 1] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, vol0213 o b hb] at this
  linarith

theorem vol0321 (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    o.volumeForm ![b 0, b 3, b 2, b 1] = -1 := by
  have := vol_swap o (![b 0, b 1, b 2, b 3]) (i := 1) (j := 3) (by decide)
  have e : (![b 0, b 1, b 2, b 3] ∘ Equiv.swap 1 3) = ![b 0, b 3, b 2, b 1] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, vol0123 o b hb] at this
  exact this

theorem vol0312 (b : OrthonormalBasis (Fin 4) ℝ V) (hb : b.toBasis.orientation = o) :
    o.volumeForm ![b 0, b 3, b 1, b 2] = 1 := by
  have := vol_swap o (![b 0, b 3, b 2, b 1]) (i := 2) (j := 3) (by decide)
  have e : (![b 0, b 3, b 2, b 1] ∘ Equiv.swap 2 3) = ![b 0, b 3, b 1, b 2] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [e, vol0321 o b hb] at this
  linarith


theorem vz (v : Fin 4 → V) (h : ∃ i j : Fin 4, i ≠ j ∧ v i = v j) : o.volumeForm v = 0 := by
  obtain ⟨i, j, hij, h⟩ := h
  exact o.volumeForm.map_eq_zero_of_eq v h hij

macro "volzero" : tactic => `(tactic| first
  | exact vz _ _ ⟨0, 1, by decide, rfl⟩ | exact vz _ _ ⟨0, 2, by decide, rfl⟩
  | exact vz _ _ ⟨0, 3, by decide, rfl⟩ | exact vz _ _ ⟨1, 2, by decide, rfl⟩
  | exact vz _ _ ⟨1, 3, by decide, rfl⟩ | exact vz _ _ ⟨2, 3, by decide, rfl⟩)

theorem star_apply_E2 (hkl : 2 + 2 = finrank ℝ V) (u w : Fin 2 → V) :
    o.formHodgeStar hkl (E2 u) w = o.volumeForm ![u 0, u 1, w 0, w 1] := by
  rw [E2, o.formHodgeStar_alternatingFormEquiv_ιMulti_apply]
  congr 1
  funext i; fin_cases i <;> simp [Fin.append, Fin.addCases]

theorem star_E01 (hkl : 2 + 2 = finrank ℝ V) (b : OrthonormalBasis (Fin 4) ℝ V)
    (hb : b.toBasis.orientation = o) :
    o.formHodgeStar hkl (E2 ![b 0, b 1]) = E2 ![b 2, b 3] := by
  refine ext_basis2 b fun p q hpq => ?_
  rw [star_apply_E2, E2_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    first | volzero | exact vol0123 o b hb | exact vol0132 o b hb

theorem star_E02 (hkl : 2 + 2 = finrank ℝ V) (b : OrthonormalBasis (Fin 4) ℝ V)
    (hb : b.toBasis.orientation = o) :
    o.formHodgeStar hkl (E2 ![b 0, b 2]) = -E2 ![b 1, b 3] := by
  refine ext_basis2 b fun p q hpq => ?_
  rw [star_apply_E2, ContinuousAlternatingMap.neg_apply, E2_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    first | volzero | exact vol0213 o b hb | exact vol0231 o b hb

theorem star_E03 (hkl : 2 + 2 = finrank ℝ V) (b : OrthonormalBasis (Fin 4) ℝ V)
    (hb : b.toBasis.orientation = o) :
    o.formHodgeStar hkl (E2 ![b 0, b 3]) = E2 ![b 1, b 2] := by
  refine ext_basis2 b fun p q hpq => ?_
  rw [star_apply_E2, E2_apply]
  fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;>
    first | volzero | exact vol0312 o b hb | exact vol0321 o b hb

/-- Anti-self-dual forms in a positively oriented orthonormal basis. -/
theorem asd_pt (hkl : 2 + 2 = finrank ℝ V) (b : OrthonormalBasis (Fin 4) ℝ V)
    (hb : b.toBasis.orientation = o) (α : V [⋀^Fin 2]→L[ℝ] ℝ)
    (h : o.formHodgeStar hkl α = -α) :
    α ![b 0, b 1] = -α ![b 2, b 3] ∧ α ![b 0, b 2] = α ![b 1, b 3] ∧
      α ![b 0, b 3] = -α ![b 1, b 2] := by
  have key : ∀ u v : Fin 2 → V, alternatingFormInner V 2 (o.formHodgeStar hkl α) (E2 u) =
      alternatingFormInner V 2 α (o.formHodgeStar hkl (E2 u)) :=
    fun u v => by
      rw [o.alternatingFormInner_formHodgeStar_left even_two hkl]
  have k1 := key ![b 0, b 1] ![b 0, b 1]
  have k2 := key ![b 0, b 2] ![b 0, b 2]
  have k3 := key ![b 0, b 3] ![b 0, b 3]
  rw [h, star_E01 o hkl b hb] at k1
  rw [h, star_E02 o hkl b hb] at k2
  rw [h, star_E03 o hkl b hb] at k3
  simp only [LinearMap.neg_apply, map_neg, inner_E2, ContinuousAlternatingMap.neg_apply] at k1 k2 k3
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end AsdAux
end Existence
end EinsteinSmallDiameter
