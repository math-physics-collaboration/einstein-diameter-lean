import EinsteinSmallDiameter.AHL2.GroupLeaves

/-! Aux for lemma AL1 (`alt_eq_zero_of_T1_T2`). -/

namespace EinsteinSmallDiameter.AHL2.AlgebraLeavesAL1Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- the real basis `(1,0),(i,0),(0,1),(0,i)` -/
noncomputable def B : Module.Basis (Fin 2 ⊕ Fin 2) ℝ C2 :=
  Complex.basisOneI.prod Complex.basisOneI

theorem T1_B : ∀ x, T1 (B x) = (match x with | Sum.inl _ => (1:ℝ) | Sum.inr _ => -1) • B x := by
  intro x
  rcases x with i | i <;> fin_cases i <;>
    simp [B, T1, Prod.ext_iff]

theorem T2_B : ∀ x, T2 (B x) = (match x with | Sum.inl 0 => (1:ℝ) | Sum.inl 1 => -1 | Sum.inr 0 => 1 | Sum.inr 1 => -1) • B x := by
  intro x
  rcases x with i | i <;> fin_cases i <;>
    simp [B, T2, Prod.ext_iff]

theorem alt_eq_zero_of_T1_T2 (φ : C2 [⋀^Fin 2]→L[ℝ] ℝ) (h1 : ∀ v w : C2, φ ![T1 v, T1 w] = φ ![v, w])
    (h2 : ∀ v w : C2, φ ![T2 v, T2 w] = φ ![v, w]) : φ = 0 := by
  have key : ∀ x y, φ ![B x, B y] = 0 := by
    intro x y
    have a1 := h1 (B x) (B y)
    have a2 := h2 (B x) (B y)
    rw [T1_B, T1_B] at a1
    rw [T2_B, T2_B] at a2
    have e1 : ∀ (s t : ℝ) (v w : C2), φ ![s • v, t • w] = s * t * φ ![v, w] := by
      intro s t v w
      have := φ.toContinuousMultilinearMap.map_smul_univ ![s, t] ![v, w]
      have hh : (fun i => (![s, t] : Fin 2 → ℝ) i • (![v, w] : Fin 2 → C2) i) = ![s • v, t • w] := by
        funext i; fin_cases i <;> simp
      rw [hh] at this
      simpa [Fin.prod_univ_two] using this
    rw [e1] at a1 a2
    by_cases hxy : x = y
    · subst hxy
      exact φ.map_eq_zero_of_not_injective _ (by
        intro hi; have := @hi 0 1 rfl; exact absurd this (by decide))
    · rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        simp at hxy a1 a2 ⊢ <;> first | linarith | skip
  apply ContinuousAlternatingMap.toContinuousMultilinearMap_injective
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => B)
  intro v
  have hv : (fun i => B (v i)) = ![B (v 0), B (v 1)] := by
    funext i; fin_cases i <;> rfl
  show φ (fun i => B (v i)) = 0
  rw [hv]
  exact key _ _

end EinsteinSmallDiameter.AHL2.AlgebraLeavesAL1Aux1
