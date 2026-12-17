import EinsteinSmallDiameter.Nil.Lattice
import EinsteinSmallDiameter.Construction.PrequantumCert

/-!
# Definitions of the presentation of `Π` (split from `PrequantumGroup.lean`)

The generators `piGen`, their membership in `Π` (`piGen_mem`), `evalWord`, and the proof that the 30
relators are trivial in `Π` (`relators_trivial`), in the namespace of `PrequantumGroup.lean`, so that the helper files `PrequantumGroupAux*.lean` of the proof of `presentation_lift` can import them.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil

/-- The generators `t₁, t₂, a, b, c, d, z, w` of `Π`: `θ₁`, `θ₂` and the left translations
by `(0,2,0,2,0,0)`, `(0,2,0,−2,0,0)`, `(0,0,2,0,2,0)`, `(0,0,2,0,−2,0)`, `(2,0,0,0,0,2)`, `(2,0,0,0,0,−2)`. -/
def piGen : Fin 8 → Equiv.Perm H :=
  ![theta1, theta2, L ⟨0, 2, 0, 2, 0, 0⟩, L ⟨0, 2, 0, -2, 0, 0⟩, L ⟨0, 0, 2, 0, 2, 0⟩,
    L ⟨0, 0, 2, 0, -2, 0⟩, L ⟨2, 0, 0, 0, 0, 2⟩, L ⟨2, 0, 0, 0, 0, -2⟩]

lemma L_gam_mem_Pi {x : H} (u v m n p r : ℤ) (h1 : (u - v) % 2 = 0) (h2 : (m - n) % 2 = 0)
    (h3 : (p - r) % 2 = 0) (hx : x = gam u v m n p r) : L x ∈ Pi := by
  subst hx
  exact Subgroup.subset_closure (Or.inl (L_mem_GammaP (gam_mem h1 h2 h3)))

/-- **Lemma (P2).** The generators lie in `Π`.

Proof plan: `θ₁, θ₂ ∈ Π` by `Subgroup.subset_closure`; the translations are `L (gam u v m n p r)` with
`gam_mem` (the congruences of the definition of `Γ` hold), then `L_mem_GammaP` and `Subgroup.subset_closure`. -/
theorem piGen_mem (i : Fin 8) : piGen i ∈ Pi := by
  fin_cases i
  · exact Subgroup.subset_closure (Or.inr (Or.inl rfl))
  · exact Subgroup.subset_closure (Or.inr (Or.inr rfl))
  · exact L_gam_mem_Pi 0 0 1 1 0 0 (by omega) (by omega) (by omega) (by ext <;> simp [gam])
  · exact L_gam_mem_Pi 0 0 1 (-1) 0 0 (by omega) (by omega) (by omega) (by ext <;> simp [gam])
  · exact L_gam_mem_Pi 0 0 0 0 1 1 (by omega) (by omega) (by omega) (by ext <;> simp [gam])
  · exact L_gam_mem_Pi 0 0 0 0 1 (-1) (by omega) (by omega) (by omega) (by ext <;> simp [gam])
  · exact L_gam_mem_Pi 1 1 0 0 0 0 (by omega) (by omega) (by omega) (by ext <;> simp [gam])
  · exact L_gam_mem_Pi 1 (-1) 0 0 0 0 (by omega) (by omega) (by omega) (by ext <;> simp [gam])

/-- The generators as elements of the subgroup `Π`. -/
def piGenSub (i : Fin 8) : Pi := ⟨piGen i, piGen_mem i⟩

/-- Evaluation of a word `[(i₁, e₁), …]` at an assignment `f` of the generators: `f i₁ ^ e₁ ⋯`. -/
def evalWord {E : Type*} [Group E] (f : Fin 8 → E) (w : List (Fin 8 × ℤ)) : E :=
  (w.map fun p => f p.1 ^ p.2).prod

lemma theta1_inv_apply (y : H) :
    theta1⁻¹ y = ⟨-y.y1, -y.y2, y.y3 - 2, -y.y4, y.y5, -y.y6 + 2 * y.y4⟩ := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, theta1_apply]; ext <;> simp

lemma theta2_inv_apply (y : H) :
    theta2⁻¹ y = ⟨-y.y1 - 2 * (-y.y3), y.y2 - 2, -y.y3, y.y4, -y.y5, -y.y6 + 2 * y.y5⟩ := by
  rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, theta2_apply]; ext <;> simp

lemma theta1_symm_apply (y : H) : (Equiv.symm theta1) y = theta1⁻¹ y := rfl
lemma theta2_symm_apply (y : H) : (Equiv.symm theta2) y = theta2⁻¹ y := rfl

/-- **Lemma (P2, computation).** The 30 relators are trivial in `Π` (exact computation).

Proof plan: one lemma per relator; `Equiv.ext`, `theta1_apply`, `theta2_apply`, `L` applied, `H.ext`,
`ring`. The words have length at most 10. -/
theorem relators_trivial (j : Fin 30) : evalWord piGen (relWord j) = 1 := by
  fin_cases j
  all_goals
    apply Equiv.ext; intro y
    simp [evalWord, relWord, piGen, theta1_apply, theta2_apply, theta1_inv_apply, theta2_inv_apply,
      theta1_symm_apply, theta2_symm_apply, ← L_inv]
    try (ext <;> simp <;> ring)

/- `normalWord`, `normalWord_mem` live here so that the
generated `PrequantumPL*` files and everything after them do not depend on `presentation_lift`. -/

/-- The normal word `g₁^{e₁} ⋯ g₈^{e₈}` of an exponent vector (the group elements of the identity data are
given in this form). -/
def normalWord (ex : Fin 8 → ℤ) : Equiv.Perm H :=
  (List.ofFn fun i => piGen i ^ ex i).prod

/-- Normal words lie in `Π`. -/
theorem normalWord_mem (ex : Fin 8 → ℤ) : normalWord ex ∈ Pi := by
  unfold normalWord
  apply Subgroup.list_prod_mem
  intro g hg
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact Subgroup.zpow_mem Pi (piGen_mem i) _

end EinsteinSmallDiameter.Construction.PrequantumCert
