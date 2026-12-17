import EinsteinSmallDiameter.Construction.PrequantumPLDefs

/-!
# Elements of `Π` act affinely (helper for `identChain_inHcirc`)

Every element of `Π` maps affine combinations (in the coordinates `y`) to the same affine combinations of the
images, hence maps the triangle `triSet p q r` onto `triSet (g p) (g q) (g r)`.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

/-- `g` commutes with the affine combinations of three points. -/
def IsAffMap (g : Equiv.Perm H) : Prop :=
  ∀ (p q r : H) (s t : ℝ), g (affComb p q r s t) = affComb (g p) (g q) (g r) s t

/-- The elements acting affinely form a subgroup of the permutations of `H`. -/
def affSub : Subgroup (Equiv.Perm H) where
  carrier := {g | IsAffMap g}
  mul_mem' := by
    intro g h hg hh p q r s t
    simp only [Equiv.Perm.mul_apply]
    rw [hh, hg]
  one_mem' := by
    intro p q r s t
    simp
  inv_mem' := by
    intro g hg p q r s t
    have h := hg (g⁻¹ p) (g⁻¹ q) (g⁻¹ r) s t
    simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
    rw [← h]; simp

lemma L_isAff (γ : H) : IsAffMap (L γ) := by
  intro p q r s t
  ext <;> simp [affComb] <;> ring

lemma theta1_isAff : IsAffMap theta1 := by
  intro p q r s t
  ext <;> simp [affComb, theta1_apply] <;> ring

lemma theta2_isAff : IsAffMap theta2 := by
  intro p q r s t
  ext <;> simp [affComb, theta2_apply] <;> ring

lemma Pi_isAff {g : Equiv.Perm H} (hg : g ∈ Pi) : IsAffMap g := by
  have : Pi ≤ affSub := by
    unfold Pi
    rw [Subgroup.closure_le]
    rintro _ (⟨γ, _, rfl⟩ | h)
    · exact L_isAff γ
    · rcases h with rfl | rfl
      · exact theta1_isAff
      · exact theta2_isAff
  exact this hg

end EinsteinSmallDiameter.Construction.PrequantumCert
