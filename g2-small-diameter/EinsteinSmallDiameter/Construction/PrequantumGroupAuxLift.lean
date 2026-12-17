import EinsteinSmallDiameter.Construction.PrequantumGroupAuxH

/-!
# Assembly of `presentation_lift` (stage 4)

`φ g := W_E (ν g)` where `ν g` is the normal vector of `g ∈ Π`; multiplicativity follows from the tables
`W n * f i = W (rm_i n)` (in `E` and in `Perm H`) by induction on the generators (`Subgroup.closure_induction_right`).
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
namespace GroupAux

open EinsteinSmallDiameter.Nil

theorem WH_mem_of (S : Subgroup (Equiv.Perm H)) (hS : ∀ i, piGen i ∈ S) (n : Nrm) : WH n ∈ S := by
  simp only [WH, Nrm.W, mul_one]
  exact S.mul_mem (S.zpow_mem (hS 0) _) (S.mul_mem (S.zpow_mem (hS 1) _)
    (S.mul_mem (S.zpow_mem (hS 2) _) (S.mul_mem (S.zpow_mem (hS 3) _)
    (S.mul_mem (S.zpow_mem (hS 4) _) (S.mul_mem (S.zpow_mem (hS 5) _)
    (S.mul_mem (S.zpow_mem (hS 6) _) (S.zpow_mem (hS 7) _)))))))

theorem WH_zero : WH ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = 1 := by simp [WH, Nrm.W]

open Classical in
/-- The normal vector of a permutation in `Π` (junk elsewhere). -/
noncomputable def nuPi (π : Equiv.Perm H) : Nrm :=
  if h : π ∈ Pi then Classical.choose (exists_normal h) else ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

theorem nuPi_spec {π : Equiv.Perm H} (h : π ∈ Pi) : (nuPi π).IsN ∧ π = WH (nuPi π) := by
  unfold nuPi; rw [dif_pos h]; exact Classical.choose_spec (exists_normal h)

theorem nuPi_eq {π : Equiv.Perm H} {n : Nrm} (hn : n.IsN) (h : π = WH n) : nuPi π = n := by
  have hπ : π ∈ Pi := h ▸ WH_mem_of Pi piGen_mem n
  obtain ⟨hN, e⟩ := nuPi_spec hπ
  exact WH_injective hN hn (e.symm.trans h)

/-- The normal word of `n` in `E`. -/
def WE {E : Type*} [Group E] (f : Fin 8 → E) (n : Nrm) : E :=
  Nrm.W (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) n 1

/-- The candidate for the homomorphism, as a function on all permutations. -/
noncomputable def phi0 {E : Type*} [Group E] (f : Fin 8 → E) (π : Equiv.Perm H) : E :=
  WE f (nuPi π)

variable {E : Type*} [Group E]

theorem phi0_one (f : Fin 8 → E) : phi0 f 1 = 1 := by
  have h := nuPi_eq (π := 1) (n := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩) ⟨Or.inl rfl, Or.inl rfl⟩ WH_zero.symm
  simp [phi0, h, WE, Nrm.W]

theorem phi0_mul_gen (f : Fin 8 → E) (hf : ∀ j, evalWord f (relWord j) = 1) {π : Equiv.Perm H}
    (hπ : π ∈ Pi) (i : Fin 8) : phi0 f (π * piGen i) = phi0 f π * f i := by
  obtain ⟨hN, e⟩ := nuPi_spec hπ
  have h1 : π * piGen i = WH (Nrm.rm i (nuPi π)) := by
    have : π * piGen i = WH (nuPi π) * piGen i := by rw [← e]
    exact this.trans (tabW i _ hN)
  have h2 := nuPi_eq (Nrm.rm_isN i _ hN) h1
  simp only [phi0]
  rw [h2]
  exact (tabE f hf i _ hN).symm

theorem phi0_mul_gen_inv (f : Fin 8 → E) (hf : ∀ j, evalWord f (relWord j) = 1)
    {π : Equiv.Perm H} (hπ : π ∈ Pi) (i : Fin 8) :
    phi0 f (π * (piGen i)⁻¹) = phi0 f π * (f i)⁻¹ := by
  have hπ' : π * (piGen i)⁻¹ ∈ Pi := mul_mem hπ (inv_mem (piGen_mem i))
  have h := phi0_mul_gen f hf hπ' i
  rw [inv_mul_cancel_right] at h
  rw [h, mul_inv_cancel_right]

/-- **The lift** (stage 4). -/
theorem presentation_lift_core (f : Fin 8 → E) (hf : ∀ j, evalWord f (relWord j) = 1) :
    ∃ φ : Pi →* E, ∀ i, φ (piGenSub i) = f i := by
  have hcl : ∀ π ∈ Pi, π ∈ Subgroup.closure (Set.range piGen) := fun π hπ => by
    obtain ⟨n, -, rfl⟩ := exists_normal hπ
    exact WH_mem_of (Subgroup.closure (Set.range piGen))
      (fun i => Subgroup.subset_closure ⟨i, rfl⟩) n
  have hle : Subgroup.closure (Set.range piGen) ≤ Pi :=
    (Subgroup.closure_le Pi).mpr (by rintro _ ⟨i, rfl⟩; exact piGen_mem i)
  have key : ∀ h (hh : h ∈ Subgroup.closure (Set.range piGen)), ∀ g ∈ Pi,
      phi0 f (g * h) = phi0 f g * phi0 f h := by
    intro h hh
    refine Subgroup.closure_induction_right
      (p := fun h _ => ∀ g ∈ Pi, phi0 f (g * h) = phi0 f g * phi0 f h) ?_ ?_ ?_ hh
    · intro g hg; simp [phi0_one]
    · rintro y hy z ⟨i, rfl⟩ ih g hg
      have hy' : y ∈ Pi := hle hy
      rw [← mul_assoc, phi0_mul_gen f hf (mul_mem hg hy') i, ih g hg,
        phi0_mul_gen f hf hy' i, mul_assoc]
    · rintro y hy z ⟨i, rfl⟩ ih g hg
      have hy' : y ∈ Pi := hle hy
      rw [← mul_assoc, phi0_mul_gen_inv f hf (mul_mem hg hy') i, ih g hg,
        phi0_mul_gen_inv f hf hy' i, mul_assoc]
  refine ⟨{ toFun := fun g => phi0 f g.1
            map_one' := phi0_one f
            map_mul' := fun g h => key h.1 (hcl _ h.2) g.1 g.2 }, fun i => ?_⟩
  show phi0 f (piGen i) = f i
  have := phi0_mul_gen f hf (Subgroup.one_mem Pi) i
  rw [one_mul, phi0_one, one_mul] at this
  exact this

end GroupAux
end EinsteinSmallDiameter.Construction.PrequantumCert
