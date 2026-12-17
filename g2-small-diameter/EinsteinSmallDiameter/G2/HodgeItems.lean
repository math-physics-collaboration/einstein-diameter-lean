import EinsteinSmallDiameter.G2.HodgeWedge

/-!
# The pointwise identities: norms and contraction identities with the library's `⋆`, `∧`, `ι`
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- A sum over `Fin 1 → Fin 7`. -/
theorem sum_pi_one (g : (Fin 1 → Fin 7) → ℝ) : ∑ a, g a = ∑ i, g ![i] := by
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- `(u♭)_b = uᵇ⁰`. -/
theorem ecoef_flat (u : E7) (b : Fin 1 → Fin 7) : ecoef (flat u) b = coord (b 0) u := by
  simp [ecoef, flat, inner_e_right]

/-- `(ι_u ψ₀)_{c} = ∑ᵢ ψ_{i c₀ c₁ c₂} uⁱ`. -/
theorem ecoef_interior_psi0 (u : E7) (c : Fin 3 → Fin 7) :
    ecoef (psi0.curryLeft u) c = ∑ i, (psiC i (c 0) (c 1) (c 2) : ℝ) * coord i u := by
  have h : (Matrix.vecCons u (fun i => e (c i))) = ![u, e (c 0), e (c 1), e (c 2)] := by
    funext i; fin_cases i <;> rfl
  rw [ecoef, ContinuousAlternatingMap.curryLeft_apply_apply, h, psi0_apply]
  simp

/-- If `∑ₓ A_p(x) A_q(x) = c δ_{pq}` then `∑ₓ (∑ᵢ Aᵢ(x) uⁱ)(∑ⱼ Aⱼ(x) vʲ) = c ⟪u, v⟫`. -/
theorem sum_bilinear_contract {ι : Type*} [Fintype ι] (A : Fin 7 → ι → ℝ) (c : ℝ)
    (h : ∀ p q : Fin 7, ∑ x, A p x * A q x = c * (dl p q : ℝ)) (u v : E7) :
    ∑ x, (∑ i, A i x * coord i u) * (∑ j, A j x * coord j v) = c * ⟪u, v⟫ := by
  calc ∑ x, (∑ i, A i x * coord i u) * (∑ j, A j x * coord j v)
      = ∑ x, ∑ i, ∑ j, (coord i u * coord j v) * (A i x * A j x) := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    _ = ∑ i, ∑ j, ∑ x, (coord i u * coord j v) * (A i x * A j x) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact Finset.sum_comm
    _ = ∑ i, ∑ j, (coord i u * coord j v) * (c * (dl i j : ℝ)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [← Finset.mul_sum, h]
    _ = c * ⟪u, v⟫ := by
        rw [inner_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [dl, Finset.sum_ite_eq]
        ring

/-- **`⟨ι_u φ, ι_v φ⟩ = 3 ⟪u, v⟫`**; in particular `|ι_u φ|² = 3 |u|²`. -/
theorem inner_interior_phi0 (u v : E7) :
    alternatingFormInner E7 2 (phi0.curryLeft u) (phi0.curryLeft v) = 3 * ⟪u, v⟫ := by
  rw [inner_expand, sum_pi_two]
  simp only [ecoef_interior_phi0, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := sum_bilinear_contract (ι := Fin 7 × Fin 7) (fun i x => (phiC i x.1 x.2 : ℝ)) 6
    (fun p q => by
      rw [Fintype.sum_prod_type]; exact phiC_contract_two_real p q) u v
  rw [Fintype.sum_prod_type] at this
  rw [this]
  norm_num [Nat.factorial]
  ring

/-- **`⟨ι_u ψ, ι_v ψ⟩ = 4 ⟪u, v⟫`**; in particular `|ι_u ψ|² = 4 |u|²`. -/
theorem inner_interior_psi0 (u v : E7) :
    alternatingFormInner E7 3 (psi0.curryLeft u) (psi0.curryLeft v) = 4 * ⟪u, v⟫ := by
  rw [inner_expand, sum_pi_three]
  simp only [ecoef_interior_psi0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have := sum_bilinear_contract (ι := Fin 7 × Fin 7 × Fin 7)
    (fun i x => (psiC i x.1 x.2.1 x.2.2 : ℝ)) 24
    (fun p q => by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
      have := congrArg (Int.cast : ℤ → ℝ) (psiC_contract_three p q)
      push_cast at this
      exact this) u v
  simp only [Fintype.sum_prod_type] at this
  rw [this]
  norm_num [Nat.factorial]
  ring


/-- If `∑ₓ A_p(x) A_q(x) = c δ_{pq}` then
`∑ᵢ aᵢ ∑ₓ (∑ₚ Aₚ(x) uᵖ) Aᵢ(x) = c ∑ᵢ aᵢ uⁱ`. -/
theorem sum_linear_contract {ι : Type*} [Fintype ι] (A : Fin 7 → ι → ℝ) (c : ℝ)
    (h : ∀ p q : Fin 7, ∑ x, A p x * A q x = c * (dl p q : ℝ)) (u : E7) (a : Fin 7 → ℝ) :
    ∑ i, a i * ∑ x, (∑ p, A p x * coord p u) * A i x = c * ∑ i, a i * coord i u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : ∑ x, (∑ p, A p x * coord p u) * A i x = c * coord i u := by
    calc ∑ x, (∑ p, A p x * coord p u) * A i x
        = ∑ x, ∑ p, coord p u * (A p x * A i x) := by
          refine Finset.sum_congr rfl (fun x _ => ?_)
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun p _ => by ring)
      _ = ∑ p, coord p u * ∑ x, A p x * A i x := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun p _ => by rw [Finset.mul_sum])
      _ = c * coord i u := by
          simp_rw [h]
          simp [dl]
          ring
  rw [this]; ring

/-- `φ₀(e_{b₀}, e_{c₀}, e_{c₁}) = φ_{b₀c₀c₁}`, in the form produced by `inner_wedgeN_expand`
with `(k, l) = (1, 2)`. -/
theorem phi0_append_12 (b : Fin 1 → Fin 7) (c : Fin 2 → Fin 7) (h : 1 + 2 = 3) :
    phi0 (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) =
      phiC (b 0) (c 0) (c 1) := by
  have : (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) =
      ![e (b 0), e (c 0), e (c 1)] := by
    funext i; fin_cases i <;> rfl
  rw [this, phi0_e]

/-- `ψ₀(e_{b₀}, e_{c₀}, e_{c₁}, e_{c₂}) = ψ_{b₀c₀c₁c₂}`, for `(k, l) = (1, 3)`. -/
theorem psi0_append_13 (b : Fin 1 → Fin 7) (c : Fin 3 → Fin 7) (h : 1 + 3 = 4) :
    psi0 (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) =
      psiC (b 0) (c 0) (c 1) (c 2) := by
  have : (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) =
      ![e (b 0), e (c 0), e (c 1), e (c 2)] := by
    funext i; fin_cases i <;> rfl
  rw [this, psi0_e]

/-- Volumes along two degree casts. -/
theorem vol_cast_cast {a : ℕ} (w : Fin 7 → E7) (h : a = 7) (h' : 7 = a) :
    o7.volumeForm ((w ∘ Fin.cast h) ∘ ⇑(finCongr h')) = o7.volumeForm w := by
  congr 1

/-- `⟨α ∧ ι_u φ, φ⟩ = 3 ⟨α, u♭⟩` for a one-form `α` (components). -/
theorem inner_wedge_iota_phi0 (u : E7) (α : E7 [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner E7 3 (wedgeN (show 1 + 2 = 3 from rfl) α (phi0.curryLeft u)) phi0 =
      3 * alternatingFormInner E7 1 α (flat u) := by
  rw [inner_wedgeN_expand, inner_expand, sum_pi_one, sum_pi_one]
  simp only [phi0_append_12, sum_pi_two, ecoef_interior_phi0, ecoef_flat, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have key := sum_linear_contract (ι := Fin 7 × Fin 7) (fun p x => (phiC p x.1 x.2 : ℝ)) 6
    (fun p q => by rw [Fintype.sum_prod_type]; exact phiC_contract_two_real p q) u
    (fun i => ecoef α ![i])
  simp only [Fintype.sum_prod_type] at key
  have e : ∀ i : Fin 7, ∑ x : Fin 7, ∑ y : Fin 7, (ecoef α ![i] * ∑ p, (phiC p x y : ℝ) *
      coord p u) * (phiC i x y : ℝ) = ecoef α ![i] * ∑ x : Fin 7, ∑ y : Fin 7,
      (∑ p, (phiC p x y : ℝ) * coord p u) * (phiC i x y : ℝ) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y _ => by ring)
  simp_rw [e]
  rw [key]
  norm_num [Nat.factorial]
  ring


theorem wedge_smul_right_apply {k l : ℕ} (c : ℝ) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (γ : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin (k + l) → E7) :
    α.wedge (c • γ) v = c * α.wedge γ v := by
  rw [ContinuousAlternatingMap.wedge_smul_right]; rfl

/-- **Pointwise identity, item 4:`(ι_Z φ) ∧ ψ = 3 ⋆Z♭`** (`φ = φ₀`, `ψ = ψ₀`); the left side is
the library's wedge read in degree `6`. -/
theorem iota_phi0_wedge_psi0 (u : E7) :
    wedgeN (show 2 + 4 = 6 from rfl) (phi0.curryLeft u) psi0 =
      (3 : ℝ) • o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat u) := by
  refine wedge_ext (k := 1) (l := 6) (show 1 + 6 = 7 from rfl) _ _ (fun α w => ?_)
  rw [wedgeN_assoc (show 1 + 2 = 3 from rfl) (show 2 + 4 = 6 from rfl) (show 1 + 6 = 7 from rfl)
    (show 3 + 4 = 7 from rfl), wedgeN_apply, wedgeN_apply]
  rw [← hodgeStar_phi0, o7.wedge_formHodgeStar_apply, wedge_smul_right_apply,
    o7.wedge_formHodgeStar_apply, inner_wedge_iota_phi0]
  rw [vol_cast_cast]
  ring

/-- Volumes along two `Fin.cast`s. -/
theorem vol_cast_cast' {a : ℕ} (w : Fin 7 → E7) (h : a = 7) (h' : 7 = a) :
    o7.volumeForm ((w ∘ Fin.cast h) ∘ Fin.cast h') = o7.volumeForm w := by
  congr 1

/-- `⟨α ∧ ι_u ψ, ψ⟩ = 4 ⟨α, u♭⟩` for a one-form `α` (components). -/
theorem inner_wedge_iota_psi0 (u : E7) (α : E7 [⋀^Fin 1]→L[ℝ] ℝ) :
    alternatingFormInner E7 4 (wedgeN (show 1 + 3 = 4 from rfl) α (psi0.curryLeft u)) psi0 =
      4 * alternatingFormInner E7 1 α (flat u) := by
  rw [inner_wedgeN_expand, inner_expand, sum_pi_one, sum_pi_one]
  simp only [psi0_append_13, sum_pi_three, ecoef_interior_psi0, ecoef_flat, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have key := sum_linear_contract (ι := Fin 7 × Fin 7 × Fin 7)
    (fun p x => (psiC p x.1 x.2.1 x.2.2 : ℝ)) 24
    (fun p q => by
      simp only [Fintype.sum_prod_type]
      have := congrArg (Int.cast : ℤ → ℝ) (psiC_contract_three p q)
      push_cast at this
      exact this) u (fun i => ecoef α ![i])
  simp only [Fintype.sum_prod_type] at key
  have e : ∀ i : Fin 7, ∑ x : Fin 7, ∑ y : Fin 7, ∑ z : Fin 7, (ecoef α ![i] *
      ∑ p, (psiC p x y z : ℝ) * coord p u) * (psiC i x y z : ℝ) = ecoef α ![i] *
      ∑ x : Fin 7, ∑ y : Fin 7, ∑ z : Fin 7,
      (∑ p, (psiC p x y z : ℝ) * coord p u) * (psiC i x y z : ℝ) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  simp_rw [e]
  rw [key]
  norm_num [Nat.factorial]
  ring

/-- **Pointwise identity, item 3:`(ι_Z ψ) ∧ φ = 4 ⋆Z♭`** (`φ = φ₀`, `ψ = ψ₀`); the left side is
the library's wedge read in degree `6`. -/
theorem iota_psi0_wedge_phi0 (u : E7) :
    wedgeN (show 3 + 3 = 6 from rfl) (psi0.curryLeft u) phi0 =
      (4 : ℝ) • o7.formHodgeStar (deg7 (show 1 + 6 = 7 from rfl)) (flat u) := by
  refine wedge_ext (k := 1) (l := 6) (show 1 + 6 = 7 from rfl) _ _ (fun α w => ?_)
  rw [wedgeN_assoc (show 1 + 3 = 4 from rfl) (show 3 + 3 = 6 from rfl) (show 1 + 6 = 7 from rfl)
    (show 4 + 3 = 7 from rfl), wedgeN_apply, wedgeN_apply]
  rw [wedge_phi0_of_four, wedge_smul_right_apply, o7.wedge_formHodgeStar_apply,
    inner_wedge_iota_psi0, vol_cast_cast', vol_cast_cast]
  ring

end G2
end EinsteinSmallDiameter
