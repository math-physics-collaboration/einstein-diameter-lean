import EinsteinSmallDiameter.G2.HodgeItems

/-!
# Pointwise identity: `⋆(φ ∧ β) = 2β` for `β = ι_Z φ ∈ Λ²₇`
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- `∑_{c₀c₁} (ι_u φ)_{c} ψ_{b c} = 4 (ι_u φ)_b` (components). -/
theorem sum_iota_psi (u : E7) (x0 x1 : Fin 7) :
    ∑ y0, ∑ y1, (∑ p, (phiC p y0 y1 : ℝ) * coord p u) * (psiC x0 x1 y0 y1 : ℝ) =
      4 * ∑ p, (phiC p x0 x1 : ℝ) * coord p u := by
  have h1 : ∀ x2 x3 : Fin 7, (∑ j, (phiC j x2 x3 : ℝ) * coord j u) * (psiC x0 x1 x2 x3 : ℝ) =
      ∑ j, coord j u * ((phiC j x2 x3 : ℝ) * (psiC x0 x1 x2 x3 : ℝ)) := by
    intro x2 x3
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => by ring)
  simp_rw [h1]
  have h2 : ∀ x2 : Fin 7, ∑ x3, ∑ j, coord j u * ((phiC j x2 x3 : ℝ) * (psiC x0 x1 x2 x3 : ℝ)) =
      ∑ j, ∑ x3, coord j u * ((phiC j x2 x3 : ℝ) * (psiC x0 x1 x2 x3 : ℝ)) :=
    fun x2 => Finset.sum_comm
  simp_rw [h2]
  rw [Finset.sum_comm]
  have h3 : ∀ j : Fin 7, ∑ x2, ∑ x3, coord j u * ((phiC j x2 x3 : ℝ) * (psiC x0 x1 x2 x3 : ℝ)) =
      coord j u * (4 * (phiC j x0 x1 : ℝ)) := by
    intro j
    rw [← phiC_psiC_two_real j x0 x1, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun x2 _ => by rw [Finset.mul_sum])
  simp_rw [h3, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

/-- `ψ₀(e_{b₀}, e_{b₁}, e_{c₀}, e_{c₁}) = ψ_{b₀b₁c₀c₁}`, for `(k, l) = (2, 2)`. -/
theorem psi0_append_22 (b c : Fin 2 → Fin 7) (h : 2 + 2 = 4) :
    psi0 (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) =
      psiC (b 0) (b 1) (c 0) (c 1) := by
  have : (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) =
      ![e (b 0), e (b 1), e (c 0), e (c 1)] := by
    funext i; fin_cases i <;> rfl
  rw [this, psi0_e]

/-- `⟨α ∧ ι_u φ, ψ⟩ = 2 ⟨α, ι_u φ⟩` for every two-form `α` (components). -/
theorem inner_wedge_iota_iota (u : E7) (α : E7 [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner E7 4 (wedgeN (show 2 + 2 = 4 from rfl) α (phi0.curryLeft u)) psi0 =
      2 * alternatingFormInner E7 2 α (phi0.curryLeft u) := by
  rw [inner_wedgeN_expand, inner_expand, sum_pi_two, sum_pi_two]
  simp only [psi0_append_22, sum_pi_two, ecoef_interior_phi0, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have e : ∀ x0 x1 : Fin 7, ∑ y0 : Fin 7, ∑ y1 : Fin 7, (ecoef α ![x0, x1] *
      ∑ p, (phiC p y0 y1 : ℝ) * coord p u) * (psiC x0 x1 y0 y1 : ℝ) = ecoef α ![x0, x1] *
      (4 * ∑ p, (phiC p x0 x1 : ℝ) * coord p u) := by
    intro x0 x1
    rw [← sum_iota_psi u x0 x1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun y0 _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun y1 _ => by ring)
  simp_rw [e]
  norm_num [Nat.factorial]
  simp_rw [mul_left_comm _ (4 : ℝ), ← Finset.mul_sum]
  ring

/-- **`(ι_Z φ) ∧ φ = 2 ⋆(ι_Z φ)`** (`φ = φ₀`), in degree `5`. -/
theorem iota_phi0_wedge_phi0 (u : E7) :
    wedgeN (show 2 + 3 = 5 from rfl) (phi0.curryLeft u) phi0 =
      (2 : ℝ) • o7.formHodgeStar (deg7 (show 2 + 5 = 7 from rfl)) (phi0.curryLeft u) := by
  refine wedge_ext (k := 2) (l := 5) (show 2 + 5 = 7 from rfl) _ _ (fun α w => ?_)
  rw [wedgeN_assoc (show 2 + 2 = 4 from rfl) (show 2 + 3 = 5 from rfl) (show 2 + 5 = 7 from rfl)
    (show 4 + 3 = 7 from rfl), wedgeN_apply, wedgeN_apply]
  rw [wedge_phi0_of_four, wedge_smul_right_apply, o7.wedge_formHodgeStar_apply,
    inner_wedge_iota_iota, vol_cast_cast', vol_cast_cast]
  ring

/-- **Pointwise identity: `⋆(φ ∧ β) = 2β` for `β = ι_Z φ ∈ Λ²₇`** (`φ = φ₀`; the identity
`⋆(φ ∧ β) = 2β₇ - β₁₄` restricted to `β₁₄ = 0`, `β = β₇ = ι_Z φ`). -/
theorem hodgeStar_phi0_wedge_iota (u : E7) :
    o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
        (wedgeN (show 3 + 2 = 5 from rfl) phi0 (phi0.curryLeft u)) =
      (2 : ℝ) • phi0.curryLeft u := by
  have hc : wedgeN (show 3 + 2 = 5 from rfl) phi0 (phi0.curryLeft u) =
      wedgeN (show 2 + 3 = 5 from rfl) (phi0.curryLeft u) phi0 := by
    ext v
    rw [wedgeN_apply, wedgeN_apply, ContinuousAlternatingMap.wedge_comm]
    simp only [Function.comp_def]
    norm_num
  rw [hc, iota_phi0_wedge_phi0, map_smul]
  have := o7.formHodgeStar_formHodgeStar (deg7 (show 2 + 5 = 7 from rfl))
    (deg7 (show 5 + 2 = 7 from rfl)) (phi0.curryLeft u)
  rw [this, show ((-1 : ℝ)) ^ (2 * 5) = 1 by norm_num, one_smul]

end G2
end EinsteinSmallDiameter
