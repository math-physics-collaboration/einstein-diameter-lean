import EinsteinSmallDiameter.Existence.CoreStep1HarmPt

open scoped RealInnerProductSpace
open Module TauCeti

/-!
# Pointwise G₂ algebra at the standard form `φ₀` for `CorePi7` (helper of `CorePi7.lean`)

Method: `⟨α, ⋆(β ∧ φ₀)⟩ = ⟨α ∧ β, ψ₀⟩` (`inner_star_wedge_phi0`); for `β ⟂ Λ²₇` the coefficient form
of `ψ₀` and `φ_{ijl}φ_{abl} = δδ - δδ + ψ_{ijab}` (`G2.phiC_phiC`) give `⟨α∧β, ψ₀⟩ = -⟨α, β⟩`
(`inner_wedge_psi_of_perp`), hence `⋆(β ∧ φ₀) = -β` (`star_wedge_phi0_of_perp`), `⋆β = -β ∧ φ₀`
(`star_eq_neg_wedge_phi0`); `β ∧ ψ₀ = 0 ⇔ β ⟂ Λ²₇` (`wedge_psi0_eq_zero_iff`);
`wedge_psi0_zero_of_inner` is the `P8` identity.
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace CorePi7Aux2
open G2 E7 CoreStep1HarmPt

theorem ecoef_swap2 (β : E7 [⋀^Fin 2]→L[ℝ] ℝ) (x y : Fin 7) :
    ecoef β ![y, x] = - ecoef β ![x, y] := by
  unfold ecoef
  have h : (fun i => e (![y, x] i)) = (fun i => e (![x, y] i)) ∘ (Equiv.swap (0 : Fin 2) 1) := by
    funext i; fin_cases i <;> rfl
  rw [h]
  exact β.toAlternatingMap.map_swap (v := fun i => e (![x, y] i)) (by decide : (0 : Fin 2) ≠ 1)

theorem phiC_cyc (i j l : Fin 7) : phiC i j l = phiC l i j := by
  rw [phiC_swap₁₂ i j l, phiC_swap₀₁ i l j]; simp

theorem psi_contract_perp (b : Fin 7 → Fin 7 → ℝ) (hs : ∀ x y, b y x = - b x y)
    (hb : ∀ m : Fin 7, ∑ y0, ∑ y1, b y0 y1 * (phiC m y0 y1 : ℝ) = 0) (x0 x1 : Fin 7) :
    ∑ y0, ∑ y1, b y0 y1 * (psiC x0 x1 y0 y1 : ℝ) = -2 * b x0 x1 := by
  have h1 : ∀ y0 y1 : Fin 7, (psiC x0 x1 y0 y1 : ℝ) =
      (∑ l, (phiC x0 x1 l : ℝ) * (phiC l y0 y1 : ℝ)) - ((dl x0 y0 : ℝ) * dl x1 y1 - dl x0 y1 * dl x1 y0) := by
    intro y0 y1
    have := congrArg (Int.cast : ℤ → ℝ) (phiC_phiC x0 x1 y0 y1)
    push_cast at this
    have e : ∀ l, (phiC y0 y1 l : ℝ) = phiC l y0 y1 := fun l => by rw [phiC_cyc y0 y1 l]
    simp only [e] at this
    linarith
  simp only [h1, mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ y0, ∑ y1, b y0 y1 * ∑ l, (phiC x0 x1 l : ℝ) * (phiC l y0 y1 : ℝ) = 0 := by
    have : ∀ y0 y1, b y0 y1 * ∑ l, (phiC x0 x1 l : ℝ) * (phiC l y0 y1 : ℝ) =
        ∑ l, (phiC x0 x1 l : ℝ) * (b y0 y1 * (phiC l y0 y1 : ℝ)) := fun y0 y1 => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    simp only [this]
    have e1 : ∑ y0 : Fin 7, ∑ y1 : Fin 7, ∑ l : Fin 7, (phiC x0 x1 l : ℝ) * (b y0 y1 * (phiC l y0 y1 : ℝ)) =
        ∑ y0 : Fin 7, ∑ l : Fin 7, ∑ y1 : Fin 7, (phiC x0 x1 l : ℝ) * (b y0 y1 * (phiC l y0 y1 : ℝ)) :=
      Finset.sum_congr rfl fun y0 _ => Finset.sum_comm
    rw [e1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp_rw [← Finset.mul_sum]
    rw [hb l, mul_zero]
  have h3a : ∑ y0 : Fin 7, ∑ y1 : Fin 7, b y0 y1 * ((dl x0 y0 : ℝ) * dl x1 y1) = b x0 x1 := by
    simp [dl, Finset.sum_ite_eq]
  have h3b : ∑ y0 : Fin 7, ∑ y1 : Fin 7, b y0 y1 * ((dl x0 y1 : ℝ) * dl x1 y0) = b x1 x0 := by
    simp [dl, Finset.sum_ite_eq]
  rw [h2, h3a, h3b, hs x0 x1]; ring

theorem inner_wedge_psi_of_perp (α β : E7 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ m, alternatingFormInner E7 2 β (phi0.curryLeft (e m)) = 0) :
    alternatingFormInner E7 4 (wedgeN (show 2 + 2 = 4 from rfl) α β) psi0 =
      - alternatingFormInner E7 2 α β := by
  have hb : ∀ m : Fin 7, ∑ y0, ∑ y1, ecoef β ![y0, y1] * (phiC m y0 y1 : ℝ) = 0 := by
    intro m
    have := h m
    rw [inner_expand, sum_pi_two] at this
    simp only [ecoef_interior_phi0, coord_e, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      ite_mul, one_mul, zero_mul] at this
    have h2 : (Nat.factorial 2 : ℝ)⁻¹ ≠ 0 := by norm_num [Nat.factorial]
    exact (mul_eq_zero.1 this).resolve_left h2
  have hk := psi_contract_perp (fun x y => ecoef β ![x, y]) (fun x y => ecoef_swap2 β x y) hb
  rw [inner_wedgeN_expand, inner_expand, sum_pi_two, sum_pi_two]
  simp only [psi0_append_22, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [sum_pi_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have e : ∀ x0 x1 : Fin 7, ∑ y0 : Fin 7, ∑ y1 : Fin 7, ecoef α ![x0, x1] * ecoef β ![y0, y1] *
      (psiC x0 x1 y0 y1 : ℝ) = ecoef α ![x0, x1] * (-2 * ecoef β ![x0, x1]) := by
    intro x0 x1
    rw [← hk x0 x1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y0 _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y1 _ => by ring
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  simp_rw [e]
  norm_num [Nat.factorial]
  have e2 : ∀ x : Fin 7, ∑ x_1 : Fin 7, ecoef α ![x, x_1] * (2 * ecoef β ![x, x_1]) =
      2 * ∑ x_1 : Fin 7, ecoef α ![x, x_1] * ecoef β ![x, x_1] := fun x => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e2, ← Finset.mul_sum]
  ring

/-- `u♭ ∧ (ϑ ∧ ψ₀)` on the standard frame is `-⟨ϑ, ι_uφ₀⟩`. -/
theorem wedge_flat_wedge_psi0 (u : E7) (ϑ : E7 [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeN (show 1 + 6 = 7 from rfl) (flat u) (wedgeN (show 2 + 4 = 6 from rfl) ϑ psi0)
      (fun i => e i) = -alternatingFormInner E7 2 ϑ (phi0.curryLeft u) := by
  rw [wedgeN_assoc (show 1 + 2 = 3 from rfl) (show 2 + 4 = 6 from rfl) (show 1 + 6 = 7 from rfl)
    (show 3 + 4 = 7 from rfl)]
  have hc : wedgeN (show 1 + 2 = 3 from rfl) (flat u) ϑ = wedgeN (show 2 + 1 = 3 from rfl) ϑ (flat u) := by
    ext w
    rw [wedgeN_comm (show 1 + 2 = 3 from rfl) (show 2 + 1 = 3 from rfl)]
    norm_num
  rw [hc, ← wedgeN_assoc (show 2 + 1 = 3 from rfl) (show 1 + 4 = 5 from rfl) (show 2 + 5 = 7 from rfl)
    (show 3 + 4 = 7 from rfl), flat_wedge_psi0_eq, wedgeN_star_top]

/-- `ϑ ∧ ψ₀ = 0` iff `ϑ ⟂ Λ²₇`. -/
theorem wedge_psi0_eq_zero_iff (ϑ : E7 [⋀^Fin 2]→L[ℝ] ℝ) :
    wedgeN (show 2 + 4 = 6 from rfl) ϑ psi0 = 0 ↔
      ∀ u : E7, alternatingFormInner E7 2 ϑ (phi0.curryLeft u) = 0 := by
  constructor
  · intro h u
    have := wedge_flat_wedge_psi0 u ϑ
    rw [h, wedgeN_zero_right] at this
    linarith
  · intro h
    refine wedge_ext_e (k := 1) (l := 6) (show 1 + 6 = 7 from rfl) _ _ (fun α => ?_)
    obtain ⟨u, rfl⟩ := exists_flat α
    rw [wedge_flat_wedge_psi0, h u, wedgeN_zero_right]
    simp

/-- `⟨α, ⋆(β ∧ φ₀)⟩ = ⟨α ∧ β, ψ₀⟩`. -/
theorem inner_star_wedge_phi0 (α β : E7 [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner E7 2 α (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
      (wedgeN (show 2 + 3 = 5 from rfl) β phi0)) =
    alternatingFormInner E7 4 (wedgeN (show 2 + 2 = 4 from rfl) α β) psi0 := by
  have h1 := wedgeN_star_top (show 2 + 5 = 7 from rfl) α
    (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 2 + 3 = 5 from rfl) β phi0))
  rw [o7.formHodgeStar_formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
    (deg7 (show 2 + 5 = 7 from rfl))] at h1
  norm_num at h1
  have h2 := wedgeN_assoc (show 2 + 2 = 4 from rfl) (show 2 + 3 = 5 from rfl) (show 2 + 5 = 7 from rfl)
    (show 4 + 3 = 7 from rfl) α β phi0 (fun i => e i)
  have h3 := wedgeN_star_top (show 4 + 3 = 7 from rfl) (wedgeN (show 2 + 2 = 4 from rfl) α β) psi0
  rw [hodgeStar_psi0] at h3
  rw [h2, h3] at h1
  linarith

/-- `⋆(ϑ ∧ φ₀) = -ϑ` for `ϑ ⟂ Λ²₇`. -/
theorem star_wedge_phi0_of_perp (ϑ : E7 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ u : E7, alternatingFormInner E7 2 ϑ (phi0.curryLeft u) = 0) :
    o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 2 + 3 = 5 from rfl) ϑ phi0) = -ϑ := by
  set δ := o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 2 + 3 = 5 from rfl) ϑ phi0) + ϑ
    with hδ
  have h1 : alternatingFormInner E7 2 δ δ = 0 := by
    have e1 : alternatingFormInner E7 2 δ δ =
        alternatingFormInner E7 2 δ (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
          (wedgeN (show 2 + 3 = 5 from rfl) ϑ phi0)) + alternatingFormInner E7 2 δ ϑ := by
      conv_lhs => rw [hδ]
      rw [map_add]
    rw [e1, inner_star_wedge_phi0, inner_wedge_psi_of_perp δ ϑ (fun m => h (e m)), ]
    ring
  have h2 : δ = 0 := alternatingFormInner_self_eq_zero.1 h1
  exact eq_neg_of_add_eq_zero_left h2

/-- **P4 at `φ₀`.** If `ϑ ∧ ψ₀ = 0` then `⋆ϑ = -ϑ ∧ φ₀`. -/
theorem star_eq_neg_wedge_phi0 (ϑ : E7 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : wedgeN (show 2 + 4 = 6 from rfl) ϑ psi0 = 0) :
    o7.formHodgeStar (deg7 (show 2 + 5 = 7 from rfl)) ϑ =
      -wedgeN (show 2 + 3 = 5 from rfl) ϑ phi0 := by
  have h1 := star_wedge_phi0_of_perp ϑ ((wedge_psi0_eq_zero_iff ϑ).1 h)
  have h2 := congrArg (o7.formHodgeStar (deg7 (show 2 + 5 = 7 from rfl))) h1
  rw [o7.formHodgeStar_formHodgeStar (deg7 (show 5 + 2 = 7 from rfl))
    (deg7 (show 2 + 5 = 7 from rfl)), map_neg] at h2
  rw [show ((-1 : ℝ)) ^ (5 * 2) = 1 by norm_num, one_smul] at h2
  exact (neg_eq_iff_eq_neg.1 h2.symm).symm ▸ rfl

/-- **P8 at `φ₀`.** If `⟨ι_uφ₀, ⋆(ϑ ∧ φ₀)⟩ = 0` for all `u` then `ϑ ∧ ψ₀ = 0`. -/
theorem wedge_psi0_zero_of_inner (ϑ : E7 [⋀^Fin 2]→L[ℝ] ℝ)
    (h : ∀ u : E7, alternatingFormInner E7 2 (phi0.curryLeft u)
      (o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeN (show 2 + 3 = 5 from rfl) ϑ phi0)) = 0) :
    wedgeN (show 2 + 4 = 6 from rfl) ϑ psi0 = 0 := by
  rw [wedge_psi0_eq_zero_iff]
  intro u
  have := pair_iota_star_Xi 0 ϑ 0 1 u
  have h0 : ((0 : E7 [⋀^Fin 1]→L[ℝ] ℝ) : E7 [⋀^Fin 1]→L[ℝ] ℝ) ![u] = 0 := rfl
  rw [zero_smul, zero_add, one_smul, h0, h u] at this
  linarith

end CorePi7Aux2
end Existence
end EinsteinSmallDiameter
