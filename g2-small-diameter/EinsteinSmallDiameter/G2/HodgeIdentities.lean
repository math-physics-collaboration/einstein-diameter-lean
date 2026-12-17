import EinsteinSmallDiameter.G2.HodgeStar

/-!
# Pointwise identities of `φ₀`, `ψ₀` with the library's `⋆`, `∧`, `ι`

Library declarations: `Orientation.formHodgeStar` (⋆), `ContinuousAlternatingMap.wedge` (∧),
`ContinuousAlternatingMap.curryLeft` / `curryLeftFlipL` (interior product `ι_u`),
`Orientation.volumeForm` (vol), `TauCeti.wedgeCovector`, `TauCeti.alternatingFormInner`.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- The one-form `u♭ = ⟪u, ·⟫`. -/
noncomputable def flat (u : E7) : E7 [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1) (innerSL ℝ u)

/-- `ε_u α = u♭ ∧ α` (library: `wedgeCovector`), evaluated with `ContinuousAlternatingMap.wedge`. -/
theorem wedgeCovector_eq_wedge (u : E7) (k : ℕ) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (v : Fin (k + 1) → E7) :
    wedgeCovector u k α v = (flat u).wedge α (v ∘ Fin.cast (Nat.add_comm 1 k)) := by
  obtain ⟨x, rfl⟩ := (alternatingFormEquiv E7 k).surjective α
  rw [wedgeCovector_alternatingFormEquiv, alternatingFormEquiv_wedgeLeft_apply]
  rfl

/-- **Pointwise identity, item 1:`ι_Z φ = ⋆(Z♭ ∧ ψ)`.** -/
theorem interior_phi0 (u : E7) :
    phi0.curryLeft u =
      o7.formHodgeStar (deg7 (show 5 + 2 = 7 from rfl)) (wedgeCovector u 4 psi0) := by
  have h := o7.curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar u
    (k := 2) (l := 4) (deg7 (show 2 + 1 + 4 = 7 from rfl)) (deg7 (show 4 + 1 + 2 = 7 from rfl))
    phi0
  rw [hodgeStar_phi0] at h
  have h2 : phi0.curryLeft u = ContinuousAlternatingMap.curryLeftFlipL (n := 2) u phi0 := rfl
  rw [h2, h, show ((-1 : ℝ)) ^ (7 * 2) = 1 by norm_num, one_smul]

/-- **Pointwise identity, item 2:`ι_Z ψ = -⋆(Z♭ ∧ φ)`.** -/
theorem interior_psi0 (u : E7) :
    psi0.curryLeft u =
      -o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) (wedgeCovector u 3 phi0) := by
  have h := o7.curryLeftFlipL_eq_smul_formHodgeStar_wedgeCovector_formHodgeStar u
    (k := 3) (l := 3) (deg7 (show 3 + 1 + 3 = 7 from rfl)) (deg7 (show 3 + 1 + 3 = 7 from rfl))
    psi0
  rw [hodgeStar_psi0] at h
  have h2 : psi0.curryLeft u = ContinuousAlternatingMap.curryLeftFlipL (n := 3) u psi0 := rfl
  rw [h2, h, show ((-1 : ℝ)) ^ (7 * 3) = -1 by norm_num]
  ext v
  simp


theorem phiC_sq_sum : sum7 (fun i => sum7 fun j => sum7 fun k => phiC i j k * phiC i j k) = 42 := by
  decide +kernel

/-- `|φ₀|² = 7`. -/
theorem inner_phi0_phi0 : alternatingFormInner E7 3 phi0 phi0 = 7 := by
  rw [inner_expand, sum_pi_three]
  simp only [ecoef_phi0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h : ∑ i, ∑ j, ∑ k, phiC i j k * phiC i j k = 42 := by
    simp only [sum7_eq]; exact phiC_sq_sum
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  rw [this]
  norm_num [Nat.factorial]

/-- **`φ ∧ ψ = 7 vol`**, for `φ = φ₀`, `ψ = ψ₀`, with the library's wedge and
the volume form of `o7`. -/
theorem phi0_wedge_psi0 (v : Fin (3 + 4) → E7) :
    phi0.wedge psi0 v = 7 * o7.volumeForm (v ∘ Fin.cast (show 7 = 3 + 4 from rfl)) := by
  have h := o7.wedge_formHodgeStar_apply (deg7 (show 3 + 4 = 7 from rfl)) phi0 phi0 v
  rw [hodgeStar_phi0, inner_phi0_phi0] at h
  exact h


/-- A sum over `Fin 2 → Fin 7` as a double sum. -/
theorem sum_pi_two (g : (Fin 2 → Fin 7) → ℝ) : ∑ a, g a = ∑ i, ∑ j, g ![i, j] := by
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sum_pi_succ]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Finset.univ_unique, Finset.sum_singleton]
  congr 1

/-- Real form of `phiC_psiC_two`. -/
theorem phiC_psiC_two_real (q b0 b1 : Fin 7) :
    ∑ c0, ∑ c1, (phiC q c0 c1 : ℝ) * (psiC b0 b1 c0 c1 : ℝ) = 4 * (phiC q b0 b1 : ℝ) := by
  have := congrArg (Int.cast : ℤ → ℝ) (phiC_psiC_two q b0 b1)
  push_cast at this
  exact this

/-- Real form of `phiC_contract_two`. -/
theorem phiC_contract_two_real (p q : Fin 7) :
    ∑ b0, ∑ b1, (phiC p b0 b1 : ℝ) * (phiC q b0 b1 : ℝ) = 6 * (dl p q : ℝ) := by
  have := congrArg (Int.cast : ℤ → ℝ) (phiC_contract_two p q)
  push_cast at this
  exact this

/-- `(ι_u φ₀)_{b₀b₁} = ∑ᵢ φ_{i b₀ b₁} uⁱ`. -/
theorem ecoef_interior_phi0 (u : E7) (b : Fin 2 → Fin 7) :
    ecoef (phi0.curryLeft u) b = ∑ i, (phiC i (b 0) (b 1) : ℝ) * coord i u := by
  have h : (Matrix.vecCons u (fun i => e (b i))) = ![u, e (b 0), e (b 1)] := by
    funext i; fin_cases i <;> rfl
  rw [ecoef, ContinuousAlternatingMap.curryLeft_apply_apply, h, phi0_apply]
  simp


/-- `ecoef ψ₀ (append b c) = ψ_{b₀b₁c₀c₁}`. -/
theorem psi0_append (b c : Fin 2 → Fin 7) :
    psi0 (Fin.append (fun i => e (b i)) (fun i => e (c i))) =
      psiC (b 0) (b 1) (c 0) (c 1) := by
  have : Fin.append (fun i => e (b i)) (fun i => e (c i)) =
      ![e (b 0), e (b 1), e (c 0), e (c 1)] := by
    funext i; fin_cases i <;> rfl
  rw [this, psi0_e]

/-- The wedge product of two 2-forms, as a 4-form of degree literally `4` (it is
`ContinuousAlternatingMap.wedge a b`, whose degree is `2 + 2`; this avoids a degree cast). -/
noncomputable def wedge22 (a b : E7 [⋀^Fin 2]→L[ℝ] ℝ) : E7 [⋀^Fin 4]→L[ℝ] ℝ := a.wedge b

/-- `wedge22 a b` is the library's `a ∧ b`. -/
theorem wedge22_eq (a b : E7 [⋀^Fin 2]→L[ℝ] ℝ) (v : Fin 4 → E7) :
    wedge22 a b v = a.wedge b v := rfl

/-- **`⟨ι_u φ ∧ ι_v φ, ψ⟩ = 6 ⟪u, v⟫`** (components). -/
theorem inner_iota_wedge_psi0 (u v : E7) :
    alternatingFormInner E7 4 (wedge22 (phi0.curryLeft u) (phi0.curryLeft v)) psi0 =
      6 * ⟪u, v⟫ := by
  unfold wedge22
  have H : alternatingFormInner E7 (2 + 2) ((phi0.curryLeft u).wedge (phi0.curryLeft v)) psi0 =
      6 * ⟪u, v⟫ := by
    rw [inner_wedge_expand, sum_pi_two]
    simp only [sum_pi_two (fun c => _)]
    simp only [ecoef_interior_phi0, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [psi0_append ![_, _] ![_, _], Matrix.cons_val_zero, Matrix.cons_val_one]
    have hV : ∀ x x1 : Fin 7, ∑ x2, ∑ x3, (∑ j, (phiC j x2 x3 : ℝ) * coord j v) *
        (psiC x x1 x2 x3 : ℝ) = 4 * ∑ j, (phiC j x x1 : ℝ) * coord j v := by
      intro x x1
      have h1 : ∀ x2 x3 : Fin 7, (∑ j, (phiC j x2 x3 : ℝ) * coord j v) * (psiC x x1 x2 x3 : ℝ) =
          ∑ j, coord j v * ((phiC j x2 x3 : ℝ) * (psiC x x1 x2 x3 : ℝ)) := by
        intro x2 x3
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun j _ => by ring)
      simp_rw [h1]
      have h2 : ∀ x2 : Fin 7, ∑ x3, ∑ j, coord j v * ((phiC j x2 x3 : ℝ) * (psiC x x1 x2 x3 : ℝ)) =
          ∑ j, ∑ x3, coord j v * ((phiC j x2 x3 : ℝ) * (psiC x x1 x2 x3 : ℝ)) :=
        fun x2 => Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      have h3 : ∀ j : Fin 7, ∑ x2, ∑ x3, coord j v * ((phiC j x2 x3 : ℝ) * (psiC x x1 x2 x3 : ℝ)) =
          coord j v * (4 * (phiC j x x1 : ℝ)) := by
        intro j
        rw [← phiC_psiC_two_real j x x1, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun x2 _ => by rw [Finset.mul_sum])
      simp_rw [h3, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have hS : ∀ x x1 : Fin 7, ∑ x2, ∑ x3, ((∑ i, (phiC i x x1 : ℝ) * coord i u) *
        ∑ i, (phiC i x2 x3 : ℝ) * coord i v) * (psiC x x1 x2 x3 : ℝ) =
        4 * ((∑ i, (phiC i x x1 : ℝ) * coord i u) * ∑ i, (phiC i x x1 : ℝ) * coord i v) := by
      intro x x1
      have : ∀ x2 x3 : Fin 7, ((∑ i, (phiC i x x1 : ℝ) * coord i u) *
          ∑ i, (phiC i x2 x3 : ℝ) * coord i v) * (psiC x x1 x2 x3 : ℝ) =
          (∑ i, (phiC i x x1 : ℝ) * coord i u) *
            ((∑ i, (phiC i x2 x3 : ℝ) * coord i v) * (psiC x x1 x2 x3 : ℝ)) := fun _ _ => by ring
      simp_rw [this, ← Finset.mul_sum]
      rw [hV x x1]; ring
    simp_rw [hS]
    have hfin : ∑ x, ∑ x1, ((∑ i, (phiC i x x1 : ℝ) * coord i u) *
        ∑ i, (phiC i x x1 : ℝ) * coord i v) = 6 * ⟪u, v⟫ := by
      simp_rw [Finset.sum_mul_sum]
      have e1 : ∀ x : Fin 7, ∑ x1, ∑ i, ∑ j, (phiC i x x1 : ℝ) * coord i u *
          ((phiC j x x1 : ℝ) * coord j v) =
          ∑ i, ∑ j, ∑ x1, (phiC i x x1 : ℝ) * coord i u * ((phiC j x x1 : ℝ) * coord j v) := by
        intro x
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      simp_rw [e1]
      rw [Finset.sum_comm]
      have e2 : ∀ i : Fin 7, ∑ x, ∑ j, ∑ x1, (phiC i x x1 : ℝ) * coord i u *
          ((phiC j x x1 : ℝ) * coord j v) =
          ∑ j, ∑ x, ∑ x1, (phiC i x x1 : ℝ) * coord i u * ((phiC j x x1 : ℝ) * coord j v) :=
        fun i => Finset.sum_comm
      simp_rw [e2]
      have e3 : ∀ i j : Fin 7, ∑ x, ∑ x1, (phiC i x x1 : ℝ) * coord i u *
          ((phiC j x x1 : ℝ) * coord j v) = 6 * (dl i j : ℝ) * (coord i u * coord j v) := by
        intro i j
        rw [← phiC_contract_two_real, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun x1 _ => by ring)
      simp_rw [e3, inner_eq]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [dl, Finset.sum_ite_eq]
    simp_rw [← Finset.mul_sum]
    rw [hfin]
    norm_num [Nat.factorial]
    ring
  with_reducible exact H

/-- `α ∧ φ₀ = ⟨α, ψ₀⟩ vol` for every four-form `α` (since `φ₀ = ⋆ψ₀`). -/
theorem wedge_phi0_of_four (α : E7 [⋀^Fin 4]→L[ℝ] ℝ) (w : Fin (4 + 3) → E7) :
    α.wedge phi0 w = alternatingFormInner E7 4 α psi0 *
      o7.volumeForm (w ∘ Fin.cast (show 7 = 4 + 3 from rfl)) := by
  have h := o7.wedge_formHodgeStar_apply (deg7 (show 4 + 3 = 7 from rfl)) α psi0 w
  rw [hodgeStar_psi0] at h
  exact h

/-- **The identity that characterises the metric:**
`(ι_u φ) ∧ (ι_v φ) ∧ φ = 6 ⟪u, v⟫ vol` for `φ = φ₀`, with the library's wedge (left-associated
`((ι_u φ) ∧ (ι_v φ)) ∧ φ`; the inner wedge is `wedge22`, i.e. `ContinuousAlternatingMap.wedge`
with degree written as `4` instead of `2 + 2`), interior product `curryLeft` and the volume form of
`o7`.  The sign `+6` is the one true for `o7` (`vol = -e⁰¹²³⁴⁵⁶`): it follows from `φ₀ = ⋆ψ₀`,
`α ∧ ⋆β = ⟨α, β⟩ vol` and `⟨ι_u φ ∧ ι_v φ, ψ⟩ = 6⟪u,v⟫`. -/
theorem metric_identity (u v : E7) (w : Fin (4 + 3) → E7) :
    (wedge22 (phi0.curryLeft u) (phi0.curryLeft v)).wedge phi0 w =
      6 * ⟪u, v⟫ * o7.volumeForm (w ∘ Fin.cast (show 7 = 4 + 3 from rfl)) := by
  rw [wedge_phi0_of_four, inner_iota_wedge_psi0]

end G2
end EinsteinSmallDiameter
