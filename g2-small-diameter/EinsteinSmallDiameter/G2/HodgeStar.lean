import EinsteinSmallDiameter.G2.HodgeExpand
import EinsteinSmallDiameter.G2.HodgeCheck

/-!
# The library's Hodge star on `ℝ⁷`: `⋆φ₀ = ψ₀` and `⋆ψ₀ = φ₀`

Library declarations used: `Orientation.formHodgeStar` (Tau Ceti,
`TauCeti/Analysis/InnerProductSpace/HodgeStar/AlternatingForm.lean`), for the orientation `o7`.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- The degree hypothesis of the library's Hodge star: `k + l = 7` as `k + l = finrank ℝ E7`. -/
theorem deg7 {k l : ℕ} (h : k + l = 7) : k + l = finrank ℝ E7 := h.trans finrank_E7.out.symm

/-- **The library's Hodge star on basis tuples** (item 2): for a `k`-form `α` on `ℝ⁷`,
`(⋆α)(w) = (1/k!) ∑ₐ α_a · vol(e_{a₀}, …, e_{a_{k-1}}, w₀, …, w_{l-1})`, with `vol` the volume form
of `o7`. -/
theorem formHodgeStar_expand {k l : ℕ} (h : k + l = 7) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (w : Fin l → E7) :
    o7.formHodgeStar (deg7 h) α w =
      ((k.factorial : ℝ)⁻¹) * ∑ a : Fin k → Fin 7, ecoef α a *
        o7.volumeForm (Fin.append (fun i => e (a i)) w ∘ Fin.cast h.symm) := by
  have hα : α = alternatingFormEquiv E7 k (((k.factorial : ℝ)⁻¹) •
      ∑ a : Fin k → Fin 7, ecoef α a • ιMulti ℝ k (fun i => e (a i))) := by
    rw [← symm_expand]; simp
  have key : o7.formHodgeStar (deg7 h) α w = o7.formHodgeStar (deg7 h)
      (alternatingFormEquiv E7 k (((k.factorial : ℝ)⁻¹) •
        ∑ a : Fin k → Fin 7, ecoef α a • ιMulti ℝ k (fun i => e (a i)))) w :=
    congrArg (fun β => o7.formHodgeStar (deg7 h) β w) hα
  rw [key]
  rw [map_smul, map_sum, map_smul, map_sum, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, map_smul, ContinuousAlternatingMap.smul_apply,
    Orientation.formHodgeStar_alternatingFormEquiv_ιMulti_apply, smul_eq_mul]


/-- Two alternating forms on `ℝ⁷` that agree on `(e_{J 0}, …, e_{J (k-1)})` for all strictly
increasing `J` are equal. -/
theorem ext_increasing {k : ℕ} (f g : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (h : ∀ J : Fin k → Fin 7, StrictMono J → f (fun i => e (J i)) = g (fun i => e (J i))) :
    f = g := by
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  refine Module.Basis.ext_alternating eb.toBasis (fun v hv => ?_)
  have hb : ∀ i, eb.toBasis i = e i := by intro i; simp [eb_apply]
  simp only [hb]
  set σ := Tuple.sort v with hσ
  have hmono : StrictMono (v ∘ σ) :=
    (Tuple.monotone_sort v).strictMono_of_injective (hv.comp σ.injective)
  have e1 : (fun i => e (v i)) = (fun i => e ((v ∘ σ) i)) ∘ ⇑σ.symm := by
    funext i; simp
  have key := h (v ∘ σ) hmono
  have hf := f.toAlternatingMap.map_perm (fun i => e ((v ∘ σ) i)) σ.symm
  have hg := g.toAlternatingMap.map_perm (fun i => e ((v ∘ σ) i)) σ.symm
  rw [← e1] at hf hg
  rw [hf, hg]
  congr 1


/-- `φ₀(e_{a 0}, e_{a 1}, e_{a 2}) = phiC (a 0) (a 1) (a 2)`. -/
theorem ecoef_phi0 (a : Fin 3 → Fin 7) : ecoef phi0 a = phiC (a 0) (a 1) (a 2) := by
  have : (fun i => e (a i)) = ![e (a 0), e (a 1), e (a 2)] := by
    funext i; fin_cases i <;> rfl
  rw [ecoef, this, phi0_e]

/-- `ψ₀(e_{a 0}, …, e_{a 3}) = psiC (a 0) (a 1) (a 2) (a 3)`. -/
theorem ecoef_psi0 (a : Fin 4 → Fin 7) : ecoef psi0 a = psiC (a 0) (a 1) (a 2) (a 3) := by
  have : (fun i => e (a i)) = ![e (a 0), e (a 1), e (a 2), e (a 3)] := by
    funext i; fin_cases i <;> rfl
  rw [ecoef, this, psi0_e]

/-- Real-valued form of `phi_eps_psi`. -/
theorem phi_eps_psi_real (a b c d : Fin 7) (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    ∑ i, ∑ j, ∑ k, (phiC i j k : ℝ) * (eps7 i j k a b c d : ℝ) = -6 * (psiC a b c d : ℝ) := by
  have h : ∑ i, ∑ j, ∑ k, phiC i j k * eps7 i j k a b c d = -6 * psiC a b c d := by
    simp only [sum7_eq]; exact phi_eps_psi a b c d h1 h2 h3
  have := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at this
  exact this

/-- `vol(e_{a₀}, e_{a₁}, e_{a₂}, e_{J₀}, …, e_{J₃}) = -ε_{a₀a₁a₂J₀J₁J₂J₃}`. -/
theorem vol_append_34 (a : Fin 3 → Fin 7) (J : Fin 4 → Fin 7) :
    o7.volumeForm (Fin.append (fun i => e (a i)) (fun i => e (J i)) ∘
        Fin.cast (show 7 = 3 + 4 by rfl)) =
      -(eps7 (a 0) (a 1) (a 2) (J 0) (J 1) (J 2) (J 3) : ℝ) := by
  have h1 : (Fin.append (fun i => e (a i)) (fun i => e (J i)) ∘
      Fin.cast (show 7 = 3 + 4 by rfl)) =
      fun i => e ((Fin.append a J ∘ Fin.cast (show 7 = 3 + 4 by rfl)) i) := by
    funext i
    fin_cases i <;> rfl
  rw [h1, vol_e_comp]
  congr 2

/-- **`⋆ φ₀ = ψ₀`** for the library's Hodge star `Orientation.formHodgeStar` of the orientation
`o7` (`vol = -e⁰¹²³⁴⁵⁶`), with degree proof `3 + 4 = 7`. This is `ψ = ⋆φ`. -/
theorem hodgeStar_phi0 :
    o7.formHodgeStar (deg7 (show 3 + 4 = 7 from rfl)) phi0 = psi0 := by
  refine ext_increasing _ _ (fun J hJ => ?_)
  rw [formHodgeStar_expand (show 3 + 4 = 7 from rfl) phi0 (fun i => e (J i))]
  have hc := phi_eps_psi_real (J 0) (J 1) (J 2) (J 3) (hJ (by decide)) (hJ (by decide))
    (hJ (by decide))
  have hp := ecoef_psi0 J
  rw [ecoef] at hp
  rw [hp]
  simp only [ecoef_phi0, vol_append_34]
  rw [sum_pi_three]
  simp only [mul_neg, Finset.sum_neg_distrib, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [hc]
  norm_num [Nat.factorial]
  ring


/-- **`⋆ ψ₀ = φ₀`** for the library's Hodge star of `o7`, with degree proof `4 + 3 = 7`
(from `⋆⋆ = (-1)^{3·4} = 1` and `⋆φ₀ = ψ₀`). -/
theorem hodgeStar_psi0 :
    o7.formHodgeStar (deg7 (show 4 + 3 = 7 from rfl)) psi0 = phi0 := by
  have h := o7.formHodgeStar_formHodgeStar (deg7 (show 3 + 4 = 7 from rfl))
    (deg7 (show 4 + 3 = 7 from rfl)) phi0
  rw [hodgeStar_phi0, show ((-1 : ℝ)) ^ (3 * 4) = 1 by norm_num, one_smul] at h
  exact h

end G2
end EinsteinSmallDiameter
