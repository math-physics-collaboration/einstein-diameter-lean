import EinsteinSmallDiameter.G2.HodgeIdentities

/-!
# Wedge with degree transport, and non-degeneracy of the wedge pairing on `ℝ⁷`

`wedgeN h α β` is `ContinuousAlternatingMap.wedge α β` read as a form of degree `n`, where
`h : k + l = n` (this avoids casts between `Fin (k + l)` and `Fin n` in statements with concrete
degrees; `wedgeN_apply`).  `wedge_ext`: a form `γ` of degree `l = 7 - k` is determined by all
`α ∧ γ`, `α` a `k`-form.
-/

open scoped RealInnerProductSpace
open Module exteriorPower TauCeti

namespace EinsteinSmallDiameter
namespace G2
open E7

/-- `ContinuousAlternatingMap.wedge α β`, as a form of degree `n` (for `h : k + l = n`). -/
noncomputable def wedgeN {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) : E7 [⋀^Fin n]→L[ℝ] ℝ := h ▸ α.wedge β

/-- Evaluation of `wedgeN`. -/
theorem wedgeN_apply {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (v : Fin n → E7) :
    wedgeN h α β v = α.wedge β (v ∘ Fin.cast h) := by
  subst h; rfl

/-- `vol(e₀, …, e₆) = -1` for `o7`. -/
theorem vol_e_id : o7.volumeForm (fun i => e i) = -1 := by
  have := vol_o7_e
  convert this using 2
  funext i; fin_cases i <;> rfl

/-- **Non-degeneracy of the wedge pairing**: a form `γ` of degree `l`, `k + l = 7`, is determined by
the forms `α ∧ γ`, `α` ranging over `k`-forms. -/
theorem wedge_ext {k l : ℕ} (h : k + l = 7) (γ γ' : E7 [⋀^Fin l]→L[ℝ] ℝ)
    (H : ∀ (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (w : Fin 7 → E7), wedgeN h α γ w = wedgeN h α γ' w) :
    γ = γ' := by
  set β := (o7.formHodgeStar (deg7 h)).symm (γ - γ') with hβ
  have hδ : o7.formHodgeStar (deg7 h) β = γ - γ' := by simp [hβ]
  have h1 := o7.wedge_formHodgeStar_apply (deg7 h) β β (fun i => e (Fin.cast h i))
  rw [hδ] at h1
  have h2 : β.wedge (γ - γ') (fun i => e (Fin.cast h i)) = 0 := by
    have e1 := H β (fun i => e i)
    rw [wedgeN_apply, wedgeN_apply] at e1
    have e2 : β.wedge γ = β.wedge γ' + β.wedge (γ - γ') := by
      rw [← ContinuousAlternatingMap.wedge_add_right]; congr 1; abel
    rw [e2] at e1
    simp only [Function.comp_def] at e1
    simpa using e1
  rw [h2] at h1
  have h3 : o7.volumeForm ((fun i => e (Fin.cast h i)) ∘ finCongr (deg7 h |>.trans finrank_E7.out).symm)
      = -1 := by
    rw [← vol_e_id]; congr 1
  rw [h3] at h1
  have h4 : alternatingFormInner E7 k β β = 0 := by linarith
  have h5 : β = 0 := alternatingFormInner_self_eq_zero.1 h4
  rw [h5, map_zero] at hδ
  exact sub_eq_zero.1 hδ.symm


theorem wedgeN_self {k l : ℕ} (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (β : E7 [⋀^Fin l]→L[ℝ] ℝ) :
    wedgeN (rfl : k + l = k + l) α β = α.wedge β := rfl

/-- `⟨α ∧ β, δ⟩` in components, for the degree-transported wedge. -/
theorem inner_wedgeN_expand {k l n : ℕ} (h : k + l = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ)
    (β : E7 [⋀^Fin l]→L[ℝ] ℝ) (δ : E7 [⋀^Fin n]→L[ℝ] ℝ) :
    alternatingFormInner E7 n (wedgeN h α β) δ =
      ((k.factorial : ℝ)⁻¹) * ((l.factorial : ℝ)⁻¹) *
        ∑ b : Fin k → Fin 7, ∑ c : Fin l → Fin 7, ecoef α b * ecoef β c *
          δ (Fin.append (fun i => e (b i)) (fun i => e (c i)) ∘ Fin.cast h.symm) := by
  subst h
  exact inner_wedge_expand α β δ

/-- Associativity of the degree-transported wedge. -/
theorem wedgeN_assoc {k l m a b n : ℕ} (hkl : k + l = a) (hlm : l + m = b) (hab : k + b = n)
    (hka : a + m = n) (α : E7 [⋀^Fin k]→L[ℝ] ℝ) (β : E7 [⋀^Fin l]→L[ℝ] ℝ)
    (γ : E7 [⋀^Fin m]→L[ℝ] ℝ) (w : Fin n → E7) :
    wedgeN hab α (wedgeN hlm β γ) w = wedgeN hka (wedgeN hkl α β) γ w := by
  subst hkl hlm hab
  simp only [wedgeN_self]
  rw [wedgeN_apply, ContinuousAlternatingMap.wedge_assoc]
  congr 1

end G2
end EinsteinSmallDiameter
