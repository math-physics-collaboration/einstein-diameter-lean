import EinsteinSmallDiameter.Approx.ExtGammaExtJetAux1

/-!
# `ExtGammaExtJetAux3`: the frame form of `φ_ext` and the generic Leibniz bound

`framed_phiExt`: `nxFramed φ_ext = (a ∧ Ĵ₀) + Σ_F s_F V̂_F` with `a = nxFramed (Ah − θ_lin)`, `Ĵ₀`, `V̂_F` explicit
wedges of the pulled-back coframe `α_i = ofSub (chartCoframe i)` (JF2), `s_F = c_F∘chartF − w_F`.
`jets_phiExt_form`: generic Leibniz bound `24·8^k (B_a A² + B_s A³) L^{-k}` for such an expression.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace ExtJet

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX

/-- `α_i = ofSub (chartCoframe i)` as an alternating `1`-form. -/
noncomputable def alphaF (P : Params) (Fm : Fam) (n₀ : E3) (i : Fin 6) (η : NX) : NX [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (chartCoframe P Fm n₀ i η)

/-- `Ĵ₀ = −α¹∧α⁶ − α²∧α⁴ + α³∧α⁵` (frame form of `J₀`). -/
noncomputable def Jhat (α : Fin 6 → NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (η : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  -(wedgeC 1 1 (α 0 η) (α 5 η)) - wedgeC 1 1 (α 1 η) (α 3 η) + wedgeC 1 1 (α 2 η) (α 4 η)

/-- `V̂ = α^a∧α^b∧α^c`. -/
noncomputable def Vhat (α : Fin 6 → NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (a b c : Fin 6) (η : NX) :
    NX [⋀^Fin 3]→L[ℝ] ℝ :=
  wedgeC 1 2 (α a η) (wedgeC 1 1 (α b η) (α c η))

/-- The expression whose jets are bounded: `a∧Ĵ₀ + Σ_j s_j V̂_j`. -/
noncomputable def phiForm (α : Fin 6 → NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (a : NX → NX [⋀^Fin 1]→L[ℝ] ℝ)
    (s : Fin 4 → NX → ℝ) (η : NX) : NX [⋀^Fin 3]→L[ℝ] ℝ :=
  wedgeC 1 2 (a η) (Jhat α η) +
    (s 0 η • Vhat α 0 1 2 η + s 1 η • Vhat α 0 3 4 η + s 2 η • Vhat α 2 3 5 η + s 3 η • Vhat α 1 4 5 η)

theorem norm_wedgeC11_le (a b : NX [⋀^Fin 1]→L[ℝ] ℝ) : ‖wedgeC 1 1 a b‖ ≤ 2 * ‖a‖ * ‖b‖ := by
  have := norm_wedgeC_le 1 1 a b
  norm_num [Nat.choose] at this
  simpa using this

theorem norm_wedgeC12_le (a : NX [⋀^Fin 1]→L[ℝ] ℝ) (b : NX [⋀^Fin 2]→L[ℝ] ℝ) : ‖wedgeC 1 2 a b‖ ≤ 3 * ‖a‖ * ‖b‖ := by
  have := norm_wedgeC_le 1 2 a b
  norm_num [Nat.choose] at this
  simpa using this

theorem jets_phiForm (k : ℕ) {U : Set NX} {ξ : NX} {L A Ba Bs : ℝ} (hU : IsOpen U) (hξ : ξ ∈ U) (hL : 0 < L)
    (α : Fin 6 → NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (a : NX → NX [⋀^Fin 1]→L[ℝ] ℝ) (s : Fin 4 → NX → ℝ)
    (hα : ∀ i, JB k U ξ L A (α i)) (ha : JB k U ξ L Ba a) (hs : ∀ j, JB k U ξ L Bs (s j)) :
    JB k U ξ L (18 * Ba * A ^ 2 * (2 ^ k) ^ 2 + 24 * Bs * A ^ 3 * (2 ^ k) ^ 3) (phiForm α a s) := by
  have hW : ∀ i j, JB k U ξ L (2 * A * A * 2 ^ k) (fun y => wedgeC 1 1 (α i y) (α j y)) := fun i j =>
    JB.bil hU hξ hL (wedgeC 1 1) (β := 2) (by norm_num) norm_wedgeC11_le (hα i) (hα j)
  have hJ : JB k U ξ L (2 * A * A * 2 ^ k + 2 * A * A * 2 ^ k + 2 * A * A * 2 ^ k) (Jhat α) := by
    unfold Jhat
    exact (((hW 0 5).neg).sub hU hξ (hW 1 3)).add hU hξ (hW 2 4)
  have hV : ∀ a b c, JB k U ξ L (3 * A * (2 * A * A * 2 ^ k) * 2 ^ k) (Vhat α a b c) := fun a b c =>
    JB.bil hU hξ hL (wedgeC 1 2) (β := 3) (by norm_num) norm_wedgeC12_le (hα a) (hW b c)
  have h1 := JB.bil hU hξ hL (wedgeC 1 2) (β := 3) (by norm_num) norm_wedgeC12_le ha hJ
  have hsm : ∀ j (a b c : Fin 6), JB k U ξ L (1 * Bs * (3 * A * (2 * A * A * 2 ^ k) * 2 ^ k) * 2 ^ k)
      (fun y => s j y • Vhat α a b c y) := fun j a b c => by
    have := JB.bil hU hξ hL (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (NX [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (NX [⋀^Fin 3]→L[ℝ] ℝ))
      (β := 1) (by norm_num) (fun a b => by simpa using norm_smul_le a b) (hs j) (hV a b c)
    simp only [ContinuousLinearMap.lsmul_apply] at this
    exact this
  have h2 := (((hsm 0 0 1 2).add hU hξ (hsm 1 0 3 4)).add hU hξ (hsm 2 2 3 5)).add hU hξ (hsm 3 1 4 5)
  have h3 := h1.add hU hξ h2
  refine JB.mono (by unfold phiForm; exact h3) hL (le_of_eq ?_)
  ring

end ExtJet
end Approx
end EinsteinSmallDiameter
