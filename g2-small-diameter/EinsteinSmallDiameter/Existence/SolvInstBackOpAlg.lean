import EinsteinSmallDiameter.Existence.SolvInstBackOpJ

/-!
# Backward operators, part Alg: the pointwise algebra of the squaring step

`back_alg`: with `J : U → (U → R)` onto (right inverse `Ji`) and three positive pairings `Jᵢ` on `Xᵢ`
(`Jᵢ a a = n ρ`, `n ≥ 0`, `n = 0 → a = 0`, `ρ ≠ 0` in the line `R`), the endomorphism
`χ ↦ ∑ᵢ (Jᵢ (Aᵢ (Ji χ))) ∘ Aᵢ` of the dual `U →L R` is bijective as soon as `u ↦ (A₁u, A₂u, A₃u)` is
injective.  (This is `σ(Pᵗ)σ(B)` for `B = J ∘ Op ∘ J⁻¹`.)
-/

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

theorem back_alg {U X₁ X₂ X₃ R : Type*}
    [AddCommGroup U] [Module ℝ U] [TopologicalSpace U] [IsTopologicalAddGroup U] [ContinuousSMul ℝ U]
    [AddCommGroup X₁] [Module ℝ X₁] [TopologicalSpace X₁] [IsTopologicalAddGroup X₁] [ContinuousSMul ℝ X₁]
    [AddCommGroup X₂] [Module ℝ X₂] [TopologicalSpace X₂] [IsTopologicalAddGroup X₂] [ContinuousSMul ℝ X₂]
    [AddCommGroup X₃] [Module ℝ X₃] [TopologicalSpace X₃] [IsTopologicalAddGroup X₃] [ContinuousSMul ℝ X₃]
    [AddCommGroup R] [Module ℝ R] [TopologicalSpace R] [IsTopologicalAddGroup R] [ContinuousSMul ℝ R]
    [FiniteDimensional ℝ (U →L[ℝ] R)]
    (A₁ : U →L[ℝ] X₁) (A₂ : U →L[ℝ] X₂) (A₃ : U →L[ℝ] X₃)
    (J₁ : X₁ →L[ℝ] (X₁ →L[ℝ] R)) (J₂ : X₂ →L[ℝ] (X₂ →L[ℝ] R)) (J₃ : X₃ →L[ℝ] (X₃ →L[ℝ] R))
    (J : U →L[ℝ] (U →L[ℝ] R)) (Ji : (U →L[ℝ] R) →L[ℝ] U) (hJi : ∀ χ, J (Ji χ) = χ)
    (ρ : R) (hρ : ρ ≠ 0)
    (h₁ : ∀ a, ∃ n : ℝ, 0 ≤ n ∧ (n = 0 → a = 0) ∧ J₁ a a = n • ρ)
    (h₂ : ∀ a, ∃ n : ℝ, 0 ≤ n ∧ (n = 0 → a = 0) ∧ J₂ a a = n • ρ)
    (h₃ : ∀ a, ∃ n : ℝ, 0 ≤ n ∧ (n = 0 → a = 0) ∧ J₃ a a = n • ρ)
    (hinj : ∀ u, A₁ u = 0 → A₂ u = 0 → A₃ u = 0 → u = 0)
    (Φ : (U →L[ℝ] R) →ₗ[ℝ] (U →L[ℝ] R))
    (hΦ : ∀ χ, Φ χ = (J₁ (A₁ (Ji χ))).comp A₁ + (J₂ (A₂ (Ji χ))).comp A₂ +
      (J₃ (A₃ (Ji χ))).comp A₃) :
    Function.Bijective Φ := by
  have hinj' : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro χ hχ
    set u := Ji χ with hu
    have h0 := congrArg (fun T : U →L[ℝ] R => T u) (hΦ χ ▸ hχ)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply] at h0
    obtain ⟨n₁, hn₁, hz₁, e₁⟩ := h₁ (A₁ u)
    obtain ⟨n₂, hn₂, hz₂, e₂⟩ := h₂ (A₂ u)
    obtain ⟨n₃, hn₃, hz₃, e₃⟩ := h₃ (A₃ u)
    rw [e₁, e₂, e₃, ← add_smul, ← add_smul] at h0
    have hs : n₁ + n₂ + n₃ = 0 := by
      rcases smul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd h hρ
    have z₁ : n₁ = 0 := by linarith
    have z₂ : n₂ = 0 := by linarith
    have z₃ : n₃ = 0 := by linarith
    have hu0 : u = 0 := hinj u (hz₁ z₁) (hz₂ z₂) (hz₃ z₃)
    rw [← hJi χ, ← hu, hu0, map_zero]
  exact ⟨hinj', LinearMap.injective_iff_surjective.1 hinj'⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
