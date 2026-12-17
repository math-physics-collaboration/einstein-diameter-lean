import EinsteinSmallDiameter.Existence.GaugeOperators

/-!
# The multiplier operator `𝔻̂₀` (definitions)

`muGen`, `topRatio`, `flatφ`, `codiff1`, `IsKernelDhat0`. Defined separately so that
the component lemmas of the core Liouville proposition for gauge pairs (`CoreVector.lean`) can be stated before the assembly.
-/

open scoped Manifold ContDiff

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Multiplier

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

/-- The multiplier `μ_φ(V, u) = d(ι_Vψ + uφ)`, `ψ = Θ(φ)`, on any manifold modelled on `ℝ⁷`. -/
noncomputable def muGen (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) : TauCeti.RoughForm 𝓘₇ M ℝ 4 :=
  TauCeti.mextDeriv (fun x => atPoint (k := 3)
    (TauCeti.RoughForm.interior V (fun y => (Theta (φ y) : Alt 4))) x + u x • atPoint φ x)

/-- The ratio of a top form to the volume form of `w`. -/
noncomputable def topRatio (w : Alt 3) (top : Alt 7) : ℝ :=
  top (fun i => (frame w).symm (E7.e i)) / volφ w (fun i => (frame w).symm (E7.e i))

/-- `V♭` for the metric of `φ`: `V♭(Z) = g_φ(V, Z) = ⟪A V, A Z⟫`, `φ = A^*φ₀`. -/
noncomputable def flatφ (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x) :
    TauCeti.RoughForm 𝓘₇ M ℝ 1 :=
  fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
    ((innerSL ℝ ((frame (φ x) : E7 ≃L[ℝ] E7) (V x))).comp
      ((frame (φ x) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))

/-- `1 + 6 = dim ℝ⁷`, `7 + 0 = dim ℝ⁷`. -/
theorem one_add_six : 1 + 6 = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]
theorem seven_add_zero : 7 + 0 = Module.finrank ℝ E7 := by rw [G2.finrank_E7.out]

/-- The codifferential of a 1-form, `d*α = -∗d∗α`, as a function. -/
noncomputable def codiff1 (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (α : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (x : M) : ℝ :=
  -(starφ (φ x) seven_add_zero
    (atPoint (k := 7) (TauCeti.mextDeriv (fun y => starφ (φ y) one_add_six (α y))) x)) ![]

/-- `(V, u)` is in the kernel of the torsion-free multiplier operator `𝔻̂₀`:
`𝔻(V,u)(Z) vol = (ι_Zψ) ∧ μ(V,u) = 0` for all `Z`, and `d*V♭ = 0`. -/
def IsKernelDhat0 (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (u : M → ℝ) : Prop :=
  (∀ x Z, topRatio (φ x)
      (ContinuousAlternatingMap.wedge ((Theta (φ x)).curryLeft Z)
        (atPoint (k := 4) (muGen φ V u) x)) = 0) ∧
    ∀ x, codiff1 φ (flatφ φ V) x = 0

end Multiplier

end Existence
end EinsteinSmallDiameter
