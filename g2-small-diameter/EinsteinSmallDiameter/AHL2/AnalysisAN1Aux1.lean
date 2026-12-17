import EinsteinSmallDiameter.AHL2.CutoffLeaves

/-!
# Lemma AN1: the velocity at `s = 0` of the pull-backs along the rotations `φ_s = rot (rotSO3 j s)`

Proof of `AnalysisLeaves.hasDerivAt_pullback_flow`: an application of `TauCeti.hasDerivAt_mpullback_of_eq_id` (Tau Ceti,
`DifferentialForm/Flow.lean`) to the family `ψ = flow G j` at time `0`.
-/

open scoped ContDiff Manifold Topology
open Bundle

namespace EinsteinSmallDiameter.AHL2.AnalysisAN1Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- The rotation by the angle `0` is the identity: `φ_0 y = y`. -/
theorem flow_zero_apply (j : Fin 3) (y : G.Y) : flow G j 0 y = y := by
  simp only [flow, AHXiAux2.rotSO3_zero, G.rot_one]

/-- The family `(s, y) ↦ φ_s y` is smooth (field `rot_gen_smooth`). -/
theorem contMDiff_flow (j : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ ∞ (fun p : ℝ × G.Y ↦ flow G j p.1 p.2) :=
  G.rot_gen_smooth j

/-- The orbit `s ↦ φ_s x` moves with the velocity `ξ_j(x)` at `s = 0`:
`HasMFDerivAt (s ↦ φ_s x) 0 (1 ↦ ξ_j(x))`. The velocity is written `ξ_j(y)` for any `y = x`, so that
it can be used with the point `y = φ_0 x` of the dependent type in `hasDerivAt_mpullback_of_eq_id`. -/
theorem hasMFDerivAt_flow (j : Fin 3) (x y : G.Y) (hxy : y = x) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘₄ (fun u ↦ flow G j u x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gen G j y : E4)) := by
  subst hxy
  have hpair : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₄) ∞ (fun u : ℝ ↦ ((u, y) : ℝ × G.Y)) :=
    contMDiff_id.prodMk contMDiff_const
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘₄ ∞ ((fun p : ℝ × G.Y ↦ flow G j p.1 p.2) ∘
      (fun u : ℝ ↦ ((u, y) : ℝ × G.Y))) :=
    (contMDiff_flow G j).comp hpair
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘₄ (fun u ↦ flow G j u y) 0 :=
    h1.mdifferentiableAt (by simp)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘₄ (fun u ↦ flow G j u y) 0
      (mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun u ↦ flow G j u y) 0) := hd.hasMFDerivAt
  have heq : (1 : ℝ →L[ℝ] ℝ).smulRight (gen G j y : E4) =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun u ↦ flow G j u y) 0 : ℝ →L[ℝ] E4) := by
    refine ContinuousLinearMap.ext_ring ?_
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_smul]
    rfl
  rw [← heq] at h2
  exact h2

/-- **Lemma AN1.** For a smooth form `α`, `d/ds|₀ (φ_s^* α)_y = (L_{ξ_j} α)_y`. -/
theorem hasDerivAt_pullback_flow' (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y) :
    HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ)
      (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
      (TauCeti.mlieDerivForm (gen G j) α.val y) 0 := by
  refine TauCeti.hasDerivAt_mpullback_of_eq_id (ψ := flow G j) (V := gen G j) (t := 0) y
    (Filter.Eventually.of_forall fun x ↦ flow_zero_apply G j x)
    ((contMDiff_flow G j (0, y)).of_le (by norm_cast))
    (Filter.Eventually.of_forall fun x ↦ hasMFDerivAt_flow G j x _ (flow_zero_apply G j x))
    (α.mdifferentiableAt y)

end EinsteinSmallDiameter.AHL2.AnalysisAN1Aux1
