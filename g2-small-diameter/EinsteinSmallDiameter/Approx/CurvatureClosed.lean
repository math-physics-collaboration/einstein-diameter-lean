import EinsteinSmallDiameter.Approx.CurvatureClosedAux3

/-!
# Stage 2: closedness (from the lemmas of `CurvatureClosedAux*.lean`)
-/

open scoped ContDiff Manifold
namespace EinsteinSmallDiameter
namespace Approx
open Construction Nil Curv

/-- `e⁴⁵⁶ = e⁴ ∧ e⁵ ∧ e⁶` at `y` (Lean indices `3, 4, 5`). -/
noncomputable def e456 (P : Params) (y : H) : E6 [⋀^Fin 3]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.wedge (k := 1) (l := 2) (al1 (eLin P y 3)) (e2 P y 4 5)

/-- **Stage 2a.** Off the planes of `σ`, `d G_σ = 10 m̃² e⁴⁵⁶` (the Laplacian identity `Δh̄ = −10 m̃²`, i.e.
`FamilyScales.gs_eq`, with `d(−⋆_⊥dh̄ + 2m̃h̄κ) = −(Δh̄)e⁴⁵⁶`, and on the tubes `⋆_X d𝔥` closed,
`⋆_X dH^ch = d𝖺`, `⋆_X dℓ − ⋆_⊥dℓ + 2m̃ℓκ = d𝖻`). -/
theorem gsigma_dform (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) (z : E6) (hz : z ∈ toE6 '' planeSigmaᶜ) :
    extDeriv (fun w : E6 => Gsigma P (toE6.symm w)) z = (10 * Scales.mt P ^ 2) • e456 P (toE6.symm z) := by
  obtain ⟨y, hy, rfl⟩ := hz
  refine CD.gsigma_dform_aux P h23 hgs (toE6 y) ?_
  rintro mn ⟨h4, h5, j, h6⟩
  apply hy
  simp only [Equiv.symm_apply_apply] at h4 h5 h6
  refine ⟨2 * mn.1, 2 * mn.2, 2 * j, ⟨by omega, by omega, by omega⟩, ?_⟩
  simp only [plane, Set.mem_setOf_eq]
  push_cast
  exact ⟨h4, h5, h6⟩

/-- **Stage 2b.** `curvF` is closed (F1): `dF₀ = −10m̃² ReΩ₀`, `Σ_F T_F = ReΩ₀` (`BulkAlgebra`), stage 2a and
transport by `Φ_F`. -/
theorem curvF_closed (P : Params) (h23 : P.L2 = P.L3)
    (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    TauCeti.mextDerivₗ 𝓘(ℝ, E6) 2 (curvF P) = 0 :=
  CD.curvF_closed_of_chart P h23 fun y hy => CD.extDeriv_curvAt P h23 hgs y hy

end Approx
end EinsteinSmallDiameter
