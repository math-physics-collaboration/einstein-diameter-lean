import EinsteinSmallDiameter.Existence.SolvInstBackOpDT
import EinsteinSmallDiameter.Existence.SolvInstSymbOps2

/-!
# Backward operators: the pairing `J` and its inverse on the tangent bundle

`gjMap D o x : TM → (TM → |Λ|)`, `Z ↦ (Z' ↦ ν(Z'♭ ∧ ⋆ Z♭))` = `J₁(Z♭) ∘ ♭`, is a smooth bundle map, fibrewise
bijective, hence has a smooth inverse `gjInv` (`gjMap_gjInv`).  Used by `gLocalReg` (the domain of `𝔤`
is `TM`).
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- `ψ ↦ ψ ∘ ♭` from `(Λ¹ → |Λ|)` to `(TM → |Λ|)`. -/
noncomputable def gjDual (x : D.M) :
    TestBundle D.toSevenManifold 1 x →L[ℝ] TestBundleV D.toSevenManifold x :=
  haveI := finite_test o x 1
  LinearMap.toContinuousLinearMap (dualFib (n := 7) (flatL D x))

theorem gjDual_apply (x : D.M) (ψ : TestBundle D.toSevenManifold 1 x) :
    gjDual D o x ψ = ψ.comp (flatL D x) := rfl

theorem gjDual_smooth : SmoothHom (V₁ := TestBundle D.toSevenManifold 1)
    (V₂ := TestBundleV D.toSevenManifold) 7 (FormFibre 1 →L[ℝ] ℝ) (CoordinateSpace 7 →L[ℝ] ℝ)
    (gjDual D o) :=
  smoothHom_of_forall _ fun ψ hψ => by
    have := (smoothHom_flatL D).contMDiff_precomp ⟨ψ, hψ⟩
    exact this

/-- The pairing `J` on the tangent bundle. -/
noncomputable def gjMap (x : D.M) :
    TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] TestBundleV D.toSevenManifold x :=
  (gjDual D o x).comp ((jMap D o (a := 1) (b := 6) (by norm_num) x).comp (flatL D x))

theorem gjMap_smooth : SmoothHom (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := TestBundleV D.toSevenManifold) 7 (CoordinateSpace 7) (CoordinateSpace 7 →L[ℝ] ℝ)
    (gjMap D o) :=
  backJ_smoothHom_comp D
    (backJ_smoothHom_comp D (smoothHom_flatL D) (jMap_smooth D o (a := 1) (b := 6) (by norm_num)))
    (gjDual_smooth D o)

theorem flatL_injective (x : D.M) : Function.Injective (flatL D x) := by
  rw [injective_iff_map_eq_zero]
  intro V hV
  have h1 := congrArg (fun a : Alt 1 => a (fun _ => V)) hV
  have h1' : inner ℝ ((frame (D.φ x) : E7 ≃L[ℝ] E7) V) ((frame (D.φ x) : E7 ≃L[ℝ] E7) V) = 0 := h1
  have h2 : (frame (D.φ x) : E7 ≃L[ℝ] E7) V = 0 := inner_self_eq_zero.1 h1'
  exact (frame (D.φ x)).map_eq_zero_iff.1 h2

theorem gjMap_injective (x : D.M) : Function.Injective (gjMap D o x) := by
  rw [injective_iff_map_eq_zero]
  intro Z hZ
  obtain ⟨n, -, hn1, hn2⟩ := jMap_self D o (a := 1) (b := 6) (by norm_num) x (flatL D x Z)
  have h3 : jMap D o (a := 1) (b := 6) (by norm_num) x (flatL D x Z) (flatL D x Z) = 0 := by
    have := congrArg (fun χ : TestBundleV D.toSevenManifold x => χ Z) hZ
    simpa [gjMap, gjDual_apply] using this
  rw [hn2] at h3
  rcases smul_eq_zero.1 h3 with h | h
  · exact flatL_injective D x (by rw [hn1 h]; simp)
  · exact absurd h (jRho_ne_zero D o x)

theorem finite_testV (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (x : D.M) : FiniteDimensional ℝ (TestBundleV D.toSevenManifold x) := by
  obtain ⟨hfd, -⟩ := finrank_dens o x
  haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →ₗ[ℝ]
      DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) := Module.Finite.linearMap _ _ _ _
  exact LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap
    (E := TangentSpace 𝓘(ℝ, CoordinateSpace 7) x))

theorem finrank_testV (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (x : D.M) :
    Module.finrank ℝ (TestBundleV D.toSevenManifold x) = 7 := by
  obtain ⟨hfd, hfr⟩ := finrank_dens o x
  let L : (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) ≃ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :=
    (LinearMap.toContinuousLinearMap (E := TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)).symm
  rw [L.finrank_eq, Module.finrank_linearMap, hfr, mul_one, finrank_tangent7]

theorem gjMap_bijective (x : D.M) : Function.Bijective (gjMap D o x) := by
  refine ⟨gjMap_injective D o x, ?_⟩
  haveI := finite_testV D o x
  exact surj_aux (V := TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (W := TestBundleV D.toSevenManifold x)
    (gjMap D o x).toLinearMap (gjMap_injective D o x) (by rw [finrank_tangent7, finrank_testV D o x])

theorem gjInv_ex :
    ∃ B : (x : D.M) → TestBundleV D.toSevenManifold x →L[ℝ] TangentSpace 𝓘(ℝ, CoordinateSpace 7) x,
      SmoothHom (V₁ := TestBundleV D.toSevenManifold)
        (V₂ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) 7
        (CoordinateSpace 7 →L[ℝ] ℝ) (CoordinateSpace 7) B ∧ ∀ x v, gjMap D o x (B x v) = v :=
  smoothHom_inverse (gjMap_smooth D o) (gjMap_bijective D o)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
