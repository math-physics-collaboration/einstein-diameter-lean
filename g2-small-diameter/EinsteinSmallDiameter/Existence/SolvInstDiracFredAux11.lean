import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux9
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux10

/-!
# `index_nonneg_dirac1`, auxiliary file 11: the operator `κ` and the symmetry of `Q₀ - κ ι`

`kappaC D T₁ T₂ (a, b) = (0, -(T₁ ♯a + T₂ b))` (in `L²`), and for smooth data
`⟪ι y, Q₀ x - κ ι x⟫ = ∫ n(y) ∧ dn(x) / vol` (`key_inner`), symmetric by Stokes.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 200000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

open DiracIdx

variable {D : G2Datum}

/-- `κ(a, b) = (0, -(T₁ ♯a + T₂ b))` on `L²_φ(Λ¹) ×₂ L²_φ(Λ⁰)`. -/
noncomputable def kappaC (D : G2Datum)
    (T₁ : HVF D.toSevenManifold 0 →L[ℝ] HF D.toSevenManifold 0 0)
    (T₂ : HF D.toSevenManifold 0 0 →L[ℝ] HF D.toSevenManifold 0 0) :
    WithLp 2 (L2F D 1 × L2F D 0) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0)).symm :
      (L2F D 1 × L2F D 0) →L[ℝ] WithLp 2 (L2F D 1 × L2F D 0)).comp
    (((0 : (L2F D 1 × L2F D 0) →L[ℝ] L2F D 1).prod
      (-((toL2 D 0 : HF D.toSevenManifold 0 0 →L[ℝ] L2F D 0).comp
        (T₁.comp ((sharpCLM D 0).comp
          (((toL2 D 1).symm : L2F D 1 →L[ℝ] HF D.toSevenManifold 1 0).comp
            (ContinuousLinearMap.fst ℝ _ _))) +
         T₂.comp (((toL2 D 0).symm : L2F D 0 →L[ℝ] HF D.toSevenManifold 0 0).comp
            (ContinuousLinearMap.snd ℝ _ _)))))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0) :
        WithLp 2 (L2F D 1 × L2F D 0) →L[ℝ] (L2F D 1 × L2F D 0)))

theorem kappaC_apply (T₁ : HVF D.toSevenManifold 0 →L[ℝ] HF D.toSevenManifold 0 0)
    (T₂ : HF D.toSevenManifold 0 0 →L[ℝ] HF D.toSevenManifold 0 0) (a : L2F D 1) (b : L2F D 0) :
    kappaC D T₁ T₂ ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm (a, b)) =
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
        (0, -(toL2 D 0 (T₁ (sharpCLM D 0 ((toL2 D 1).symm a)) + T₂ ((toL2 D 0).symm b)))) := by
  simp [kappaC]

theorem inner_symm_aux (a b : L2F D 1) (c d : L2F D 0) :
    ⟪(WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0)).symm (a, c),
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0)).symm (b, d)⟫ = ⟪a, b⟫ + ⟪c, d⟫ := by
  simp only [WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.prod_inner_apply]

theorem sub_symm_aux (a b : L2F D 1) (c d : L2F D 0) :
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0)).symm (a, c) -
      (WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0)).symm (b, d) =
    (WithLp.prodContinuousLinearEquiv 2 ℝ (L2F D 1) (L2F D 0)).symm (a - b, c - d) := by
  rw [← map_sub, Prod.mk_sub_mk]

theorem starTopL_val (x : D.M) (c : Alt 7) :
    (SolvOpsAux.starTopL D x c : Alt 0) 0 = topRatio (D.φ x) c := by
  have hv : (0 : Fin 0 → E7) = ![] := Subsingleton.elim _ _
  have e : (SolvOpsAux.starTopL D x c : Alt 0) 0 = starφ (D.φ x) seven_add_zero c ![] := by
    rw [← hv]; rfl
  rw [e]
  exact GrpC.starφ_top_eq _ _

/-- The order-zero term of `Λ`, pointwise: `ρ₁(V) + ρ₂(u) = topRatio(n ∧ dφ)`. -/
theorem F_pt (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ) (p : D.M) :
    (rho1L D p (V p) : Alt 0) 0 +
      (rho2L D p ((TauCeti.RoughForm.ofFunction 𝓘₇ u) p) : Alt 0) 0 =
      siaI D (nF D V u) (TauCeti.mextDeriv D.φ) p := by
  rw [siaI_nF, rho1L_apply, starTopL_val]
  have e2 : (rho2L D p ((TauCeti.RoughForm.ofFunction 𝓘₇ u) p) : Alt 0) 0 =
      u p * siaI D D.φ (TauCeti.mextDeriv D.φ) p := by
    show (rr D p • (TauCeti.RoughForm.ofFunction 𝓘₇ u) p : Alt 0) 0 = _
    rw [ContinuousAlternatingMap.smul_apply, TauCeti.RoughForm.ofFunction_apply, smul_eq_mul,
      mul_comm]
    rfl
  rw [e2]

end DiracSym
end Existence
end EinsteinSmallDiameter
