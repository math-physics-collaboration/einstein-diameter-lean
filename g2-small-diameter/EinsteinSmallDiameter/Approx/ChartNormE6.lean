import EinsteinSmallDiameter.Approx.TStdSmoothAux
import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.Approx.BulkTorsionAlg

/-!
# `ChartNormE6`: the frame components of the curvature `F` as a function on `ℝ⁶`
-/

open scoped ContDiff Manifold
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

/-- `⋆^F_⊥` is linear in the frame components. -/
noncomputable def starC (F : Fin 4) : (Fin 6 → ℝ) →L[ℝ] Alt 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := starS F
      map_add' := fun u v => by
        unfold starS
        simp only [Pi.add_apply]
        module
      map_smul' := fun c u => by
        unfold starS
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        module }

theorem starC_apply (F : Fin 4) (u : Fin 6 → ℝ) : starC F u = starS F u := rfl

/-- the frame components `E_a h_F` as a vector-valued function on `ℝ⁶` -/
noncomputable def uvec (P : Params) (F : Fin 4) (z : E6) : Fin 6 → ℝ :=
  fun a => efd P a (hFi P F) (toE6.symm z)

/-- the frame components of `F = F₀ + β − Σ_F ⋆_⊥^F dh_F` in the standard frame, on `ℝ⁶` -/
noncomputable def FF (I : ConstructionInput) (z : E6) : Alt 2 :=
  F0s (Scales.mt I.P) + betaStd I (toE6.symm z) - ∑ F : Fin 4, starC F (uvec I.P F z)

theorem FF_eq (I : ConstructionInput) (p : BulkCover I.D) :
    frameExp I.P (bulkProj I.D p) (Fval I (bulkProj I.D p)) = FF I (toE6 (bulkProj I.D p)) := by
  rw [bt_frameExp_Fval]
  simp only [FF, Equiv.symm_apply_apply, starC_apply, uvec]
  rfl

end ChartNorm
end Approx
end EinsteinSmallDiameter
