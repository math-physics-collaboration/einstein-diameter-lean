import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxJac

/-!
# Smoothness of the pulled-back metric coefficients on the end (helper file for `barrier_of_end`, `curv_le_of_end`)

The section `z ↦ (endMap z, d endMap_z e_a)` of `TM` is `tangentMap endMap` composed with a constant vector
field of `ℂ²` (`contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt`); then `ContMDiffOn.inner_bundle`.
-/

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

/-- The section `z ↦ d endMap_z (e_a)` of `TY` along `endMap` is `C^∞` on the end. -/
theorem endMap_section_smooth (a : Fin 4) :
    ContMDiffOn 𝓘(ℝ, C2) (𝓘(ℝ, E4).tangent) ∞
      (fun z => (⟨AH.endMap z, mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a)⟩ : TangentBundle 𝓘(ℝ, E4) AH.Y))
      {z | AH.R₁ < sqNorm z} := by
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hT := AH.endMap_smooth.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hopen.uniqueMDiffOn
  have hσ : ContMDiffOn 𝓘(ℝ, C2) (𝓘(ℝ, C2).tangent) ∞
      (fun z : C2 => (⟨z, basis a⟩ : TangentBundle 𝓘(ℝ, C2) C2)) {z | AH.R₁ < sqNorm z} := by
    intro z hz
    exact (contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt (V := fun _ => basis a)).2 contDiffWithinAt_const
  have := hT.comp hσ (fun z hz => hz)
  refine this.congr (fun z hz => ?_)
  have hd : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z :=
    ((AH.endMap_smooth.mdifferentiableOn (by simp)) z hz).mdifferentiableAt (hopen.mem_nhds hz)
  exact (tangentMapWithin_eq_tangentMap (I := 𝓘(ℝ, C2)) (I' := 𝓘(ℝ, E4)) (f := AH.endMap)
    (p := (⟨z, basis a⟩ : TangentBundle 𝓘(ℝ, C2) C2)) (hopen.uniqueMDiffWithinAt hz) hd).symm

/-- Smoothness of the pulled-back coefficients. -/
theorem pullMetric_smooth_aux (a b : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => pullMetric AH.endMap z a b) {z | AH.R₁ < sqNorm z} := by
  have h := ContMDiffOn.inner_bundle (IB := 𝓘(ℝ, E4)) (n := ∞) (F := E4)
    (E := fun y : AH.Y => TangentSpace 𝓘(ℝ, E4) y) (IM := 𝓘(ℝ, C2)) (b := AH.endMap)
    (v := fun z => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis a))
    (w := fun z => mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap z (basis b)) (s := {z | AH.R₁ < sqNorm z})
    (endMap_section_smooth AH a) (endMap_section_smooth AH b)
  exact contMDiffOn_iff_contDiffOn.1 h

end EinsteinSmallDiameter.Construction.AHEndAux
