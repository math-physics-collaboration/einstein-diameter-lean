import EinsteinSmallDiameter.Existence.CoreStep2Aux4
import EinsteinSmallDiameter.Existence.CoreHodgeN

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module
set_option linter.unusedSectionVars false

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreStep2Aux
open Construction CoreProduct CoreFrame CoreHodgeN
local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)
variable (Y : CoreY)

/-- Linear functionals of the slice: smoothness in `x` and the `x`-Laplacian. -/
theorem lin_slice {k : ℕ} {ζ : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ k}
    (hζ : TauCeti.IsSmoothForm 𝓘₇ ∞ ζ) (y : Y.ah.Y)
    (ζ0 : (TangentSpace 𝓘₄ y) [⋀^Fin k]→L[ℝ] ℝ) :
    ContDiff ℝ ∞ (fun x => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (sliceY Y ζ x y) ζ0) ∧
    ∀ (x : E3) (G : (TangentSpace 𝓘₄ y) [⋀^Fin k]→L[ℝ] ℝ),
      (∀ w, ∑ j, iteratedFDeriv ℝ 2 (fun x' => sliceY Y ζ x' y w) x
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] = G w) →
      ∑ j, iteratedFDeriv ℝ 2 (fun x' =>
          TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (sliceY Y ζ x' y) ζ0) x
        ![EuclideanSpace.single j 1, EuclideanSpace.single j 1] =
        TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k G ζ0 := by
  have h4 : Module.finrank ℝ (TangentSpace 𝓘₄ y) = 4 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
  set b := adaptedBasis Y y with hb
  have hf : ∀ w, ContDiff ℝ ∞ (fun x => sliceY Y ζ x y w) := fun w => (slice_contDiff_xD Y hζ y w).1
  have e : (fun x => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (sliceY Y ζ x y) ζ0) =
      fun x => ∑ s : Set.powersetCard (Fin 4) k,
        ζ0 (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) •
          sliceY Y ζ x y (b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) := by
    funext x
    rw [TauCeti.alternatingFormInner_eq_sum b]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [e]
  refine ⟨ContDiff.sum fun s _ => (hf _).const_smul _, fun x G hG => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply (fun s _ => (((hf _).const_smul _).of_le (by simp)).contDiffAt)]
  simp only [iteratedFDeriv_const_smul_apply' ((hf _).of_le (by simp)).contDiffAt, sum_apply,
    smul_apply]
  rw [Finset.sum_comm]
  rw [TauCeti.alternatingFormInner_eq_sum b G ζ0]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.smul_sum, hG, smul_eq_mul, mul_comm]

end CoreStep2Aux
end Existence
end EinsteinSmallDiameter
