import EinsteinSmallDiameter.AHBuild.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.Riemannian.Coercive

/-!
# Lemma M5: a `C^∞` field of bilinear forms on `E4` is a `C^∞` section of the bilinear-form bundle
-/

open scoped ContDiff Manifold
open Bundle EinsteinSmallDiameter.Construction TopologicalSpace

namespace EinsteinSmallDiameter.AHBuild.MetricM5

theorem trivAt_symm (x y : E4) (v : E4) :
    (trivializationAt E4 (TangentSpace 𝓘(ℝ, E4) : E4 → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, E4) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, E4)) (by simp)

theorem gSection_contMDiffAt' {g : E4 → E4 →L[ℝ] E4 →L[ℝ] ℝ} {y : E4} (hg : ContDiffAt ℝ ∞ g y) :
    ContMDiffAt 𝓘(ℝ, E4) (𝓘(ℝ, E4).prod 𝓘(ℝ, E4 →L[ℝ] E4 →L[ℝ] ℝ)) ∞
      (fun x : E4 ↦ TotalSpace.mk' (E4 →L[ℝ] E4 →L[ℝ] ℝ)
        (E := fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ) x (g x)) y := by
  refine (contMDiffAt_section_iff (IB := 𝓘(ℝ, E4)) (F := E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (E := fun x : E4 ↦ TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ)
    (s := g) y).mpr ?_
  convert hg.contMDiffAt using 1
  ext y v w
  simp only [hom_trivializationAt_apply]
  erw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
  simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
    trivAt_symm]
  rfl

end EinsteinSmallDiameter.AHBuild.MetricM5
