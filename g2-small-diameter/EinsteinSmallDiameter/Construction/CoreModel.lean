import TauCeti.Geometry.Manifold.ModelTransport.Diffeomorph
import EinsteinSmallDiameter.MainStatement
import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.Stabiliser

/-!
# The model `N × Y` of the cores, as a manifold modelled on `ℝ⁷`

`N_σ ≅ ℝ³` (coordinates `(n¹,n²,n³)`, `nPoint`) and `Y` is the Atiyah–Hitchin manifold at unit
scale (`AtiyahHitchinData`). The product `ℝ³ × Y` is charted over `ℝ³ × ℝ⁴` (Mathlib product
charts) and then over `ℝ⁷ = E7` through a fixed linear isomorphism `ℝ³ × ℝ⁴ ≃ ℝ⁷`
(`ChartedSpace.comp`), so that the glued manifold is modelled on `E7` as `MainStatement` requires.
-/

open scoped ContDiff Manifold
open Topology

namespace EinsteinSmallDiameter.Construction

/-- `dim(ℝ³ × ℝ⁴) = dim ℝ⁷`.

Proof plan: `Module.finrank_prod`, `finrank_euclideanSpace_fin` (unfold the definitions `E4`,
`E7`: `show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4)) = …`). -/
theorem finrank_E34 : Module.finrank ℝ (E3 × E4) = Module.finrank ℝ E7 := by
  show Module.finrank ℝ (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4)) =
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 7))
  rw [Module.finrank_prod]
  simp

/-- A fixed linear isomorphism `ℝ³ × ℝ⁴ ≃ ℝ⁷`. -/
noncomputable def e37 : (E3 × E4) ≃L[ℝ] E7 := ContinuousLinearEquiv.ofFinrankEq finrank_E34

/-- `ℝ³ × ℝ⁴` (as the product model `ModelProd E3 E4`) charted over `ℝ⁷` by the single chart
`e37`. -/
noncomputable instance chartedSpace_E34 : ChartedSpace E7 (ModelProd E3 E4) :=
  (e37.toHomeomorph.isOpenEmbedding : IsOpenEmbedding (e37 : E3 × E4 → E7)).singletonChartedSpace

/-- `ℝ³ × Y` charted over `ℝ⁷` (composition of the product charts with `e37`). -/
noncomputable instance coreChartedSpace (AH : AtiyahHitchinData) : ChartedSpace E7 (E3 × AH.Y) :=
  ChartedSpace.comp E7 (ModelProd E3 E4) (E3 × AH.Y)

/-- `ℝ³ × Y` is a smooth manifold modelled on `𝓘(ℝ, E7)`.

Proof plan: the transition maps of the composed atlas are `e37 ∘ (τ₁ × τ₂) ∘ e37⁻¹` with `τ₁ = id`
and `τ₂` a transition map of `Y` (`AH.isManifold`); smooth by `ContDiffOn.prodMap`,
`ContinuousLinearEquiv.contDiff`. Use `isManifold_of_contDiffOn` (Mathlib
`Geometry/Manifold/IsManifold/Basic.lean`) with `chartAt_comp`; or, if available, a model-change
lemma (`ModelWithCorners.transContinuousLinearEquiv`, Tau Ceti `Gluing/ModelChange.lean`). -/
instance core_isManifold (AH : AtiyahHitchinData) : IsManifold 𝓘(ℝ, E7) ∞ (E3 × AH.Y) := by
  let Φ : ModelProd E3 E4 ≃ₘ^∞⟮𝓘(ℝ, E3).prod 𝓘(ℝ, E4), 𝓘(ℝ, E7)⟯ E7 :=
    { toEquiv := e37.toEquiv
      contMDiff_toFun := by
        have h : ContMDiff 𝓘(ℝ, E3 × E4) 𝓘(ℝ, E7) ∞ e37 := e37.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h
      contMDiff_invFun := by
        have h : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E3 × E4) ∞ e37.symm := e37.symm.contDiff.contMDiff
        rw [← modelWithCornersSelf_prod]
        exact h }
  have h := Φ.isManifold_chartedSpaceComp (E3 × AH.Y)
  have hE : chartedSpace_E34 =
      (Φ.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace (by simp)) := by
    have : (e37.toHomeomorph.isOpenEmbedding : Topology.IsOpenEmbedding (e37 : E3 × E4 → E7)).toOpenPartialHomeomorph _ = Φ.toHomeomorph.toOpenPartialHomeomorph := by
      refine OpenPartialHomeomorph.ext _ _ (fun x => rfl) (fun x => ?_) rfl
      obtain ⟨y, rfl⟩ := e37.toHomeomorph.surjective x
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
      exact (e37.toHomeomorph.symm_apply_apply y).symm
    unfold chartedSpace_E34 Topology.IsOpenEmbedding.singletonChartedSpace
    congr 1
  unfold coreChartedSpace
  rw [hE]
  exact h

end EinsteinSmallDiameter.Construction
