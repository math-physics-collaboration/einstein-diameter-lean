import EinsteinSmallDiameter.Construction.Core
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux1
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel

/-!
# `id × endMap` is a local diffeomorphism `ℝ³ × ℂ² → ℝ³ × Y` for the `ℝ⁷`-charts (helper of `nu_localDiffeo`)

`npd8_Psi_localDiffeo`: product of the identity and `AH.endMap_localDiffeo` (`IsLocalDiffeomorphAt.prodMap`), transported to the
`ℝ⁷`-charts of `ℝ³ × Y` by `Φ37.chartedSpaceCompDiffeomorph`.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

variable {AH : AtiyahHitchinData}

theorem npd8_prod_localDiffeo (w : E3 × C2) (hw : AH.R₁ < sqNorm w.2) :
    IsLocalDiffeomorphAt (𝓘(ℝ, E3).prod 𝓘(ℝ, C2)) (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) ∞
      (Prod.map id AH.endMap : E3 × C2 → E3 × AH.Y) w :=
  IsLocalDiffeomorphAt.prodMap ((Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞).isLocalDiffeomorph w.1)
    (AH.endMap_localDiffeo ⟨w.2, hw⟩)

/-- `(n, z) ↦ (n, endMap z)` is a local diffeomorphism `ℝ³ × ℂ² → ℝ³ × Y` (with the `ℝ⁷`-charts of `ℝ³ × Y`). -/
theorem npd8_Psi_localDiffeo (w : E3 × C2) (hw : AH.R₁ < sqNorm w.2) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞
      (fun w : E3 × C2 => (w.1, AH.endMap w.2) : E3 × C2 → E3 × AH.Y) w := by
  have key : IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) (𝓘(ℝ, E3).prod 𝓘(ℝ, E4)) ∞
      (Prod.map id AH.endMap : E3 × C2 → E3 × AH.Y) w := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact npd8_prod_localDiffeo (AH := AH) w hw
  have h : letI := Φ37.toHomeomorph.chartedSpaceComp (E3 × AH.Y)
      IsLocalDiffeomorphAt 𝓘(ℝ, E3 × C2) 𝓘(ℝ, E7) ∞
        (fun w : E3 × C2 => (w.1, AH.endMap w.2) : E3 × C2 → E3 × AH.Y) w := by
    let _ := Φ37.toHomeomorph.chartedSpaceComp (E3 × AH.Y)
    let D := Φ37.chartedSpaceCompDiffeomorph (E3 × AH.Y)
    exact IsLocalDiffeomorphAt.comp (hf := key) (hg := D.symm.isLocalDiffeomorph _)
  rw [← coreChartedSpace_eq] at h
  exact h

end EinsteinSmallDiameter.Construction.PrequantumCert
