import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-!
# Naturality of the Laplacian along `endMap` (helper file for `lap_endMap_eq_coordLap`)

`endOpen AH = {|z|² > R₁} ⊂ ℂ²` with the metric `endMetric` pulled back from `Y` by `endS = endMap|`: `endS` is a local
Riemannian isometry, hence `Δ_{endOpen} (u ∘ endS) x = Δ_Y u (endS x)` (`lap_endS`). What is left of
`lap_endMap_eq_coordLap` is the coordinate formula for `Δ_{endOpen}`.
-/

open scoped ContDiff ComplexConjugate Matrix Manifold
open Bundle TopologicalSpace

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

variable (AH : AtiyahHitchinData)

/-- The open set `{|z|² > R₁}` of `ℂ²`. -/
def endOpen : Opens C2 := ⟨{z : C2 | AH.R₁ < sqNorm z}, isOpen_lt continuous_const sqNorm_cont⟩

/-- `endMap` restricted to the open set. -/
noncomputable def endS (x : endOpen AH) : AH.Y := AH.endMap x.1

theorem endS_contMDiff : ContMDiff 𝓘(ℝ, C2) 𝓘(ℝ, E4) ∞ (endS AH) := by
  have h := AH.endMap_smooth.comp_contMDiff (contMDiff_subtypeVal (I := 𝓘(ℝ, C2)) (n := ∞) (U := endOpen AH))
    (fun x => x.2)
  exact h

theorem endS_mfderiv_invertible (x : endOpen AH) :
    (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x).IsInvertible := by
  have hloc := AH.endMap_localDiffeo ⟨x.1, x.2⟩
  have hA := hloc.isInvertible_mfderiv (by simp)
  have hB : (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x).IsInvertible :=
    ⟨TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, C2)) x, (TauCeti.Manifold.mfderiv_subtype_val x).symm⟩
  have hd1 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap x.1 :=
    (AH.endMap_smooth.mdifferentiableOn (by simp)) x.1 x.2 |>.mdifferentiableAt
      ((endOpen AH).isOpen.mem_nhds x.2)
  have hd2 : MDifferentiableAt 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x :=
    (contMDiff_subtypeVal (I := 𝓘(ℝ, C2)) (n := ∞) (U := endOpen AH)).mdifferentiableAt (by simp)
  have : mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) x =
      (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, E4) AH.endMap x.1).comp
        (mfderiv 𝓘(ℝ, C2) 𝓘(ℝ, C2) (Subtype.val : endOpen AH → C2) x) :=
    mfderiv_comp x hd1 hd2
  rw [this]
  obtain ⟨A, hAe⟩ := hA
  obtain ⟨B, hBe⟩ := hB
  exact ⟨B.trans A, by rw [← hAe, ← hBe]; rfl⟩

open TauCeti in
/-- The pulled-back metric of `Y` on the open set `{|z|² > R₁}` of `ℂ²`. -/
noncomputable def endMetric : ContMDiffRiemannianMetric 𝓘(ℝ, C2) ∞ C2
    (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
  (ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞) (F := E4)
    (V := fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y)).pullback (endS AH)
    (by simpa using endS_contMDiff AH) (fun x => (endS_mfderiv_invertible AH x).injective)

open TauCeti in
theorem lap_endS (u : AH.Y → ℝ) (x : endOpen AH) (hu : ContMDiffAt 𝓘(ℝ, E4) 𝓘(ℝ, ℝ) 2 u (endS AH x)) :
    letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
      ⟨(endMetric AH).toRiemannianMetric⟩
    letI : IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
      (Bundle.instIsContMDiffRiemannianBundle (endMetric AH)).of_le (by simp)
    TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, C2) (u ∘ endS AH) x =
      TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, E4) u (endS AH x) := by
  let gM := ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := 𝓘(ℝ, E4)) (n := ∞) (F := E4)
    (V := fun y : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) y)
  have hfs : ContMDiff 𝓘(ℝ, C2) 𝓘(ℝ, E4) (∞ + 1) (endS AH) := by simpa using endS_contMDiff AH
  have hgM : (⟨gM.toRiemannianMetric⟩ : RiemannianBundle (fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x)) =
      (inferInstance : RiemannianBundle (fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x)) := by
    have hinner : gM.toRiemannianMetric.inner = RiemannianBundle.g.inner := by
      ext x v w
      exact ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner
        (IB := 𝓘(ℝ, E4)) (n := ∞) (F := E4) (V := fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x) x v w
    refine congrArg RiemannianBundle.mk ?_
    cases h₁ : gM.toRiemannianMetric
    cases h₂ : RiemannianBundle.g (E := fun x : AH.Y ↦ TangentSpace 𝓘(ℝ, E4) x)
    rw [h₁, h₂] at hinner
    cases hinner
    rfl
  have hiso : letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
      ⟨(endMetric AH).toRiemannianMetric⟩
      IsLocalRiemannianIsometry 𝓘(ℝ, C2) 𝓘(ℝ, E4) (endS AH) :=
    by
      have h0 := gM.isLocalRiemannianIsometry_pullback_of_isInvertible hfs (endS_mfderiv_invertible AH)
      convert h0 using 1 <;> first | rfl | exact hgM.symm
  letI : RiemannianBundle (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    ⟨(endMetric AH).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘(ℝ, C2) 1 C2 (fun x : endOpen AH ↦ TangentSpace 𝓘(ℝ, C2) x) :=
    (Bundle.instIsContMDiffRiemannianBundle (endMetric AH)).of_le (by simp)
  exact hiso.laplaceBeltrami_comp hu

end EinsteinSmallDiameter.Construction.AHEndAux
