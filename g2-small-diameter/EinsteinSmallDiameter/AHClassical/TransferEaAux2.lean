import EinsteinSmallDiameter.AHClassical.ToDataDefs
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux2
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-!
# Part 2: lemma E0 (`xiFlatR_smooth`) and lemma E4 (`gen_param`)
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHClassical.TransferEaAux2

open EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Q : AtiyahHitchinClassical)

theorem gen_smooth (Q : AtiyahHitchinClassical) (j : Fin 3) :
    ContMDiff 𝓘₄ (𝓘(ℝ, E4).tangent) ∞ (fun y ↦ (⟨y, gen Q j y⟩ : TangentBundle 𝓘₄ Q.Y)) := by
  set F : ℝ × Q.Y → Q.Y := fun p => Q.rot (rotSO3 j p.1) p.2 with hFdef
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ ∞ F := Q.rot_gen_smooth j
  have hTF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)).tangent 𝓘(ℝ, E4).tangent ∞ (tangentMap (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F) :=
    hF.contMDiff_tangentMap (m := ∞) (by simp)
  have hσ : ContMDiff 𝓘₄ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)).tangent ∞
      (fun y : Q.Y => (⟨((0:ℝ), y), ((1:ℝ), (0 : TangentSpace 𝓘₄ y))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘₄) (ℝ × Q.Y))) := by
    have := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘₄) (M' := Q.Y) (n := ∞))
    have h2 : ContMDiff 𝓘₄ (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, E4).tangent) ∞
        (fun y : Q.Y => ((⟨(0:ℝ), (1:ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
          (⟨y, (0 : TangentSpace 𝓘₄ y)⟩ : TangentBundle 𝓘₄ Q.Y))) :=
      contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘₄ : Q.Y → Type _))
    exact this.comp h2
  have hxi : ∀ y, gen Q j y = mfderiv (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F ((0:ℝ), y) ((1:ℝ), (0 : TangentSpace 𝓘₄ y)) := by
    intro y
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₄) (fun s : ℝ => (s, y)) 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace 𝓘₄ y)) :=
      (hasMFDerivAt_id (x := (0:ℝ))).prodMk (hasMFDerivAt_const (c := y) (x := (0:ℝ)))
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F (0, y) :=
      (hF.mdifferentiable (by simp)) _
    have := (h2.hasMFDerivAt.comp (0:ℝ) h1).mfderiv
    unfold gen
    have e : (fun s : ℝ => Q.rot (rotSO3 j s) y) = F ∘ fun s : ℝ => (s, y) := rfl
    rw [e, this]
    rfl
  have hmain : (fun y ↦ (⟨y, gen Q j y⟩ : TangentBundle 𝓘₄ Q.Y)) =
      fun y => tangentMap (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F ⟨((0:ℝ), y), ((1:ℝ), (0 : TangentSpace 𝓘₄ y))⟩ := by
    funext y
    have h0 : F (0, y) = y := by
      show Q.rot (rotSO3 j 0) y = y
      rw [AHXiAux2.rotSO3_zero, Q.rot_one]
    simp only [tangentMap]
    exact Bundle.TotalSpace.ext h0.symm (heq_of_eq (hxi y))
  rw [hmain]
  exact hTF.comp hσ

theorem xiFlatR_smooth (j : Fin 3) : TauCeti.IsSmoothForm 𝓘₄ ∞ (xiFlatR Q j) := by
  refine (TauCeti.isSmoothForm_ofSubsingleton_iff (F := ℝ)
    (α := fun y => innerSL ℝ (gen Q j y))).2 ?_
  intro x
  exact ContMDiffWithinAt.innerSL_bundle (I := 𝓘₄) (F := E4) (V := fun x : Q.Y ↦ TangentSpace 𝓘₄ x)
    (gen_smooth Q j x)

end EinsteinSmallDiameter.AHClassical.TransferEaAux2
