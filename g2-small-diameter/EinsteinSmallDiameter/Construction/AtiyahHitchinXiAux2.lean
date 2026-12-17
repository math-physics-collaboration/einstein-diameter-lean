import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.AtiyahHitchinXiAux1

/-!
# Helpers for the Killing-field lemmas (smoothness of the generator `ξ_j`)

`gen AH j y` is the generator `d/ds|₀ rot(rotSO3 j s) y` (it is `AHEndFacts.xi`, which unfolds to it).
-/

open Bundle
open scoped Manifold ContDiff Topology
namespace EinsteinSmallDiameter.Construction.AHXiAux2
open EinsteinSmallDiameter.Construction AHEndModel

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- The generator of the rotation subgroup about axis `j` (same as `AHEndFacts.xi`). -/
noncomputable def gen (AH : AtiyahHitchinData) (j : Fin 3) (y : AH.Y) : TangentSpace 𝓘₄ y :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘₄ (fun s : ℝ ↦ AH.rot (rotSO3 j s) y) 0 (1 : ℝ)

/-- `rotSO3 j 0 = 1`. -/
theorem rotSO3_zero (j : Fin 3) : rotSO3 j 0 = 1 := by
  apply Subtype.ext
  ext a b
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [rotSO3, rotAxis]

theorem xi_smooth' (AH : AtiyahHitchinData) (j : Fin 3) :
    ContMDiff 𝓘₄ (𝓘(ℝ, E4).tangent) ∞ (fun y ↦ (⟨y, gen AH j y⟩ : TangentBundle 𝓘₄ AH.Y)) := by
  set F : ℝ × AH.Y → AH.Y := fun p => AH.rot (rotSO3 j p.1) p.2 with hFdef
  have hF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ ∞ F := AH.rot_gen_smooth j
  have hTF : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)).tangent 𝓘(ℝ, E4).tangent ∞ (tangentMap (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F) :=
    hF.contMDiff_tangentMap (m := ∞) (by simp)
  have hσ : ContMDiff 𝓘₄ (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E4)).tangent ∞
      (fun y : AH.Y => (⟨((0:ℝ), y), ((1:ℝ), (0 : TangentSpace 𝓘₄ y))⟩ : TangentBundle (𝓘(ℝ, ℝ).prod 𝓘₄) (ℝ × AH.Y))) := by
    have := (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := 𝓘₄) (M' := AH.Y) (n := ∞))
    have h2 : ContMDiff 𝓘₄ (𝓘(ℝ, ℝ).tangent.prod 𝓘(ℝ, E4).tangent) ∞
        (fun y : AH.Y => ((⟨(0:ℝ), (1:ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ),
          (⟨y, (0 : TangentSpace 𝓘₄ y)⟩ : TangentBundle 𝓘₄ AH.Y))) :=
      contMDiff_const.prodMk (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘₄ : AH.Y → Type _))
    exact this.comp h2
  have hxi : ∀ y, gen AH j y = mfderiv (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F ((0:ℝ), y) ((1:ℝ), (0 : TangentSpace 𝓘₄ y)) := by
    intro y
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘₄) (fun s : ℝ => (s, y)) 0
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] TangentSpace 𝓘₄ y)) :=
      (hasMFDerivAt_id (x := (0:ℝ))).prodMk (hasMFDerivAt_const (c := y) (x := (0:ℝ)))
    have h2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F (0, y) :=
      (hF.mdifferentiable (by simp)) _
    have := (h2.hasMFDerivAt.comp (0:ℝ) h1).mfderiv
    unfold gen
    have e : (fun s : ℝ => AH.rot (rotSO3 j s) y) = F ∘ fun s : ℝ => (s, y) := rfl
    rw [e, this]
    rfl
  have hmain : (fun y ↦ (⟨y, gen AH j y⟩ : TangentBundle 𝓘₄ AH.Y)) =
      fun y => tangentMap (𝓘(ℝ, ℝ).prod 𝓘₄) 𝓘₄ F ⟨((0:ℝ), y), ((1:ℝ), (0 : TangentSpace 𝓘₄ y))⟩ := by
    funext y
    have h0 : F (0, y) = y := by
      show AH.rot (rotSO3 j 0) y = y
      rw [rotSO3_zero, AH.rot_one]
    simp only [tangentMap]
    exact Bundle.TotalSpace.ext h0.symm (heq_of_eq (hxi y))
  rw [hmain]
  exact hTF.comp hσ
/-- `|ξ_j|²` is smooth. -/
theorem gen_normSq_smooth (AH : AtiyahHitchinData) (j : Fin 3) :
    ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun z ↦ @inner ℝ (TangentSpace 𝓘₄ z) _ (gen AH j z) (gen AH j z)) :=
  (xi_smooth' AH j).inner_bundle (xi_smooth' AH j)

end EinsteinSmallDiameter.Construction.AHXiAux2
