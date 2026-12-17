import EinsteinSmallDiameter.Existence.CoreStep2AuxW3
import EinsteinSmallDiameter.Existence.CoreStep2Aux8
import EinsteinSmallDiameter.Construction.AHRicciFlat

/-!
# Lemma S3 of `CoreStep2`: `Δ^H` commutes with `∧ Wⱼ` on `Y`

Assembly of `WedgeW.inner_hodgeLap_eq` (curvature terms vanish: `Ric = 0`, `R·Wⱼ = 0`) and
`WedgeW.laplace_bil` (`Δ_LB ⟨ν, Wⱼ⟩`) on `Y.ah.Y`.
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Module

namespace EinsteinSmallDiameter
namespace Existence
namespace WedgeW
open Construction CoreProduct CoreFrame CoreHodgeNAuxB CoreHodgeN Bochner1Aux

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- Pointwise: `⟨Δ^Hν, Wⱼ⟩(y) = -Δ_LB ⟨ν, Wⱼ⟩ (y)`. -/
theorem inner_lap_W (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (j : Fin 3) (y : Y.ah.Y) :
    TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2
        ((TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν).val y)
        ((Y.ah.W j).val y) =
      -TauCeti.Manifold.laplaceBeltrami 𝓘₄
        (fun z => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 2 (ν.val z) ((Y.ah.W j).val z)) y := by
  set o := Y.ah.orientation
  set b := onb4 o y
  set G : Y.ah.Y → ℝ := fun z =>
    TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 2 (ν.val z) ((Y.ah.W j).val z) with hG
  have hGs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ G :=
    TauCeti.IsSmoothForm.contMDiff_alternatingFormInner (I := 𝓘₄) (n := ∞) ν.property
      (Y.ah.W j).property
  have h2 := inner_hodgeLap_eq o ν (Y.ah.W j) y (AHRicciFlat.ricciFlat Y.ah y)
    (fun u v p q => AHRicciFlat.curv_W Y.ah j y u v p q) b
  have hF : ∀ z, ∃ b' : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ z),
      ((2 : ℝ) • G) z = frameBil ν (Y.ah.W j) z b' := by
    intro z
    refine ⟨onb4 o z, ?_⟩
    unfold frameBil
    rw [bil_two_inner]
    simp [hG]
  have hFs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ ((2 : ℝ) • G) := (contMDiff_const.mul hGs : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ fun z => (2 : ℝ) * G z)
  have hL := laplace_bil ν (Y.ah.W j)
    (fun z v => AHRicciFlat.W_parallel Y.ah j z v) hF hFs y b
  rw [TauCeti.Manifold.laplaceBeltrami_smul 𝓘₄ 2 (hGs.of_le (by norm_num)) y] at hL
  unfold sec2 at h2
  linarith

/-- **Lemma S3** (statement of `CoreStep2.hodgeLaplacian_wedge_W`). -/
theorem hodgeLaplacian_wedge_W_aux (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (j : Fin 3) :
    TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
        (TauCeti.SmoothForm.wedge
          (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν)
          (Y.ah.W j)) =
      TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 0 + 4 = 4 by norm_num)
        (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
          (TauCeti.SmoothForm.wedge ν (Y.ah.W j))) := by
  set f := TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
    (TauCeti.SmoothForm.wedge ν (Y.ah.W j)) with hf
  have hfun : (fun x => f.val x 0) = fun z =>
      TauCeti.alternatingFormInner (TangentSpace 𝓘₄ z) 2 (ν.val z) ((Y.ah.W j).val z) := by
    funext z
    have := CoreStep2Aux.star_wedge_W_val Y ν z j
    rw [← this]
    rfl
  apply Subtype.ext
  funext y
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![] := Subsingleton.elim _ _
  subst hv
  have hR := congrArg (fun r : TauCeti.RoughForm 𝓘₄ Y.ah.Y ℝ 0 => r y ![])
    (TauCeti.SmoothForm.hodgeLaplacian_eq_ofFunction_neg_laplaceBeltrami Y.ah.orientation
      (show 0 + 4 = 4 by norm_num) f)
  simp only [TauCeti.RoughForm.ofFunction_apply, Pi.neg_apply] at hR
  rw [hfun] at hR
  show (TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 + 0 = 4 by norm_num)
      (TauCeti.SmoothForm.wedge
        (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν)
        (Y.ah.W j))).val y ![] =
    (TauCeti.SmoothForm.hodgeLaplacian Y.ah.orientation (show 0 + 4 = 4 by norm_num) f).val y ![]
  rw [CoreStep2Aux.star_wedge_W_val Y _ y j, inner_lap_W Y ν j y]
  exact hR.symm

end WedgeW
end Existence
end EinsteinSmallDiameter
