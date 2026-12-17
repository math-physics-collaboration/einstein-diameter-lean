import EinsteinSmallDiameter.Approx.AtlasCptAux4
import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# Core compact pieces: normalised charts of `Y`

`acpt_normaliser`: at every point of an extended chart, a linear normaliser `A` making the chart `z ↦ (extChartAt yc).symm (zc + A z)`
an isometry (for the Riemannian norm of `Y`) at `z = 0` (Gram–Schmidt).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem acpt_normaliser (AH : AtiyahHitchinData) (yc : AH.Y) (zc : E4)
    (hz : zc ∈ (extChartAt 𝓘₄ yc).target) :
    ∃ A : E4 ≃L[ℝ] E4, ∀ w : E4,
      ‖mfderiv 𝓘₄ 𝓘₄ (fun z : E4 => (extChartAt 𝓘₄ yc).symm (zc + A z)) 0 w‖ = ‖w‖ := by
  have hz' : zc ∈ interior (extChartAt 𝓘₄ yc).target := by
    rw [(isOpen_extChartAt_target (I := 𝓘₄) yc).interior_eq]; exact hz
  obtain ⟨e, he⟩ := (TauCeti.isLocalDiffeomorphAt_extChartAt_symm (n := ∞) hz').isInvertible_mfderiv (by simp)
  set T := TangentSpace 𝓘₄ ((extChartAt 𝓘₄ yc).symm zc) with hT
  have : FiniteDimensional ℝ T := inferInstanceAs (FiniteDimensional ℝ E4)
  have hfin : Module.finrank ℝ T = 4 := finrank_euclideanSpace_fin
  let b : OrthonormalBasis (Fin 4) ℝ T := (stdOrthonormalBasis ℝ T).reindex (finCongr hfin)
  let J : E4 ≃ₗᵢ[ℝ] T := b.repr.symm
  let Al : E4 ≃ₗ[ℝ] E4 := J.toLinearEquiv.trans e.toLinearEquiv.symm
  let A : E4 ≃L[ℝ] E4 := Al.toContinuousLinearEquiv
  refine ⟨A, fun w => ?_⟩
  have key : ∀ x0 : E4, x0 = zc → ‖mfderiv 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ yc).symm x0 (A w)‖ = ‖w‖ := by
    intro x0 hx0
    subst hx0
    have h1 : mfderiv 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ yc).symm x0 (A w) = e (A w) := by rw [← he]; rfl
    rw [h1]
    have h2 : e (A w) = J w := by
      show e (e.symm (J w)) = J w
      exact e.apply_symm_apply _
    rw [h2]
    exact J.norm_map w
  have hg : MDifferentiableAt 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ yc).symm (zc + A 0) := by
    have h0 : zc + A 0 = zc := by simp
    rw [h0]
    have hc : ContMDiffAt 𝓘₄ 𝓘₄ ∞ (extChartAt 𝓘₄ yc).symm zc :=
      (contMDiffOn_extChartAt_symm yc).contMDiffAt ((isOpen_extChartAt_target yc).mem_nhds hz)
    exact hc.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt 𝓘₄ 𝓘₄ (fun z : E4 => zc + A z) 0 :=
    (show ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun z : E4 => zc + A z) 0 from
      (contDiff_const.add A.contDiff).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓘₄) (I' := 𝓘₄) (I'' := 𝓘₄) (0 : E4) hg hf
  have hAd : mfderiv 𝓘₄ 𝓘₄ (fun z : E4 => zc + A z) 0 = (A : E4 →L[ℝ] E4) := by
    rw [mfderiv_eq_fderiv]; exact ((A : E4 →L[ℝ] E4).hasFDerivAt.const_add zc).fderiv
  have h3 : mfderiv 𝓘₄ 𝓘₄ (fun z : E4 => (extChartAt 𝓘₄ yc).symm (zc + A z)) 0 w =
      mfderiv 𝓘₄ 𝓘₄ (extChartAt 𝓘₄ yc).symm (zc + A 0) (A w) := by
    have := congrArg (fun L => L w) hcomp
    rw [hAd] at this
    exact this
  rw [h3]
  exact key _ (by simp)

end Approx
end EinsteinSmallDiameter
