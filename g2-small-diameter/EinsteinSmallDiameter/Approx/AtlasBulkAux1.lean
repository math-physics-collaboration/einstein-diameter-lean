import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import TauCeti.Geometry.Manifold.Flow.Parametric
import TauCeti.Geometry.Manifold.ContMDiff.ContinuousLinearEquiv

/-!
# Bulk atlas, auxiliary 1: the horizontal vector field is smooth

Generic fact (`abx_dual_field`): if `Φ : M → (E7 →L E7)` is an invertible operator family which is smooth in the tangent
trivialisations, then `(w, p) ↦ (Φ p)⁻¹ (c w)` is a smooth family of tangent vectors.
-/

open scoped ContDiff Manifold
open Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Generic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M]

/-- **The field dual to a smooth invertible coframe-type operator family is smooth.** -/
theorem abx_dual_field (Φ : M → E7 →L[ℝ] E7) (hinv : ∀ p, (Φ p).IsInvertible)
    (hΦ : ∀ x₀ : M, ContMDiffAt 𝓘₇ 𝓘(ℝ, E7 →L[ℝ] E7) ∞
      (fun y => (Φ y).comp (((trivializationAt E7 (TangentSpace 𝓘₇) x₀).symmL ℝ y : E7 →L[ℝ] E7))) x₀)
    (c : E6 → E7) (hc : ContDiff ℝ ∞ c) :
    ContMDiff (𝓘(ℝ, E6).prod 𝓘₇) (𝓘₇).tangent ∞
      (fun z : E6 × M => (⟨z.2, (Φ z.2).inverse (c z.1)⟩ : TangentBundle 𝓘₇ M)) := by
  intro z₀
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd, ?_⟩
  set e := trivializationAt E7 (TangentSpace 𝓘₇) z₀.2 with he
  have hC : ContMDiffAt (𝓘(ℝ, E6).prod 𝓘₇) 𝓘(ℝ, E7 →L[ℝ] E7) ∞
      (fun z : E6 × M => (Φ z.2).comp ((e.symmL ℝ z.2 : E7 →L[ℝ] E7))) z₀ :=
    (hΦ z₀.2).comp z₀ contMDiffAt_snd
  have hbase : z₀.2 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) z₀.2
  have hEq : ∀ p ∈ e.baseSet, ∀ w : E6, (e ⟨p, (Φ p).inverse (c w)⟩).2 =
      ((Φ p).comp (e.symmL ℝ p : E7 →L[ℝ] E7)).inverse (c w) := by
    intro p hp w
    let T : E7 ≃L[ℝ] E7 := (e.continuousLinearEquivAt ℝ p hp).symm
    have hT : (e.symmL ℝ p : E7 →L[ℝ] E7) = (T : E7 →L[ℝ] E7) :=
      (e.symm_continuousLinearEquivAt_eq' hp).symm
    have h2 : (e ⟨p, (Φ p).inverse (c w)⟩).2 =
        (e.continuousLinearEquivAt ℝ p hp) ((Φ p).inverse (c w)) := by
      rfl
    rw [h2, hT, ContinuousLinearMap.inverse_comp_equiv]
    rfl
  have hinvC : ((Φ z₀.2).comp (e.symmL ℝ z₀.2 : E7 →L[ℝ] E7)).IsInvertible := by
    let T : E7 ≃L[ℝ] E7 := (e.continuousLinearEquivAt ℝ z₀.2 hbase).symm
    have hT : (e.symmL ℝ z₀.2 : E7 →L[ℝ] E7) = (T : E7 →L[ℝ] E7) :=
      (e.symm_continuousLinearEquivAt_eq' hbase).symm
    rw [hT]
    exact (hinv z₀.2).comp (ContinuousLinearMap.isInvertible_equiv)
  have hInv : ContMDiffAt (𝓘(ℝ, E6).prod 𝓘₇) 𝓘(ℝ, E7 →L[ℝ] E7) ∞
      (fun z : E6 × M => ((Φ z.2).comp ((e.symmL ℝ z.2 : E7 →L[ℝ] E7))).inverse) z₀ := by
    rw [← contMDiffWithinAt_univ] at hC ⊢
    exact hC.clm_inverse hinvC
  have hcc : ContMDiffAt (𝓘(ℝ, E6).prod 𝓘₇) 𝓘(ℝ, E7) ∞ (fun z : E6 × M => c z.1) z₀ :=
    (hc.contMDiff.contMDiffAt).comp z₀ contMDiffAt_fst
  refine (hInv.clm_apply hcc).congr_of_eventuallyEq ?_
  have hmem : ∀ᶠ z : E6 × M in nhds z₀, z.2 ∈ e.baseSet :=
    continuous_snd.continuousAt.eventually (e.open_baseSet.mem_nhds hbase)
  filter_upwards [hmem] with z hz
  exact hEq z.2 hz z.1

end Generic

end Approx
end EinsteinSmallDiameter
