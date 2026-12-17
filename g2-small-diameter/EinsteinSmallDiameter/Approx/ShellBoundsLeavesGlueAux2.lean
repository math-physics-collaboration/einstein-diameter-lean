import EinsteinSmallDiameter.Approx.SolutionParts
import EinsteinSmallDiameter.Approx.ShellSplitAux2

/-!
# Helpers for `ShellBoundsLeavesGlue`: generic descent of forms (`sblg_descend`)

The pointwise push-forward `sbgV g α a = α_a ∘ (Dg_a)⁻¹` and its independence of the chosen source point.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- The derivative of `g` at `a` as an endomorphism of `E7` (the tangent spaces are `E7` by definition). -/
noncomputable def sbgD {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]
    {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] (g : X → M) (a : X) : E7 →L[ℝ] E7 :=
  mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) g a

/-- Push-forward of the value of the form `α` at `a` along the derivative of `g` at `a`: `α_a ∘ (Dg_a)⁻¹`. -/
noncomputable def sbgV {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] {k : ℕ}
    (M : Type) [TopologicalSpace M] [ChartedSpace E7 M]
    (g : X → M) (α : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k) (a : X) : E7 [⋀^Fin k]→L[ℝ] ℝ :=
  (show E7 [⋀^Fin k]→L[ℝ] ℝ from α a).compContinuousLinearMap (sbgD (M := M) g a).inverse

theorem sbgV_pull {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] {k : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    (g : X → M) (α : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k) (a : X)
    (hinv : (sbgD (M := M) g a).IsInvertible) (v : Fin k → E7) :
    sbgV M g α a (fun i ↦ sbgD (M := M) g a (v i)) = α a v := by
  unfold sbgV
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have h : ∀ i, (sbgD (M := M) g a).inverse (sbgD (M := M) g a (v i)) = v i :=
    fun i ↦ (hinv.inverse_apply_eq (x := v i) (y := _)).2 rfl
  rw [show (⇑(sbgD (M := M) g a).inverse ∘ fun i ↦ sbgD (M := M) g a (v i)) = v from funext h]
  rfl

/-- The key comparison: if a local map `ℓ` over `M` pulls `α'` back to `α` at `a`, the push-forwards agree. -/
theorem sbgV_eq {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E7 Y] [IsManifold 𝓘(ℝ, E7) ∞ Y] {k : ℕ}
    {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘(ℝ, E7) ∞ M]
    (g : X → M) (g' : Y → M) (α : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k)
    (α' : TauCeti.RoughForm 𝓘(ℝ, E7) Y ℝ k) (a : X)
    (hg : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ g a)
    {ℓ : X → Y} (hg' : IsLocalDiffeomorphAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ g' (ℓ a))
    (U : Set X) (hU : IsOpen U) (haU : a ∈ U)
    (hℓ : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ℓ U) (hgℓ : ∀ y ∈ U, g' (ℓ y) = g y)
    (hα : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ α') a = α a) :
    sbgV M g α a = sbgV M g' α' (ℓ a) := by
  have hℓd : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ a :=
    (hℓ.contMDiffAt (hU.mem_nhds haU)).mdifferentiableAt (by simp)
  have hev : (g' ∘ ℓ) =ᶠ[nhds a] g := by
    filter_upwards [hU.mem_nhds haU] with y hy using hgℓ y hy
  have hcomp : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (g' ∘ ℓ) a =
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) g' (ℓ a)).comp (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ a) :=
    mfderiv_comp a (hg'.mdifferentiableAt (by simp)) hℓd
  have hde := Filter.EventuallyEq.mfderiv_eq (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) hev
  have hD : sbgD (M := M) g a = (sbgD (M := M) g' (ℓ a)).comp (sbgD ℓ a) := by
    apply ContinuousLinearMap.ext
    intro v
    have h2 : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (g' ∘ ℓ) a) v = (sbgD (M := M) g a) v :=
      congrFun (congrArg DFunLike.coe hde) v
    have h3 : (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (g' ∘ ℓ) a) v =
        (sbgD (M := M) g' (ℓ a)) (sbgD ℓ a v) :=
      congrFun (congrArg DFunLike.coe hcomp) v
    exact h2.symm.trans h3
  have hi : (sbgD (M := M) g a).IsInvertible := hg.isInvertible_mfderiv (by simp)
  have hi' : (sbgD (M := M) g' (ℓ a)).IsInvertible := hg'.isInvertible_mfderiv (by simp)
  have hpa : ∀ v : Fin k → E7, α a v = α' (ℓ a) (fun i ↦ sbgD ℓ a (v i)) := by
    intro v
    rw [← hα]
    exact TauCeti.mpullback_apply ℓ α' a v
  ext w
  unfold sbgV
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply]
  show α a _ = α' (ℓ a) _
  rw [hpa]
  congr 1
  funext i
  have h1 : sbgD (M := M) g' (ℓ a) (sbgD ℓ a ((sbgD (M := M) g a).inverse (w i))) = w i := by
    rw [← ContinuousLinearMap.comp_apply, ← hD]
    exact (hi.inverse_apply_eq (x := _) (y := _)).1 rfl |>.symm
  exact (hi'.inverse_apply_eq (x := _) (y := _)).2 h1.symm |>.symm

end Approx
end EinsteinSmallDiameter
