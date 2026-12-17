import EinsteinSmallDiameter.Existence.PackageFieldsAux

open scoped Manifold ContDiff Topology
open Bundle TauCeti Filter

/-!
# Smoothness of natural pointwise operations of arbitrary degrees

`symb_isSmoothForm_comp_natural`: copy of `isSmoothForm_comp_natural` (`PackageFieldsAux.lean`, degrees `3,3 → 4`)
for `G : Alt 3 → Alt k → Alt l` (used for the Hodge stars of degrees `1 → 6` and `7 → 0` in `d*`).
-/

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- Smoothness of a natural pointwise operation on pairs of forms. -/
theorem symb_isSmoothForm_comp_natural {k l : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M]
    (G : Alt 3 → Alt k → Alt l) (U : Set (Alt 3 × Alt k)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k => G p.1 p.2) U)
    (hUB : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      (pullAlt (B : E7 →L[ℝ] E7) p.1, pullAlt (B : E7 →L[ℝ] E7) p.2) ∈ U)
    (hnat : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      G (pullAlt (B : E7 →L[ℝ] E7) p.1) (pullAlt (B : E7 →L[ℝ] E7) p.2) =
        pullAlt (B : E7 →L[ℝ] E7) (G p.1 p.2))
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (η : TauCeti.RoughForm 𝓘₇ M ℝ k) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hp : ∀ x, (atPoint (k := 3) φ x, atPoint (k := k) η x) ∈ U) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt (k := l) fun x => G (atPoint (k := 3) φ x) (atPoint (k := k) η x)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφ) x
  have hη' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hη) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rη : M → Alt k := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (η y) with hrη
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  have hrηs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt k) ∞ rη x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hη' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt k) ∞ (fun y => (rφ y, rη y)) x :=
    hrφs.prodMk_space hrηs
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), (rφ y, rη y) ∈ U := fun y hy => by
    have := hUB _ (hp y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hGat : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt k => G p.1 p.2) (rφ x, rη x) :=
    hG.contDiffAt (hU.mem_nhds (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))
  have hcomp := hGat.contMDiffAt.comp x hpair
  rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hcomp
  refine (hcomp v).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hp y) (Bf y hy)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact (congrArg (fun a : Alt l => a v) this).symm



end Existence
end EinsteinSmallDiameter
