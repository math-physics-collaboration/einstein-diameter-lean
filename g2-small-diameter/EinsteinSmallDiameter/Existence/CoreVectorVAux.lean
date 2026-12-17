import EinsteinSmallDiameter.Existence.SpacesLeavesAux2

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set Bundle

/-!
# Helper of `CoreVectorV.lean`: `V ↦ V♭` preserves smoothness on any `ℝ⁷`-manifold

The proof of `slv_isSmoothForm_flatφ` (`SpacesLeavesAux2.lean`) does not use compactness; this is
the same statement for an arbitrary smooth manifold `M` modelled on `ℝ⁷` with a smooth positive
3-form (needed on the non-compact model space `ℝ³ × Y`).
-/

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem cvv_isSmoothForm_flatφ {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφs : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hpos : ∀ x, IsPositive (φ x)) (V : (x : M) → TangentSpace 𝓘₇ x)
    (hV : ContMDiff 𝓘₇ (𝓘(ℝ, E7).prod 𝓘(ℝ, E7)) ∞
      (fun x => (⟨x, V x⟩ : TangentBundle 𝓘₇ M))) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ φ V) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφs) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  set rW : M → E7 := fun y => e.continuousLinearMapAt ℝ y (V y) with hrW
  have hrWs : ContMDiffAt 𝓘₇ 𝓘₇ ∞ rW x := by
    have h1 := (contMDiffAt_section_iff (F := E7) (E := TangentSpace 𝓘₇) (n := ∞) (s := V) x).1
      (hV.contMDiffAt (x := x))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [hbase] with y hy
    simp only [hrW]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy]
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × (E7 × E7)) ∞ (fun y => (rφ y, (rW y, v 0))) x :=
    hrφs.prodMk_space (hrWs.prodMk_space contMDiffAt_const)
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), IsPositive (rφ y) := fun y hy => by
    have := isPositive_pullAlt (hpos y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hUo : IsOpen {p : Alt 3 × (E7 × E7) | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hGat : ContDiffAt ℝ ∞ (fun p : Alt 3 × (E7 × E7) => slvMet p.1 p.2.1 p.2.2)
      (rφ x, (rW x, v 0)) :=
    slv_contDiffOn_met.contDiffAt (hUo.mem_nhds
      (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))
  have hcomp := hGat.contMDiffAt.comp x hpair
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  simp only [Function.comp]
  have h1 := slv_met_pullAlt (hpos y) (Bf y hy) ((Bf y hy).symm (V y)) (v 0)
  have e1 : rW y = (Bf y hy).symm (V y) := by
    simp only [hrW, Bf, ContinuousLinearEquiv.symm_symm]
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hy]
    rfl
  have e2 : rφ y = pullAlt ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (φ y) := by
    rw [hBf y hy]
  have e3 : (Bf y hy) (v 0) = (e.symmL ℝ y) (v 0) := by
    rw [← hBf y hy]; rfl
  show slvMet (φ y) (V y) (e.symmL ℝ y (v 0)) = slvMet (rφ y) (rW y) (v 0)
  rw [e1, e2, h1]
  have e4 : (Bf y hy) ((Bf y hy).symm (V y)) = V y := ContinuousLinearEquiv.apply_symm_apply _ _
  exact congrArg₂ (fun a b => slvMet (atPoint (k := 3) φ y) a b) e4.symm e3.symm

end Existence
end EinsteinSmallDiameter
