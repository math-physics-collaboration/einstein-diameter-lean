import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2

/-!
# Helpers of `CoreHodgeN.lean` (first group), part 2: smoothness of the star

* `chna_contDiffOn_starφ_pair`: `(w, β) ↦ ∗_w β` is smooth on `{w positive} × Alt k` (all degrees);
* `chna_isSmoothForm_comp_natural`: smoothness of a natural pointwise operation `G(φ x, η x)` of a smooth
  `3`-form `φ` and a smooth `k`-form `η` (generalisation of `isSmoothForm_comp_natural` to any degree).
-/

open scoped ContDiff Manifold Topology
open Bundle Filter Set

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The star of `o7` as a continuous linear map. -/
noncomputable def chna_starL {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) : Alt k →L[ℝ] Alt l :=
  LinearMap.toContinuousLinearMap (o7.formHodgeStar hkl).toLinearMap

theorem chna_starL_apply {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (x : Alt k) :
    chna_starL hkl x = o7.formHodgeStar hkl x := rfl

/-- Joint smoothness of the star on positive `3`-forms, in all degrees. -/
theorem chna_contDiffOn_starφ_pair {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt k => starφ q.1 hkl q.2)
      ({w : Alt 3 | IsPositive w} ×ˢ univ) := by
  have h := csn_contDiffOn_tr (k := k) (l := l) (chna_starL hkl)
    (fun U hU x => by
      rw [chna_starL_apply, chna_starL_apply]; exact csn_star0_stab U hU hkl x)
  refine h.congr (fun q _ => ?_)
  simp only [csnTr, starφ, chna_starL_apply]

/-- Lemma `contDiffOn_starφ`. -/
theorem chna_contDiffOn_starφ {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    ContDiffOn ℝ ∞ (fun w => starφ w hkl β) {w : Alt 3 | IsPositive w} := by
  have h1 : ContDiffOn ℝ ∞ (fun w : Alt 3 => (w, β)) {w : Alt 3 | IsPositive w} :=
    (contDiff_id.prodMk contDiff_const).contDiffOn
  have h2 := (chna_contDiffOn_starφ_pair hkl).comp h1 (fun w hw => ⟨hw, trivial⟩)
  refine h2.congr (fun w _ => ?_)
  simp only [Function.comp_apply]

/-- For fixed `w`, `β ↦ ∗_w β` is a continuous linear map (`w` positive or not: junk values are linear too). -/
noncomputable def chna_starCLM (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) :
    Alt k →L[ℝ] Alt l :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)).comp
    ((chna_starL hkl).comp
      (ContinuousAlternatingMap.compContinuousLinearMapCLM (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)))

theorem chna_starCLM_apply (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β : Alt k) :
    chna_starCLM w hkl β = starφ w hkl β := rfl

theorem chna_isSmoothForm_comp_natural {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {k m : ℕ}
    (G : Alt 3 → Alt k → Alt m) (U : Set (Alt 3 × Alt k)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k => G p.1 p.2) U)
    (hUB : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      (pullAlt (B : E7 →L[ℝ] E7) p.1, pullAlt (B : E7 →L[ℝ] E7) p.2) ∈ U)
    (hnat : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      G (pullAlt (B : E7 →L[ℝ] E7) p.1) (pullAlt (B : E7 →L[ℝ] E7) p.2) =
        pullAlt (B : E7 →L[ℝ] E7) (G p.1 p.2))
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (η : TauCeti.RoughForm 𝓘₇ M ℝ k) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hp : ∀ x, (atPoint (k := 3) φ x, atPoint (k := k) η x) ∈ U) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt fun x => G (atPoint (k := 3) φ x) (atPoint (k := k) η x)) := by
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
  exact (congrArg (fun a : Alt m => a v) this).symm

end Existence
end EinsteinSmallDiameter
