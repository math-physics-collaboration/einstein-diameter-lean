import EinsteinSmallDiameter.Existence.PairChartNaturalAux1

/-!
# Helpers of `PairChartNatural.lean` (2): smoothness of the pointwise operations as forms

`pcn_isSmoothForm_comp` (copy of `csn_isSmoothForm_comp_natural` with a second argument of any degree `a`),
`pcn_isSmoothForm_star1` (the 6-form `∗_φ v`) and `pcn_isSmoothForm_E` (the 3-form
`ι_{v♯}Θ(φ) + f φ`, the integrand of `muGen` for `V = v♯`, `u = f`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology RealInnerProductSpace
open Bundle Filter Set Metric

namespace EinsteinSmallDiameter
namespace Existence
open G2

local notation "𝓘₇" => 𝓘(ℝ, E7)

section forms
variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] [IsManifold 𝓘₇ ∞ M] [T2Space M]

/-- `C¹` version of `isSmoothForm_comp_natural` (the first argument `∞`, the second `C¹`). -/
theorem pcn_isSmoothForm_comp {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M] {a m : ℕ}
    (G : Alt 3 → Alt a → Alt m) (U : Set (Alt 3 × Alt a)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt a => G p.1 p.2) U)
    (hUB : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      (pullAlt (B : E7 →L[ℝ] E7) p.1, pullAlt (B : E7 →L[ℝ] E7) p.2) ∈ U)
    (hnat : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      G (pullAlt (B : E7 →L[ℝ] E7) p.1) (pullAlt (B : E7 →L[ℝ] E7) p.2) =
        pullAlt (B : E7 →L[ℝ] E7) (G p.1 p.2))
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (η : TauCeti.RoughForm 𝓘₇ M ℝ a) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η) (hp : ∀ x, (atPoint (k := 3) φ x, atPoint (k := a) η x) ∈ U) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => G (atPoint (k := 3) φ x) (atPoint (k := a) η x)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφ) x
  have hη' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hη) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rη : M → Alt a := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (η y) with hrη
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) 1 rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact (hφ' w).of_le (by simp)
  have hrηs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt a) 1 rη x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hη' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt a) 1 (fun y => (rφ y, rη y)) x :=
    hrφs.prodMk_space hrηs
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), (rφ y, rη y) ∈ U := fun y hy => by
    have := hUB _ (hp y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hGat : ContDiffAt ℝ 1 (fun p : Alt 3 × Alt a => G p.1 p.2) (rφ x, rη x) :=
    (hG.contDiffAt (hU.mem_nhds (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))).of_le (by simp)
  have hcomp := hGat.contMDiffAt.comp x hpair
  rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hcomp
  refine (hcomp v).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hp y) (Bf y hy)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact (congrArg (fun a : Alt m => a v) this).symm


noncomputable def pcnStar1L : Alt 1 →L[ℝ] Alt 6 :=
  LinearMap.toContinuousLinearMap (o7.formHodgeStar one_add_six).toLinearMap

theorem pcn_contDiffOn_star1 :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => starφ q.1 one_add_six q.2)
      ({w : Alt 3 | IsPositive w} ×ˢ univ) :=
  csn_contDiffOn_tr (k := 1) (l := 6) pcnStar1L (fun U hU x => csn_star0_stab U hU one_add_six x)

theorem pcn_isSmoothForm_star1 (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v)
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => starφ (atPoint (k := 3) φ x) one_add_six (atPoint (k := 1) v x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 1 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact pcn_isSmoothForm_comp (fun w η => starφ w one_add_six η) _ hUo
    (pcn_contDiffOn_star1.mono (fun p hp => ⟨hp, trivial⟩)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B one_add_six p.2) φ v hφ hv hp

theorem pcn_contDiffOn_pcSharp :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => pcSharp q.1 q.2)
      ({w : Alt 3 | IsPositive w} ×ˢ univ) := by
  unfold pcSharp
  have hs : ∀ i j : Fin 7, ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => symGw q.1 i j * q.2 ![E7.e j])
      ({w : Alt 3 | IsPositive w} ×ˢ univ) := by
    intro i j
    refine ContDiffOn.mul ?_ ?_
    · exact (fac_symGw_smooth i j).comp contDiff_fst.contDiffOn (fun q hq => hq.1)
    · have h : ContDiff ℝ ∞ (fun v : Alt 1 => v ![E7.e j]) :=
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => E7) ℝ ![E7.e j]).comp
          (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).contDiff
      exact (h.comp contDiff_snd).contDiffOn
  have hsum : ∀ i : Fin 7, ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => ∑ j, symGw q.1 i j * q.2 ![E7.e j])
      ({w : Alt 3 | IsPositive w} ×ˢ univ) := fun i => ContDiffOn.sum (fun j _ => hs i j)
  refine ContDiffOn.sum (fun i _ => ?_)
  exact (hsum i).smul (contDiffOn_const (c := E7.e i))

/-- `ψ ↦ ι_Xψ` for a 4-form. -/
noncomputable def pcnEv (ψ : Alt 4) (X : E7) : Alt 3 := ψ.curryLeft X

/-- The pointwise operation `(w, v) ↦ ι_{v♯}Θ(w)` (the vector part of the integrand of `muGen`). -/
noncomputable def pcnE1 (w : Alt 3) (v : Alt 1) : Alt 3 := pcnEv (Theta w) (pcSharp w v)

theorem pcn_curryLeft_pullAlt4' (S : E7 ≃L[ℝ] E7) (ψ : Alt 4) (X : E7) :
    pcnEv (pullAlt (S : E7 →L[ℝ] E7) ψ) (S.symm X) = pullAlt (S : E7 →L[ℝ] E7) (pcnEv ψ X) :=
  pcn_curryLeft_pullAlt4 S ψ X

theorem pcn_E1_pullAlt {w : Alt 3} (hw : IsPositive w) (S : E7 ≃L[ℝ] E7) (v : Alt 1) :
    pcnE1 (pullAlt (S : E7 →L[ℝ] E7) w) (pullAlt (S : E7 →L[ℝ] E7) v) =
      pullAlt (S : E7 →L[ℝ] E7) (pcnE1 w v) := by
  unfold pcnE1
  rw [Theta_pullAlt hw S, pcn_pcSharp_pullAlt hw S v]
  exact pcn_curryLeft_pullAlt4' S (Theta w) (pcSharp w v)

noncomputable def pcnCurryL (i : Fin 7) : Alt 4 →L[ℝ] Alt 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ψ => ψ.curryLeft (E7.e i)
      map_add' := fun a b => by ext v; rfl
      map_smul' := fun c a => by ext v; rfl }

theorem pcnCurryL_apply (i : Fin 7) (ψ : Alt 4) : pcnCurryL i ψ = ψ.curryLeft (E7.e i) := rfl

theorem pcn_curry_sum (ψ : Alt 4) (X : E7) :
    pcnEv ψ X = ∑ i, E7.coord i X • pcnCurryL i ψ := by
  have h : pcnEv ψ (∑ i, E7.coord i X • E7.e i) = ∑ i, E7.coord i X • pcnCurryL i ψ := by
    rw [pcnEv, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, pcnCurryL_apply]
  have h0 : pcnEv ψ X = pcnEv ψ (∑ i, E7.coord i X • E7.e i) := by
    rw [← E7.eq_sum_e X]
  exact Eq.trans h0 h

theorem pcn_contDiff_curry : ContDiff ℝ ∞ (fun q : Alt 4 × E7 => pcnEv q.1 q.2) := by
  have : (fun q : Alt 4 × E7 => pcnEv q.1 q.2) =
      fun q => ∑ i, E7.coord i q.2 • pcnCurryL i q.1 := funext (fun q => pcn_curry_sum q.1 q.2)
  rw [this]
  refine ContDiff.sum (fun i _ => ?_)
  have h1 : ContDiff ℝ ∞ (fun q : Alt 4 × E7 => E7.coord i q.2) := (E7.coord i).contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q : Alt 4 × E7 => pcnCurryL i q.1) := (pcnCurryL i).contDiff.comp contDiff_fst
  exact h1.smul h2

theorem pcn_contDiffOn_E1 :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => pcnE1 q.1 q.2)
      ({w : Alt 3 | IsPositive w} ×ˢ univ) := by
  have hΘ : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => Theta q.1) ({w : Alt 3 | IsPositive w} ×ˢ univ) :=
    contDiffOn_Theta.comp contDiff_fst.contDiffOn (fun q hq => hq.1)
  have hp : ContDiffOn ℝ ∞ (fun q : Alt 3 × Alt 1 => (Theta q.1, pcSharp q.1 q.2)) ({w : Alt 3 | IsPositive w} ×ˢ univ) := hΘ.prodMk pcn_contDiffOn_pcSharp
  have hc := pcn_contDiff_curry.comp_contDiffOn hp
  refine hc.congr (fun q hq => ?_)
  simp only [Function.comp_apply, pcnE1]

theorem pcn_isSmoothForm_E1 (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v)
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => pcnE1 (atPoint (k := 3) φ x) (atPoint (k := 1) v x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 1 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact pcn_isSmoothForm_comp (fun w η => pcnE1 w η) _ hUo
    (pcn_contDiffOn_E1.mono (fun p hp => ⟨hp, trivial⟩)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => pcn_E1_pullAlt hp B p.2) φ v hφ hv hp

theorem pcn_pullAlt_zero (S : E7 →L[ℝ] E7) (a : Alt 0) : pullAlt S a = a := by
  ext v
  simp only [pullAlt_apply]
  congr 1
  exact Subsingleton.elim _ _

theorem pcn_isSmoothForm_E2 (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (f : TauCeti.RoughForm 𝓘₇ M ℝ 0)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ) (hf : TauCeti.IsSmoothForm 𝓘₇ 1 f)
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => (atPoint (k := 0) f x ![]) • atPoint (k := 3) φ x) := by
  have hUo : IsOpen {p : Alt 3 × Alt 0 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 0 => (p.2 ![]) • p.1) {p : Alt 3 × Alt 0 | IsPositive p.1} := by
    have h : ContDiff ℝ ∞ (fun a : Alt 0 => a ![]) :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => E7) ℝ ![]).comp
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ)).contDiff
    exact ((h.comp contDiff_snd).smul contDiff_fst).contDiffOn
  exact pcn_isSmoothForm_comp (fun w a => (a ![]) • w) _ hUo hG (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => by
      show (pullAlt (B : E7 →L[ℝ] E7) p.2 ![]) • pullAlt (B : E7 →L[ℝ] E7) p.1 =
        pullAlt (B : E7 →L[ℝ] E7) ((p.2 ![]) • p.1)
      rw [pcn_pullAlt_zero]; ext v; rfl) φ f hφ hf hp

theorem pcn_isSmoothForm_E (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (v : TauCeti.RoughForm 𝓘₇ M ℝ 1)
    (f : TauCeti.RoughForm 𝓘₇ M ℝ 0)
    (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ) (hv : TauCeti.IsSmoothForm 𝓘₇ 1 v)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 1 f) (hp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ 1 (ofPt fun x => pcnE1 (atPoint (k := 3) φ x) (atPoint (k := 1) v x) +
      (atPoint (k := 0) f x ![]) • atPoint (k := 3) φ x) :=
  TauCeti.IsSmoothForm.add (pcn_isSmoothForm_E1 φ v hφ hv hp) (pcn_isSmoothForm_E2 φ f hφ hf hp)

end forms

end Existence
end EinsteinSmallDiameter
