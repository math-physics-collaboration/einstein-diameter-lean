import EinsteinSmallDiameter.Existence.Operators
import EinsteinSmallDiameter.Existence.ThetaSmooth

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory Bundle

/-!
# Smoothness of `Θ(φ)`, `Q_φ(η)`, `T₁(φ)` as forms on a manifold (helper of `PackageFields`)

A pointwise operation on pairs of 3-forms that is natural under `GL(7)` gives a smooth form from smooth
forms (`isSmoothForm_comp_natural`, by the tangent trivialisation criterion of Tau Ceti); applied to
`Θ` and `thetaRem`.
-/

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- A pointwise family of `k`-forms as a rough form. -/
def ofPt {M : Type} [TopologicalSpace M] [ChartedSpace E7 M] {k : ℕ} (f : M → Alt k) :
    TauCeti.RoughForm 𝓘₇ M ℝ k := f

/-- Smoothness of a natural pointwise operation on pairs of forms. -/
theorem isSmoothForm_comp_natural {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M]
    (G : Alt 3 → Alt 3 → Alt 4) (U : Set (Alt 3 × Alt 3)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => G p.1 p.2) U)
    (hUB : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      (pullAlt (B : E7 →L[ℝ] E7) p.1, pullAlt (B : E7 →L[ℝ] E7) p.2) ∈ U)
    (hnat : ∀ p ∈ U, ∀ B : E7 ≃L[ℝ] E7,
      G (pullAlt (B : E7 →L[ℝ] E7) p.1) (pullAlt (B : E7 →L[ℝ] E7) p.2) =
        pullAlt (B : E7 →L[ℝ] E7) (G p.1 p.2))
    (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hp : ∀ x, (atPoint (k := 3) φ x, atPoint (k := 3) η x) ∈ U) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt fun x => G (atPoint (k := 3) φ x) (atPoint (k := 3) η x)) := by
  rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x v
  set e := trivializationAt E7 (TangentSpace 𝓘₇) x with he
  have hbase : e.baseSet ∈ 𝓝 x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)
  have hφ' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hφ) x
  have hη' := (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.1 hη) x
  set rφ : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (φ y) with hrφ
  set rη : M → Alt 3 := fun y => pullAlt (e.symmL ℝ y : E7 →L[ℝ] E7) (η y) with hrη
  have hrφs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rφ x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hφ' w
  have hrηs : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3) ∞ rη x := by
    rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply]
    intro w; exact hη' w
  have hpair : ContMDiffAt 𝓘₇ 𝓘(ℝ, Alt 3 × Alt 3) ∞ (fun y => (rφ y, rη y)) x :=
    hrφs.prodMk_space hrηs
  let Bf : ∀ y, y ∈ e.baseSet → (E7 ≃L[ℝ] E7) := fun y hy => (e.continuousLinearEquivAt ℝ y hy).symm
  have hBf : ∀ y (hy : y ∈ e.baseSet), ((Bf y hy : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) =
      e.symmL ℝ y := fun y hy => Trivialization.symm_continuousLinearEquivAt_eq' e hy
  have hmem : ∀ y (hy : y ∈ e.baseSet), (rφ y, rη y) ∈ U := fun y hy => by
    have := hUB _ (hp y) (Bf y hy)
    rw [hBf y hy] at this
    exact this
  have hGat : ContDiffAt ℝ ∞ (fun p : Alt 3 × Alt 3 => G p.1 p.2) (rφ x, rη x) :=
    hG.contDiffAt (hU.mem_nhds (hmem x (FiberBundle.mem_baseSet_trivializationAt E7 (TangentSpace 𝓘₇) x)))
  have hcomp := hGat.contMDiffAt.comp x hpair
  rw [TauCeti.contMDiffAt_continuousAlternatingMap_apply] at hcomp
  refine (hcomp v).congr_of_eventuallyEq ?_
  filter_upwards [hbase] with y hy
  have := hnat _ (hp y) (Bf y hy)
  rw [hBf y hy] at this
  simp only [Function.comp]
  exact (congrArg (fun a : Alt 4 => a v) this).symm


/-- Naturality of `DΘ`: `DΘ_{B^*w}(B^*η) = B^* DΘ_w(η)`. -/
theorem fderiv_Theta_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) (η : Alt 3) :
    fderiv ℝ Theta (pullAlt (B : E7 →L[ℝ] E7) w) (pullAlt (B : E7 →L[ℝ] E7) η) =
      pullAlt (B : E7 →L[ℝ] E7) (fderiv ℝ Theta w η) := by
  let P3 : Alt 3 →L[ℝ] Alt 3 := ContinuousAlternatingMap.compContinuousLinearMapCLM (B : E7 →L[ℝ] E7)
  let P4 : Alt 4 →L[ℝ] Alt 4 := ContinuousAlternatingMap.compContinuousLinearMapCLM (B : E7 →L[ℝ] E7)
  have hP3 : ∀ u, P3 u = pullAlt (B : E7 →L[ℝ] E7) u := fun u => rfl
  have hP4 : ∀ u, P4 u = pullAlt (B : E7 →L[ℝ] E7) u := fun u => rfl
  have hwB : IsPositive (P3 w) := by
    rw [hP3]
    obtain ⟨A, hA⟩ := hw
    subst hA
    exact ⟨B.trans A, by rw [← pullAlt_comp]; rfl⟩
  have hΘw : DifferentiableAt ℝ Theta w :=
    (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hw)).differentiableAt (by simp)
  have hΘwB : DifferentiableAt ℝ Theta (P3 w) :=
    (contDiffOn_Theta.contDiffAt (isOpen_setOf_isPositive.mem_nhds hwB)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun u => Theta (P3 u)) ((fderiv ℝ Theta (P3 w)).comp P3) w :=
    hΘwB.hasFDerivAt.comp w P3.hasFDerivAt
  have h2 : HasFDerivAt (fun u => P4 (Theta u)) (P4.comp (fderiv ℝ Theta w)) w :=
    P4.hasFDerivAt.comp w hΘw.hasFDerivAt
  have hev : (fun u => Theta (P3 u)) =ᶠ[𝓝 w] (fun u => P4 (Theta u)) := by
    filter_upwards [isOpen_setOf_isPositive.mem_nhds hw] with u hu
    rw [hP3, hP4]; exact Theta_pullAlt hu B
  have := (h1.congr_of_eventuallyEq hev.symm).unique h2
  have := congrArg (fun L : Alt 3 →L[ℝ] Alt 4 => L η) this
  simpa [hP3, hP4] using this

theorem pullAlt_add {k : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt B (a + b) = pullAlt B a + pullAlt B b := by
  ext v; rfl

theorem pullAlt_sub {k : ℕ} (B : E7 →L[ℝ] E7) (a b : Alt k) :
    pullAlt B (a - b) = pullAlt B a - pullAlt B b := by
  ext v; rfl

theorem isPositive_pullAlt {w : Alt 3} (hw : IsPositive w) (B : E7 ≃L[ℝ] E7) :
    IsPositive (pullAlt (B : E7 →L[ℝ] E7) w) := by
  obtain ⟨A, hA⟩ := hw
  subst hA
  exact ⟨B.trans A, by rw [← pullAlt_comp]; rfl⟩

/-- `Q_φ(η)` is smooth when `φ`, `η` are smooth and `φ + η` is positive. -/
theorem isSmoothForm_thetaRem {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M]
    (φ η : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) (hφp : ∀ x, IsPositive (atPoint (k := 3) φ x))
    (hp : ∀ x, IsPositive (atPoint (k := 3) φ x + atPoint (k := 3) η x)) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt fun x => thetaRem (atPoint (k := 3) φ x) (atPoint (k := 3) η x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} :=
    (isOpen_setOf_isPositive.preimage continuous_fst).inter
      (isOpen_setOf_isPositive.preimage (continuous_fst.add continuous_snd))
  refine isSmoothForm_comp_natural thetaRem _ hUo ?_ ?_ ?_ φ η hφ hη (fun x => ⟨hφp x, hp x⟩)
  · have hΘ : ContDiffOn ℝ ∞ Theta {w : Alt 3 | IsPositive w} := contDiffOn_Theta
    have h1 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => Theta (p.1 + p.2)) {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} :=
      hΘ.comp (contDiff_fst.add contDiff_snd).contDiffOn (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1 ∧ IsPositive (p.1 + p.2)) => hp.2)
    have h2 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => Theta p.1) {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} :=
      hΘ.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)})) (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1 ∧ IsPositive (p.1 + p.2)) => hp.1)
    have h3 : ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt 3 => fderiv ℝ Theta p.1 p.2) {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)} := by
      have hd := hΘ.fderiv_of_isOpen isOpen_setOf_isPositive (m := ∞) (by simp)
      exact (hd.comp (contDiff_fst.contDiffOn (s := {p : Alt 3 × Alt 3 | IsPositive p.1 ∧ IsPositive (p.1 + p.2)})) (fun ⦃p : Alt 3 × Alt 3⦄ (hp : IsPositive p.1 ∧ IsPositive (p.1 + p.2)) => hp.1)).clm_apply contDiff_snd.contDiffOn
    exact (h1.sub h2).sub h3
  · intro p hp B
    refine ⟨isPositive_pullAlt hp.1 B, ?_⟩
    simpa [← pullAlt_add] using isPositive_pullAlt hp.2 B
  · intro p hp B
    simp only [thetaRem]
    rw [← pullAlt_add, Theta_pullAlt hp.2 B, Theta_pullAlt hp.1 B, fderiv_Theta_pullAlt hp.1 B,
      pullAlt_sub, pullAlt_sub]

theorem isSmoothForm_Theta {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]
    [IsManifold 𝓘₇ ∞ M] [T2Space M]
    (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (hφ : TauCeti.IsSmoothForm 𝓘₇ ∞ φ)
    (hφp : ∀ x, IsPositive (atPoint (k := 3) φ x)) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (ofPt fun x => Theta (atPoint (k := 3) φ x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  refine isSmoothForm_comp_natural (fun w _ => Theta w) _ hUo ?_ ?_ ?_ φ φ hφ hφ (fun x => hφp x)
  · exact (contDiffOn_Theta.comp contDiff_fst.contDiffOn (fun p hp => hp))
  · intro p hp B; exact isPositive_pullAlt hp B
  · intro p hp B; exact Theta_pullAlt hp B

/-- `T₁(φ)` is smooth. -/
theorem isSmoothForm_T₁ (D : G2Datum) : TauCeti.IsSmoothForm 𝓘₇ ∞ D.T₁ := by
  have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.φ) :=
    TauCeti.isSmoothForm_mextDeriv D.smooth (by simp)
  have h2 := isSmoothForm_Theta D.φ D.smooth D.positive
  have h3 := h1.add (h2.smul (-D.τ₀))
  convert h3 using 1
  funext x
  have key : ∀ (a b : Alt 4) (t : ℝ), a - t • b = a + (-t) • b := by intros; module
  exact key (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (Theta (atPoint (k := 3) D.φ x)) D.τ₀

end Existence
end EinsteinSmallDiameter
