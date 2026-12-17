import TauCeti.Analysis.Calculus.CoordinateDeriv
import TauCeti.Geometry.Manifold.DifferentialOperator.WaveFrontSet
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.BesselPotential
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic

/-!
# Operators on Sobolev spaces: the generic layer

**Idea.** A linear operator `Op` on smooth sections extends to every Sobolev scale as soon as it
has a *weak form*: a continuous linear map `L` on distributional sections with
* `L (ofSection w) = ofSection (Op w)` for smooth `w` (it extends `Op`),
* `(L T) ψ = T φ` for a test `φ` depending only on `ψ` (`WeakCont`: `L` is a transpose),
* `L` costs at most `r` derivatives of local Sobolev regularity (`SobShift r`).
Then `L` maps `Hˢ` into `H^{s-r}`, and the **closed graph theorem** (both Sobolev spaces inject
continuously into distributions, `continuous_toDistribution_apply`) makes this map bounded:
`IsWeakOp.exists_clm`. No norm estimate is ever proved by hand; this is exactly how Tau Ceti proves
`SquareChartPartition.sobolevSpaceCongr`.

Weak forms compose, add and scale (`IsWeakOp.comp`, `.add`, `.smul`, `.mono`, `.congr`), so
it suffices to give them for two kinds of building blocks:
* transposes of Grothendieck differential operators on the test bundles
  (`IsWeakOp.of_differentialOperator`, from Tau Ceti's
  `TauCeti.BundleTest.IsLocallySobolevAt.localOperatorDualCLM`);
* pointwise smooth bundle maps `A x : V₁ x →L V₂ x` (`isWeakOp_pt`): the transpose on tests is
  precomposition `ψ ↦ ψ ∘ A`, a differential operator of order `0`.
The exterior derivative is handled in `SolvInstOpsAux2.lean` (Stokes).

Everything here is generic: any smooth vector bundles over a manifold modelled on `ℝⁿ`.
Names live in the namespace `SolvOpsAux`.
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

open TauCeti TauCeti.BundleTest


variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {V₁ : M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
  [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace n)]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {V₂ : M → Type*} [TopologicalSpace (TotalSpace F₂ V₂)]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
  [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
  [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace n)]
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃] [FiniteDimensional ℝ F₃]
  {V₃ : M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
  [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
  [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
  [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃] [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, CoordinateSpace n)]

/-- `L` is a transpose: each `(L T) ψ` is `T` evaluated at a test depending only on `ψ`. -/
def WeakCont (L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₁ V₁ →L[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₂ V₂) : Prop :=
  ∀ ψ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F₂ V₂,
    ∃ φ : DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F₁ V₁, ∀ T, L T ψ = T φ

/-- `L` costs at most `r` derivatives of local Sobolev regularity, at every point. -/
def SobShift (r : ℝ) (L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₁ V₁ →L[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₂ V₂) : Prop :=
  ∀ (s : ℝ) (T : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₁ V₁), (∀ x, IsLocallySobolevAt (s + r) T x) →
    ∀ x, IsLocallySobolevAt s (L T) x

variable (n F₁ F₂) in
/-- **Weak form of an operator on sections.** `Op` maps the sections of `S₁` to sections of `S₂`
and has a weak form `L` of order `≤ r` (see the module docstring). -/
def IsWeakOp (S₁ : Set ((x : M) → V₁ x)) (S₂ : Set ((x : M) → V₂ x)) (r : ℝ)
    (Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)) : Prop :=
  ∃ L : BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₁ V₁ →L[ℝ] BundleDistribution 𝓘(ℝ, CoordinateSpace n) M F₂ V₂, WeakCont L ∧ SobShift r L ∧
    ∀ w ∈ S₁, Op w ∈ S₂ ∧ BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₂ (Op w) = L (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w)

/-! ### Algebra of weak forms -/

/-- **Lemma.** Composition. Proof: `L' ∘L L`; `WeakCont` composes (take the test of the
test); `SobShift`: `s + (r + r') = (s + r') + r` (`add_assoc`, `add_comm`); representation by
chaining the two identities. -/
theorem IsWeakOp.comp {S₁ : Set ((x : M) → V₁ x)} {S₂ : Set ((x : M) → V₂ x)}
    {S₃ : Set ((x : M) → V₃ x)} {r r' : ℝ} {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)}
    {Op' : ((x : M) → V₂ x) → ((x : M) → V₃ x)}
    (h : IsWeakOp n F₁ F₂ S₁ S₂ r Op) (h' : IsWeakOp n F₂ F₃ S₂ S₃ r' Op') :
    IsWeakOp n F₁ F₃ S₁ S₃ (r + r') (Op' ∘ Op) := by
  obtain ⟨L, hW, hS, hr⟩ := h
  obtain ⟨L', hW', hS', hr'⟩ := h'
  refine ⟨L'.comp L, ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨φ', h1⟩ := hW' ψ
    obtain ⟨φ, h2⟩ := hW φ'
    exact ⟨φ, fun T => by simp only [ContinuousLinearMap.comp_apply]; rw [h1, h2]⟩
  · intro s T hT x
    have h1 : ∀ x, IsLocallySobolevAt (s + r') (L T) x := fun x =>
      hS (s + r') T (fun y => by simpa [add_assoc, add_comm r r'] using hT y) x
    exact hS' s (L T) h1 x
  · intro w hw
    obtain ⟨h1, h2⟩ := hr w hw
    obtain ⟨h3, h4⟩ := hr' _ h1
    exact ⟨h3, by simp only [Function.comp_apply, ContinuousLinearMap.comp_apply]; rw [h4, h2]⟩

/-- **Lemma.** Monotonicity in the order (`TauCeti.BundleTest.IsLocallySobolevAt.mono`). -/
theorem IsWeakOp.mono {S₁ : Set ((x : M) → V₁ x)} {S₂ : Set ((x : M) → V₂ x)} {r r' : ℝ}
    {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)} (h : IsWeakOp n F₁ F₂ S₁ S₂ r Op) (hr : r ≤ r') :
    IsWeakOp n F₁ F₂ S₁ S₂ r' Op := by
  obtain ⟨L, hW, hS, hrep⟩ := h
  exact ⟨L, hW, fun s T hT x => hS s T (fun y => (hT y).mono (by linarith)) x, hrep⟩

/-- **Lemma.** Operators agreeing on `S₁` have the same weak forms. -/
theorem IsWeakOp.congr {S₁ : Set ((x : M) → V₁ x)} {S₂ : Set ((x : M) → V₂ x)} {r : ℝ}
    {Op Op' : ((x : M) → V₁ x) → ((x : M) → V₂ x)} (h : IsWeakOp n F₁ F₂ S₁ S₂ r Op)
    (he : ∀ w ∈ S₁, Op w = Op' w) : IsWeakOp n F₁ F₂ S₁ S₂ r Op' := by
  obtain ⟨L, hW, hS, hrep⟩ := h
  exact ⟨L, hW, hS, fun w hw => by rw [← he w hw]; exact hrep w hw⟩

/-- **Lemma.** Sums. Proof: `L + L'`; `WeakCont` needs `φ + φ'` (`map_add` of `T`);
`SobShift` by `IsLocallySobolevAt.add`; representation by
`TauCeti.BundleDistribution.ofSection_add` (needs local integrability of the outputs, `hS₂`). -/
theorem IsWeakOp.add {S₁ : Set ((x : M) → V₁ x)} {S₂ : Set ((x : M) → V₂ x)} {r : ℝ}
    {Op Op' : ((x : M) → V₁ x) → ((x : M) → V₂ x)}
    (hS₂ : ∀ u ∈ S₂, LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace n) F₂ u)
    (hadd : ∀ u ∈ S₂, ∀ v ∈ S₂, (fun x => u x + v x) ∈ S₂)
    (h : IsWeakOp n F₁ F₂ S₁ S₂ r Op) (h' : IsWeakOp n F₁ F₂ S₁ S₂ r Op') :
    IsWeakOp n F₁ F₂ S₁ S₂ r (fun w x => Op w x + Op' w x) := by
  obtain ⟨L, hW, hS, hr⟩ := h
  obtain ⟨L', hW', hS', hr'⟩ := h'
  refine ⟨L + L', ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨φ, h1⟩ := hW ψ
    obtain ⟨φ', h2⟩ := hW' ψ
    exact ⟨φ + φ', fun T => by
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.add_apply, h1, h2, map_add]⟩
  · intro s T hT x
    exact (hS s T hT x).add (hS' s T hT x)
  · intro w hw
    obtain ⟨h1, h2⟩ := hr w hw
    obtain ⟨h3, h4⟩ := hr' w hw
    refine ⟨hadd _ h1 _ h3, ?_⟩
    rw [BundleDistribution.ofSection_add (hS₂ _ h1) (hS₂ _ h3), h2, h4]
    rfl

/-- **Lemma.** Constant multiples (`TauCeti.BundleDistribution.ofSection_smul`,
`IsLocallySobolevAt.smul`; `WeakCont` with the same test). -/
theorem IsWeakOp.smul {S₁ : Set ((x : M) → V₁ x)} {S₂ : Set ((x : M) → V₂ x)} {r : ℝ}
    {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)} (c : ℝ)
    (hsmul : ∀ u ∈ S₂, (fun x => c • u x) ∈ S₂)
    (h : IsWeakOp n F₁ F₂ S₁ S₂ r Op) : IsWeakOp n F₁ F₂ S₁ S₂ r (fun w x => c • Op w x) := by
  obtain ⟨L, hW, hS, hr⟩ := h
  refine ⟨c • L, ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨φ, h1⟩ := hW ψ
    exact ⟨c • φ, fun T => by
      simp only [ContinuousLinearMap.smul_apply, h1, map_smul]⟩
  · intro s T hT x
    exact (hS s T hT x).smul c
  · intro w hw
    obtain ⟨h1, h2⟩ := hr w hw
    refine ⟨hsmul _ h1, ?_⟩
    rw [BundleDistribution.ofSection_smul, h2]
    rfl

/-! ### Building block 1: transposes of differential operators -/

/-- **Lemma. Weak form from a transposed differential operator.** If `P` is a differential
operator of order `≤ m` from the test bundle of `V₂` to that of `V₁` and its transpose
`T ↦ T ∘ P` (`localOperatorDualCLM`) sends `ofSection w` to `ofSection (Op w)`, then `Op` has a
weak form of order `m`. Proof: `L = localOperatorDualCLM P _`; `WeakCont` by
`localOperatorDualCLM_apply` (`φ = localOperatorCLM P _ ψ`); `SobShift` by
`TauCeti.BundleTest.IsLocallySobolevAt.localOperatorDualCLM` applied at `s + m` (`s + m - m = s`). -/
theorem IsWeakOp.of_differentialOperator {S₁ : Set ((x : M) → V₁ x)}
    {S₂ : Set ((x : M) → V₂ x)} {m : ℕ} {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
        fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
        fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ m)
    (hrep : ∀ w ∈ S₁, Op w ∈ S₂ ∧ BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₂ (Op w) =
      localOperatorDualCLM P (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP)
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w)) :
    IsWeakOp n F₁ F₂ S₁ S₂ m Op := by
  refine ⟨localOperatorDualCLM P
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP), ?_, ?_, hrep⟩
  · intro ψ
    exact ⟨localOperatorCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) ψ,
      fun T => by simp⟩
  · intro s T hT x
    have h := (hT x).localOperatorDualCLM hP
    rwa [add_sub_cancel_right] at h

/-! ### Building block 2: pointwise smooth bundle maps -/

variable (n F₁ V₁) in
/-- Smooth sections of `V₁` (as a set). -/
def SmoothSec : Set ((x : M) → V₁ x) :=
  {u | ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, F₁)) ∞
    (fun x => TotalSpace.mk' F₁ x (u x))}

variable (n F₁ F₂) in
/-- A pointwise map `A x : V₁ x →L V₂ x` is a smooth bundle map when it is smooth as a section of
the hom bundle. By Tau Ceti's `TauCeti.contMDiff_hom_iff` this is equivalent to: `A` maps smooth
sections to smooth sections (`smoothHom_of_forall`). -/
def SmoothHom (A : (x : M) → V₁ x →L[ℝ] V₂ x) : Prop :=
  ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, F₁ →L[ℝ] F₂)) ∞
    (fun x => TotalSpace.mk' (F₁ →L[ℝ] F₂) x (A x))

/-- **Lemma. Smoothness of a bundle map from its action on smooth sections.** Proof:
`TauCeti.contMDiff_hom_iff` (Tau Ceti, `Geometry/Manifold/VectorBundle/Hom/Basic.lean`), `.2`. -/
theorem smoothHom_of_forall (A : (x : M) → V₁ x →L[ℝ] V₂ x)
    (hA : ∀ u ∈ SmoothSec n F₁ V₁, (fun x => A x (u x)) ∈ SmoothSec n F₂ V₂) : SmoothHom n F₁ F₂ A := by
  exact (TauCeti.Manifold.contMDiff_hom_iff A).2 hA

/-- **Lemma.** A smooth bundle map maps smooth sections to smooth sections
(`ContMDiff.clm_bundle_apply`, or `TauCeti.contMDiff_hom_iff`, `.1`). -/
theorem SmoothHom.apply_mem {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A)
    {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁) : (fun x => A x (u x)) ∈ SmoothSec n F₂ V₂ := by
  exact hA.clm_bundle_apply hu

/-- **Lemma. Precomposition preserves smooth test sections.** If `A` is a smooth bundle
map and `ψ` a smooth section of `V₂ →L |Λ|`, then `x ↦ ψ x ∘L A x` is a smooth section of
`V₁ →L |Λ|`. Proof: `ContMDiff.clm_bundle_comp` (Tau Ceti, `VectorBundle/Hom/Basic.lean`) with
`ψ.contMDiff` and `hA`; the instances of the hom bundles are those of `DualDensityTest`. -/
theorem SmoothHom.contMDiff_precomp {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A)
    (ψ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯) :
    ContMDiff 𝓘(ℝ, CoordinateSpace n) (𝓘(ℝ, CoordinateSpace n).prod 𝓘(ℝ, F₁ →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (F₁ →L[ℝ] ℝ)
        (E := fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) x
        ((ψ x).comp (A x))) := by
  exact ψ.contMDiff.clm_bundle_comp hA

/-- The transpose of a smooth bundle map on the test bundles: `ψ ↦ ψ ∘ A`. -/
noncomputable def ptDual {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
        fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ where
  toFun ψ := ⟨fun x => (ψ x).comp (A x), hA.contMDiff_precomp ψ⟩
  map_add' ψ ψ' := by ext x : 1; rfl
  map_smul' c ψ := by ext x : 1; rfl

@[simp]
theorem ptDual_apply {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A)
    (ψ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯) (x : M) :
    ptDual hA ψ x = (ψ x).comp (A x) := rfl

/-- **Lemma.** `ψ ↦ ψ ∘ A` is linear over the smooth functions, i.e. a differential operator
of order `0`. Proof: `TauCeti.mem_differentialOperators_zero_iff` (in
`RingTheory/Derivation/DifferentialOperator.lean`: `∀ a s, D (a • s) = a • D s`), then
`ContMDiffSection.ext` and `ContinuousLinearMap.smul_comp` pointwise. -/
theorem ptDual_mem {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    ptDual hA ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂ →L[ℝ] ℝ,
        fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁ →L[ℝ] ℝ,
        fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x⟯ 0 := by
  refine TauCeti.mem_differentialOperators_zero_iff.2 fun a w => ?_
  ext x : 1
  rfl

/-- **Lemma. Smooth sections are locally integrable** (Tau Ceti's
`TauCeti.LocallyIntegrableSection`: the readings `FirstJetBundle.localRep` in the preferred
charts and trivializations are locally integrable on `target ∩ symm ⁻¹' baseSet`). Proof: the
reading is continuous on that open set (smoothness of the section read in the trivialization:
`Trivialization.contMDiffOn_iff`/`contMDiffAt_section`, composed with `extChartAt.symm`), hence
`ContinuousOn.locallyIntegrableOn` (open set, measurable). TRUE for any continuous section. -/
theorem SmoothSec.locallyIntegrable {u : (x : M) → V₁ x} (hu : u ∈ SmoothSec n F₁ V₁) :
    LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace n) F₁ u := by
  intro α
  have hσ : Continuous (fun x => TotalSpace.mk' F₁ x (u x)) := hu.continuous
  have hsymm : ContinuousOn (extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm
      (extChartAt 𝓘(ℝ, CoordinateSpace n) α).target := continuousOn_extChartAt_symm α
  have hopen : IsOpen ((extChartAt 𝓘(ℝ, CoordinateSpace n) α).target ∩
      (extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm ⁻¹' (trivializationAt F₁ V₁ α).baseSet) :=
    hsymm.isOpen_inter_preimage (isOpen_extChartAt_target α) (trivializationAt F₁ V₁ α).open_baseSet
  refine ContinuousOn.locallyIntegrableOn ?_ hopen.measurableSet
  have h1 : ContinuousOn (fun z => (⟨(extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm z,
      u ((extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm z)⟩ : TotalSpace F₁ V₁))
      ((extChartAt 𝓘(ℝ, CoordinateSpace n) α).target ∩
      (extChartAt 𝓘(ℝ, CoordinateSpace n) α).symm ⁻¹' (trivializationAt F₁ V₁ α).baseSet) :=
    (hσ.comp_continuousOn hsymm).mono Set.inter_subset_left
  have h2 := ((trivializationAt F₁ V₁ α).continuousOn.comp h1 (fun z hz => (trivializationAt F₁ V₁ α).mem_source.2 hz.2))
  exact h2.snd

/-- **Lemma. The transpose of `ptDual` is the pointwise map on distributions of sections.**
For a locally integrable `w` with `A w` locally integrable,
`ofSection (A w) = localOperatorDualCLM (ptDual A) (ofSection w)`.
Proof: `ContinuousLinearMap.ext` on tests `ψ`; `localOperatorDualCLM_apply`,
`localOperatorCLM_apply` (the test `ψ` read as a smooth section through
`(ofCompactlySupported …).symm`), `TauCeti.BundleDistribution.ofSection_apply` on both sides;
the two densities `x ↦ ψ x (A x (w x))` and `x ↦ (ψ x ∘L A x) (w x)` agree pointwise (`rfl`). -/
theorem dist_pt {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) {w : (x : M) → V₁ x}
    (hw : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace n) F₁ w)
    (hAw : LocallyIntegrableSection 𝓘(ℝ, CoordinateSpace n) F₂ (fun x => A x (w x))) :
    BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₂ (fun x => A x (w x)) =
      localOperatorDualCLM (ptDual hA)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hA))
        (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w) := by
  ext ψ
  rw [localOperatorDualCLM_apply, BundleDistribution.ofSection_apply hAw ψ,
    BundleDistribution.ofSection_apply hw]
  congr 1

/-- **Pointwise smooth bundle maps have weak forms of order 0.** -/
theorem isWeakOp_pt {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    IsWeakOp n F₁ F₂ (SmoothSec n F₁ V₁) (SmoothSec n F₂ V₂) (0 : ℕ) (fun w x => A x (w x)) :=
  IsWeakOp.of_differentialOperator (ptDual_mem hA) fun _ hw =>
    ⟨hA.apply_mem hw, dist_pt hA (SmoothSec.locallyIntegrable hw)
      (SmoothSec.locallyIntegrable (hA.apply_mem hw))⟩

/-! ### Extension to the Sobolev spaces: closed graph -/

/-- **Lemma. Bounded extension.** Let `A₁`, `A₂` be square chart partitions of the test
bundles of `V₁`, `V₂`, let `Op` have a weak form of order `r` on `S₁`, and `s' + r ≤ s`. Then
there is a bounded operator `T : A₁.sobolevSpace s → A₂.sobolevSpace s'` with
`T (ofMemSobolev (ofSection w)) = ofMemSobolev (ofSection (Op w))` for `w ∈ S₁`.
Proof (mirror of `TauCeti.SquareChartPartition.sobolevSpaceCongr`):
1. for `u : A₁.sobolevSpace s`, `L (A₁.toDistribution s u)` is `H^{s'}` w.r.t. `A₂`:
   `memSobolev_iff_forall_isLocallySobolevAt` (both directions), `SobShift` at `s'`, then
   `IsLocallySobolevAt.mono` (`s' + r ≤ s`);
2. the linear map `u ↦ A₂.ofMemSobolev s' (…)` is continuous by
   `LinearMap.continuous_of_injective_comp_eq` with `g = fun v φ ↦ A₂.toDistribution s' v φ`
   (continuous: `continuous_pi (A₂.continuous_toDistribution_apply s')`, injective:
   `A₂.toDistribution_injective`) and `h = fun u ψ ↦ L (A₁.toDistribution s u) ψ`, continuous
   because `WeakCont` writes it as `A₁.toDistribution s u φ` (`A₁.continuous_toDistribution_apply`);
3. the identity on `S₁`: `toDistribution_injective`, `toDistribution_ofMemSobolev`, and the
   representation part of `IsWeakOp`. -/
theorem IsWeakOp.exists_clm {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A₁ : SquareChartPartition ι 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (A₂ : SquareChartPartition κ 𝓘(ℝ, CoordinateSpace n) (F₂ →L[ℝ] ℝ)
      (fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    {S₁ : Set ((x : M) → V₁ x)} {S₂ : Set ((x : M) → V₂ x)} {r : ℝ}
    {Op : ((x : M) → V₁ x) → ((x : M) → V₂ x)} (h : IsWeakOp n F₁ F₂ S₁ S₂ r Op)
    {s s' : ℝ} (hs : s' + r ≤ s) :
    ∃ T : A₁.sobolevSpace s →L[ℝ] A₂.sobolevSpace s', ∀ w ∈ S₁,
      ∀ (h₁ : A₁.MemSobolev s (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₁ w)) (h₂ : A₂.MemSobolev s' (BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace n) F₂ (Op w))),
        T (A₁.ofMemSobolev s h₁) = A₂.ofMemSobolev s' h₂ := by
  obtain ⟨L, hW, hS, hrep⟩ := h
  have hmem : ∀ u : A₁.sobolevSpace s, A₂.MemSobolev s' (L (A₁.toDistribution s u)) := fun u =>
    (A₂.memSobolev_iff_forall_isLocallySobolevAt).2 fun x =>
      hS s' _ (fun y => ((A₁.memSobolev_iff_forall_isLocallySobolevAt).1
        (A₁.memSobolev_toDistribution s u) y).mono (by linarith)) x
  have hd : ∀ u, A₂.toDistribution s' (A₂.ofMemSobolev s' (hmem u)) =
      L (A₁.toDistribution s u) := fun u => A₂.toDistribution_ofMemSobolev s' (hmem u)
  let f : A₁.sobolevSpace s →ₗ[ℝ] A₂.sobolevSpace s' :=
    { toFun := fun u => A₂.ofMemSobolev s' (hmem u)
      map_add' := fun u v => by
        apply A₂.toDistribution_injective s'
        rw [hd, map_add (A₂.toDistribution s'), hd, hd, map_add (A₁.toDistribution s), map_add L]
      map_smul' := fun c u => by
        apply A₂.toDistribution_injective s'
        rw [hd, map_smul (A₂.toDistribution s'), hd, map_smul (A₁.toDistribution s),
          map_smul L]
        rfl }
  have hf : Continuous f := by
    refine f.continuous_of_injective_comp_eq (X := DualDensityTest 𝓘(ℝ, CoordinateSpace n) M F₂ V₂ → ℝ)
      (f := fun u ψ => L (A₁.toDistribution s u) ψ) (g := fun v φ => A₂.toDistribution s' v φ)
      ?_ (continuous_pi (A₂.continuous_toDistribution_apply s'))
      (DFunLike.coe_injective.comp (A₂.toDistribution_injective s')) ?_
    · refine continuous_pi fun ψ => ?_
      obtain ⟨φ, hφ⟩ := hW ψ
      simp only [hφ]
      exact A₁.continuous_toDistribution_apply s φ
    · intro u
      exact congrArg DFunLike.coe (A₂.toDistribution_ofMemSobolev s' (hmem u))
  refine ⟨⟨f, hf⟩, fun w hw h₁ h₂ => ?_⟩
  show A₂.ofMemSobolev s' (hmem (A₁.ofMemSobolev s h₁)) = A₂.ofMemSobolev s' h₂
  apply A₂.toDistribution_injective s'
  rw [A₂.toDistribution_ofMemSobolev, A₂.toDistribution_ofMemSobolev,
    A₁.toDistribution_ofMemSobolev, (hrep w hw).2]

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
