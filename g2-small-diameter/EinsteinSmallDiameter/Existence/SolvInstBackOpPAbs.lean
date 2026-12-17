import EinsteinSmallDiameter.Existence.SolvInstBackOpAbs
import EinsteinSmallDiameter.Existence.SolvInstSymbSqSum

/-!
# Backward operators: the pair system on a direct-sum domain (abstract)

`pairSumJ`: pairing `J` and inverse `Ji` on an abstract direct sum from those of the summands.
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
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
  {F₄ : Type*} [NormedAddCommGroup F₄] [NormedSpace ℝ F₄] [FiniteDimensional ℝ F₄]
  {V₄ : M → Type*} [TopologicalSpace (TotalSpace F₄ V₄)]
  [∀ x, AddCommGroup (V₄ x)] [∀ x, Module ℝ (V₄ x)] [∀ x, TopologicalSpace (V₄ x)]
  [∀ x, IsTopologicalAddGroup (V₄ x)] [∀ x, ContinuousSMul ℝ (V₄ x)]
  [FiberBundle F₄ V₄] [VectorBundle ℝ F₄ V₄] [ContMDiffVectorBundle ∞ F₄ V₄ 𝓘(ℝ, CoordinateSpace n)]
  {F₅ : Type*} [NormedAddCommGroup F₅] [NormedSpace ℝ F₅] [FiniteDimensional ℝ F₅]
  {V₅ : M → Type*} [TopologicalSpace (TotalSpace F₅ V₅)]
  [∀ x, AddCommGroup (V₅ x)] [∀ x, Module ℝ (V₅ x)] [∀ x, TopologicalSpace (V₅ x)]
  [∀ x, IsTopologicalAddGroup (V₅ x)] [∀ x, ContinuousSMul ℝ (V₅ x)]
  [FiberBundle F₅ V₅] [VectorBundle ℝ F₅ V₅] [ContMDiffVectorBundle ∞ F₅ V₅ 𝓘(ℝ, CoordinateSpace n)]

/-- Pairing and inverse on an abstract direct sum. -/
theorem pairSumJ
    {pA : (x : M) → V₃ x →L[ℝ] V₁ x} {pB : (x : M) → V₃ x →L[ℝ] V₂ x}
    {iA : (x : M) → V₁ x →L[ℝ] V₃ x} {iB : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hpA : SmoothHom n F₃ F₁ pA) (hpB : SmoothHom n F₃ F₂ pB)
    (hiA : SmoothHom n F₁ F₃ iA) (hiB : SmoothHom n F₂ F₃ iB)
    (hpiA : ∀ x v, pA x (iA x v) = v) (hpiB : ∀ x v, pB x (iB x v) = v)
    (hpiAB : ∀ x v, pA x (iB x v) = 0) (hpiBA : ∀ x v, pB x (iA x v) = 0)
    (hid : ∀ x v, iA x (pA x v) + iB x (pB x v) = v)
    {JA : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    {JB : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    {JiA : (x : M) → (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₁ x}
    {JiB : (x : M) → (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₂ x}
    (hJA : SmoothHom n F₁ (F₁ →L[ℝ] ℝ) JA) (hJB : SmoothHom n F₂ (F₂ →L[ℝ] ℝ) JB)
    (hJiA : SmoothHom n (F₁ →L[ℝ] ℝ) F₁ JiA) (hJiB : SmoothHom n (F₂ →L[ℝ] ℝ) F₂ JiB)
    (hJA' : ∀ x χ, JA x (JiA x χ) = χ) (hJB' : ∀ x χ, JB x (JiB x χ) = χ) :
    ∃ (J : (x : M) → V₃ x →L[ℝ] (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
      (Ji : (x : M) → (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₃ x),
      SmoothHom n F₃ (F₃ →L[ℝ] ℝ) J ∧ SmoothHom n (F₃ →L[ℝ] ℝ) F₃ Ji ∧
      ∀ x χ, J x (Ji x χ) = χ := by
  let J : (x : M) → V₃ x →L[ℝ] (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) :=
    fun x => (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (pA x)).comp
        ((JA x).comp (pA x)) +
      (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (pB x)).comp
        ((JB x).comp (pB x))
  let Ji : (x : M) → (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₃ x :=
    fun x => (iA x).comp ((JiA x).comp
        (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (iA x))) +
      (iB x).comp ((JiB x).comp
        (ContinuousLinearMap.precomp (DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (iB x)))
  refine ⟨J, Ji, ?_, ?_, ?_⟩
  · refine smoothHom_of_forall _ fun u hu => ?_
    have h1 := hJA.apply_mem (hpA.apply_mem hu)
    have h2 := hJB.apply_mem (hpB.apply_mem hu)
    exact ContMDiff.add_section (hpA.contMDiff_precomp ⟨_, h1⟩) (hpB.contMDiff_precomp ⟨_, h2⟩)
  · refine smoothHom_of_forall _ fun u hu => ?_
    have h1 := hiA.apply_mem (hJiA.apply_mem (hiA.contMDiff_precomp ⟨u, hu⟩))
    have h2 := hiB.apply_mem (hJiB.apply_mem (hiB.contMDiff_precomp ⟨u, hu⟩))
    exact ContMDiff.add_section h1 h2
  · intro x χ
    have hpa : pA x (iA x (JiA x (χ.comp (iA x))) + iB x (JiB x (χ.comp (iB x)))) =
        JiA x (χ.comp (iA x)) := by rw [map_add, hpiA, hpiAB, add_zero]
    have hpb : pB x (iA x (JiA x (χ.comp (iA x))) + iB x (JiB x (χ.comp (iB x)))) =
        JiB x (χ.comp (iB x)) := by rw [map_add, hpiBA, hpiB, zero_add]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [J, Ji, _root_.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precomp_apply, hpa, hpb, hJA', hJB']
    rw [← map_add, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply]
    exact congrArg χ (hid x v)

/-- Composition of smooth bundle maps (generic). -/
theorem pairAbs_comp {A : (x : M) → V₁ x →L[ℝ] V₂ x} {B : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hA : SmoothHom n F₁ F₂ A) (hB : SmoothHom n F₂ F₃ B) :
    SmoothHom n F₁ F₃ (fun x => (B x).comp (A x)) :=
  smoothHom_of_forall _ fun u hu => hB.apply_mem (hA.apply_mem hu)

/-- `localOperatorDualCLM (ptDual hC ∘ P) = localOperatorDualCLM P ∘ pushD hC`. -/
theorem pairAbs_dual_ptDual {C : (x : M) → V₁ x →L[ℝ] V₃ x} (hC : SmoothHom n F₁ F₃ C)
    {P : TSec n F₂ V₂ →ₗ[ℝ] TSec n F₃ V₃}
    (hP : ∀ (s : TSec n F₂ V₂) (x : M), (∀ᶠ y in nhds x, s y = 0) → P s x = 0)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) :
    localOperatorDualCLM (ptDual hC ∘ₗ P)
      (apply_eq_zero_of_local_comp (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq
        (ptDual_mem hC)) hP) T =
      localOperatorDualCLM P hP (SolvSymbSq.pushD hC T) := by
  have h := localOperatorDualCLM_comp (G := ℝ) (P := P) (Q := ptDual hC)
    (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hC)) hP
  rw [h]
  rfl

/-- Pushing forward along a zero bundle map gives `0`. -/
theorem pairAbs_pushD_zero {C : (x : M) → V₁ x →L[ℝ] V₂ x} (hC : SmoothHom n F₁ F₂ C)
    (h0 : ∀ x v, C x v = 0)
    (T : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) :
    SolvSymbSq.pushD hC T = 0 := by
  have e := SolvSymbSq.pushD_add hC hC hC (fun x v => by rw [h0 x v, add_zero]) T
  exact left_eq_add.1 e

/-- Projection after injection of the direct sum. -/
theorem pairAbs_proj_inj
    {pA : (x : M) → V₃ x →L[ℝ] V₁ x} {pB : (x : M) → V₃ x →L[ℝ] V₂ x}
    {iA : (x : M) → V₁ x →L[ℝ] V₃ x} {iB : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hpA : SmoothHom n F₃ F₁ pA) (hpB : SmoothHom n F₃ F₂ pB)
    (hiA : SmoothHom n F₁ F₃ iA) (hiB : SmoothHom n F₂ F₃ iB)
    (hpiA : ∀ x v, pA x (iA x v) = v)
    (hpiAB : ∀ x v, pA x (iB x v) = 0)
    (TA : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ)
    (TB : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₂ →L[ℝ] ℝ)
      (fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ) :
    SolvSymbSq.pushD hpA (SolvSymbSq.pushD hiA TA + SolvSymbSq.pushD hiB TB) = TA := by
  rw [map_add, SolvSymbSq.pushD_comp hiA hpA (pairAbs_comp hiA hpA) (fun _ _ => rfl) TA,
    SolvSymbSq.pushD_comp hiB hpA (pairAbs_comp hiB hpA) (fun _ _ => rfl) TB]
  rw [pairAbs_pushD_zero (pairAbs_comp hiB hpA) (fun x v => by simpa using hpiAB x v) TB, add_zero]
  exact SolvSymbSq.pushD_id (pairAbs_comp hiA hpA) (fun x v => by simpa using hpiA x v) TA

set_option maxHeartbeats 800000 in
/-- **`backSqPair_abs`.** Pair of unknowns on `V₁`, `V₂`; system `(EA TA + EB TB, EC TA)`.
If the stacked symbol `(a, b) ↦ (σA a + σB b, σC a)` is injective and the two outputs are `Hᵗ` near `x`,
then `TA` and `TB` are `H^{t+1}` near `x`. -/
theorem backSqPair_abs (hn : 0 < n)
    [∀ x, FiniteDimensional ℝ (V₃ x)] [∀ x, T2Space (V₃ x)]
    {pA : (x : M) → V₃ x →L[ℝ] V₁ x} {pB : (x : M) → V₃ x →L[ℝ] V₂ x}
    {iA : (x : M) → V₁ x →L[ℝ] V₃ x} {iB : (x : M) → V₂ x →L[ℝ] V₃ x}
    (hpA : SmoothHom n F₃ F₁ pA) (hpB : SmoothHom n F₃ F₂ pB)
    (hiA : SmoothHom n F₁ F₃ iA) (hiB : SmoothHom n F₂ F₃ iB)
    (hpiA : ∀ x v, pA x (iA x v) = v) (hpiB : ∀ x v, pB x (iB x v) = v)
    (hpiAB : ∀ x v, pA x (iB x v) = 0) (hpiBA : ∀ x v, pB x (iA x v) = 0)
    (hid : ∀ x v, iA x (pA x v) + iB x (pB x v) = v)
    {OpA : ((x : M) → V₁ x) → ((x : M) → V₄ x)} {OpB : ((x : M) → V₂ x) → ((x : M) → V₄ x)}
    {OpC : ((x : M) → V₁ x) → ((x : M) → V₅ x)}
    (EA : ExplT n F₁ F₄ OpA) (EB : ExplT n F₂ F₄ OpB) (EC : ExplT n F₁ F₅ OpC)
    (QA : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₄, V₄⟯)
    (QB : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₄, V₄⟯)
    (QC : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₅, V₅⟯)
    (hQA : QA ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₄, V₄⟯ 1)
    (hQB : QB ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₄, V₄⟯ 1)
    (hQC : QC ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₅, V₅⟯ 1)
    (hsA : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨QA, hQA⟩ ξ = EA.symb x ξ)
    (hsB : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨QB, hQB⟩ ξ = EB.symb x ξ)
    (hsC : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨QC, hQC⟩ ξ = EC.symb x ξ)
    (J₄ : (x : M) → V₄ x →L[ℝ] (V₄ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (J₅ : (x : M) → V₅ x →L[ℝ] (V₅ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hJ₄ : SmoothHom n F₄ (F₄ →L[ℝ] ℝ) J₄) (hJ₅ : SmoothHom n F₅ (F₅ →L[ℝ] ℝ) J₅)
    {JA : (x : M) → V₁ x →L[ℝ] (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    {JB : (x : M) → V₂ x →L[ℝ] (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x)}
    {JiA : (x : M) → (V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₁ x}
    {JiB : (x : M) → (V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L[ℝ] V₂ x}
    (hJA : SmoothHom n F₁ (F₁ →L[ℝ] ℝ) JA) (hJB : SmoothHom n F₂ (F₂ →L[ℝ] ℝ) JB)
    (hJiA : SmoothHom n (F₁ →L[ℝ] ℝ) F₁ JiA) (hJiB : SmoothHom n (F₂ →L[ℝ] ℝ) F₂ JiB)
    (hJA' : ∀ x χ, JA x (JiA x χ) = χ) (hJB' : ∀ x χ, JB x (JiB x χ) = χ)
    (ρ : (x : M) → DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) (hρ : ∀ x, ρ x ≠ 0)
    (hp₄ : ∀ x a, ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → a = 0) ∧ J₄ x a a = m • ρ x)
    (hp₅ : ∀ x a, ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → a = 0) ∧ J₅ x a a = m • ρ x)
    (hfd : ∀ x, FiniteDimensional ℝ (V₃ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x))
    (hinj : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (a : V₁ x) (b : V₂ x), EA.symb x ξ a + EB.symb x ξ b = 0 → EC.symb x ξ a = 0 →
        a = 0 ∧ b = 0)
    {TA : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₁ →L[ℝ] ℝ)
      (fun x ↦ V₁ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ}
    {TB : BundleTest 𝓘(ℝ, CoordinateSpace n) (F₂ →L[ℝ] ℝ)
      (fun x ↦ V₂ x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace n) M x) →L_c[ℝ] ℝ}
    {x : M} {t : ℝ}
    (k₁ : IsLocallySobolevAt t (localOperatorDualCLM EA.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq EA.mem) TA +
      localOperatorDualCLM EB.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq EB.mem) TB) x)
    (k₂ : IsLocallySobolevAt t (localOperatorDualCLM EC.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq EC.mem) TA) x) :
    IsLocallySobolevAt (t + 1) TA x ∧ IsLocallySobolevAt (t + 1) TB x := by
  obtain ⟨J, Ji, hJs, hJis, hJi⟩ := pairSumJ hpA hpB hiA hiB hpiA hpiB hpiAB hpiBA hid hJA hJB
    hJiA hJiB hJA' hJB'
  let E₁ := (EA.compPt hpA).add (EB.compPt hpB)
  let E₂ := EC.compPt hpA
  have hI4 : SmoothHom n F₄ F₄ (fun x => ContinuousLinearMap.id ℝ (V₄ x)) :=
    smoothHom_of_forall _ fun u hu => hu
  have hI5 : SmoothHom n F₅ F₅ (fun x => ContinuousLinearMap.id ℝ (V₅ x)) :=
    smoothHom_of_forall _ fun u hu => hu
  let Q₁ := ptSec hI4 ∘ₗ QA ∘ₗ ptSec hpA + ptSec hI4 ∘ₗ QB ∘ₗ ptSec hpB
  let Q₂ := ptSec hI5 ∘ₗ QC ∘ₗ ptSec hpA
  have hQ₁ : Q₁ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃, V₃⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₄, V₄⟯ 1 :=
    add_mem (comp_mem_differentialOperators (ptSec_mem hI4)
      (comp_mem_differentialOperators hQA (ptSec_mem hpA)))
      (comp_mem_differentialOperators (ptSec_mem hI4)
        (comp_mem_differentialOperators hQB (ptSec_mem hpB)))
  have hQ₂ : Q₂ ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃, V₃⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₅, V₅⟯ 1 :=
    comp_mem_differentialOperators (ptSec_mem hI5)
      (comp_mem_differentialOperators hQC (ptSec_mem hpA))
  have hs₁ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨Q₁, hQ₁⟩ ξ = E₁.symb x ξ := by
    intro x ξ
    have hqa := comp_mem_differentialOperators (ptSec_mem hI4)
      (comp_mem_differentialOperators hQA (ptSec_mem hpA))
    have hqb := comp_mem_differentialOperators (ptSec_mem hI4)
      (comp_mem_differentialOperators hQB (ptSec_mem hpB))
    have e : (⟨Q₁, hQ₁⟩ : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃, V₃⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₄, V₄⟯ 1) =
        ⟨ptSec hI4 ∘ₗ QA ∘ₗ ptSec hpA, hqa⟩ + ⟨ptSec hI4 ∘ₗ QB ∘ₗ ptSec hpB, hqb⟩ := rfl
    rw [e, sectionPrincipalSymbol_add,
      symbol_ptSec_conj (n := n) hQA hpA hI4 hqa x ξ, symbol_ptSec_conj (n := n) hQB hpB hI4 hqb x ξ,
      hsA x ξ, hsB x ξ]
    rfl
  have hs₂ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ),
      sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨Q₂, hQ₂⟩ ξ = E₂.symb x ξ := by
    intro x ξ
    rw [symbol_ptSec_conj (n := n) hQC hpA hI5 hQ₂ x ξ, hsC x ξ]
    rfl
  have hTA : SolvSymbSq.pushD hpA (SolvSymbSq.pushD hiA TA + SolvSymbSq.pushD hiB TB) = TA :=
    pairAbs_proj_inj hpA hpB hiA hiB hpiA hpiAB TA TB
  have hTB : SolvSymbSq.pushD hpB (SolvSymbSq.pushD hiA TA + SolvSymbSq.pushD hiB TB) = TB := by
    rw [add_comm]
    exact pairAbs_proj_inj hpB hpA hiB hiA hpiB hpiBA TB TA
  generalize SolvSymbSq.pushD hiA TA + SolvSymbSq.pushD hiB TB = T at hTA hTB
  have lA := fun (s : TSec n F₄ V₄) (x : M) (h : ∀ᶠ y in nhds x, s y = 0) =>
    differentialOperators_section_apply_eq_zero_of_eventuallyEq EA.mem h
  have lB := fun (s : TSec n F₄ V₄) (x : M) (h : ∀ᶠ y in nhds x, s y = 0) =>
    differentialOperators_section_apply_eq_zero_of_eventuallyEq EB.mem h
  have lC := fun (s : TSec n F₅ V₅) (x : M) (h : ∀ᶠ y in nhds x, s y = 0) =>
    differentialOperators_section_apply_eq_zero_of_eventuallyEq EC.mem h
  have lpA := fun (s : TSec n F₁ V₁) (x : M) (h : ∀ᶠ y in nhds x, s y = 0) =>
    differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hpA) h
  have lpB := fun (s : TSec n F₂ V₂) (x : M) (h : ∀ᶠ y in nhds x, s y = 0) =>
    differentialOperators_section_apply_eq_zero_of_eventuallyEq (ptDual_mem hpB) h
  have hP1 : localOperatorDualCLM E₁.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem) T =
      localOperatorDualCLM EA.P (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq EA.mem) TA +
      localOperatorDualCLM EB.P (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq EB.mem) TB := by
    have h := localOperatorDualCLM_add (G := ℝ) (P := ptDual hpA ∘ₗ EA.P) (P' := ptDual hpB ∘ₗ EB.P)
      (apply_eq_zero_of_local_comp lpA lA) (apply_eq_zero_of_local_comp lpB lB)
    refine (congrArg (fun L => L T) h).trans ?_
    rw [ContinuousLinearMap.add_apply, pairAbs_dual_ptDual hpA lA, pairAbs_dual_ptDual hpB lB, hTA, hTB]
  have hP2 : localOperatorDualCLM E₂.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₂.mem) T =
      localOperatorDualCLM EC.P (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq EC.mem) TA := by
    refine (pairAbs_dual_ptDual hpA lC T).trans ?_
    rw [hTA]
  have k₁' : IsLocallySobolevAt t (localOperatorDualCLM E₁.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₁.mem) T) x := by
    rw [hP1]; exact k₁
  have k₂' : IsLocallySobolevAt t (localOperatorDualCLM E₂.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E₂.mem) T) x := by
    rw [hP2]; exact k₂
  have key := backSq3_abs (n := n) hn E₁ E₂ E₂ Q₁ Q₂ Q₂ hQ₁ hQ₂ hQ₂ hs₁ hs₂ hs₂ J₄ J₅ J₅ hJ₄ hJ₅ hJ₅
    J Ji hJis hJi ρ hρ hp₄ hp₅ hp₅ hfd (fun x ξ hξ u h1 h2 _ => ?_) k₁' k₂' k₂'
  · exact ⟨hTA ▸ SolvSymbSq.isLocallySobolevAt_pushD hpA key,
      hTB ▸ SolvSymbSq.isLocallySobolevAt_pushD hpB key⟩
  · have h1' : EA.symb x ξ (pA x u) + EB.symb x ξ (pB x u) = 0 := h1
    have h2' : EC.symb x ξ (pA x u) = 0 := h2
    obtain ⟨ha, hb⟩ := hinj x ξ hξ _ _ h1' h2'
    rw [← hid x u, ha, hb, map_zero, map_zero, add_zero]

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
