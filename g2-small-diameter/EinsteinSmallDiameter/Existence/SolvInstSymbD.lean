import EinsteinSmallDiameter.Existence.SolvInstSymbG
import EinsteinSmallDiameter.Existence.SolvInstSymbW
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bD
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bTh
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bInv
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bPt
import TauCeti.Geometry.Manifold.DifferentialOperator.PrincipalSymbol.BundleMap

/-!
# The transpose of `d` with its operator and symbol exposed

`dTransposeOp o hk` is the explicit operator `ψ ↦ (-1)^(k+1) θ₀ (d (θ₁⁻¹ ψ))` of
`exists_dTranspose` (here `θ = thetaMap o`), `dTransposeOp_dist` its transposition identity and
`explT_d` the `ExplT` package of `d : Ω^k → Ω^(k+1)`, with symbol `σ(Pᵗ)(ξ)ψ = -ψ ∘ σ(d)(ξ)`.
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux
open TauCeti TauCeti.BundleTest

section Conj
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M] [SigmaCompactSpace M] [LindelofSpace M]
  {F₀ : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  {V₀ : M → Type*} [TopologicalSpace (TotalSpace F₀ V₀)]
  [∀ x, AddCommGroup (V₀ x)] [∀ x, Module ℝ (V₀ x)] [∀ x, TopologicalSpace (V₀ x)]
  [∀ x, IsTopologicalAddGroup (V₀ x)] [∀ x, ContinuousSMul ℝ (V₀ x)]
  [FiberBundle F₀ V₀] [VectorBundle ℝ F₀ V₀] [ContMDiffVectorBundle ∞ F₀ V₀ 𝓘(ℝ, CoordinateSpace n)]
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

/-- `ptSec` as a map linear over the smooth functions. -/
noncomputable def ptSecC {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ where
  toFun := ptSec hA
  map_add' := (ptSec hA).map_add
  map_smul' a u := by
    ext x : 1
    show A x (a x • u x) = a x • A x (u x)
    exact map_smul _ _ _

/-- The fibre map of `ptSecC hA` at `x` is `A x`. -/
theorem fiberMap_ptSecC {A : (x : M) → V₁ x →L[ℝ] V₂ x} (hA : SmoothHom n F₁ F₂ A) (x : M) :
    smoothSectionFiberMap x (ptSecC hA) = (A x : V₁ x →ₗ[ℝ] V₂ x) := by
  rw [smoothSectionFiberMap_eq_iff]
  intro s
  rfl

/-- Principal symbol of `R ∘ P ∘ L` with pointwise maps `L`, `R`. -/
theorem symbol_ptSec_conj {m : ℕ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯}
    (hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₁, V₁⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₂, V₂⟯ m)
    {L : (x : M) → V₀ x →L[ℝ] V₁ x} (hL : SmoothHom n F₀ F₁ L)
    {R : (x : M) → V₂ x →L[ℝ] V₃ x} (hR : SmoothHom n F₂ F₃ R)
    (hQ : ptSec hR ∘ₗ P ∘ₗ ptSec hL ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₀, V₀⟯ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F₃, V₃⟯ m)
    (x : M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n) BoundarylessManifold.isInteriorPoint
        ⟨ptSec hR ∘ₗ P ∘ₗ ptSec hL, hQ⟩ ξ =
      (R x : V₂ x →ₗ[ℝ] V₃ x) ∘ₗ sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace n)
        BoundarylessManifold.isInteriorPoint ⟨P, hP⟩ ξ ∘ₗ (L x : V₀ x →ₗ[ℝ] V₁ x) := by
  have := sectionPrincipalSymbol_of_eq_comp_comp (I := 𝓘(ℝ, CoordinateSpace n))
    (BoundarylessManifold.isInteriorPoint (x := x)) (P := ⟨P, hP⟩) (Q := ⟨ptSec hR ∘ₗ P ∘ₗ ptSec hL, hQ⟩)
    (L := ptSecC hL) (R := ptSecC hR) (fun s => rfl) ξ
  rw [this, fiberMap_ptSecC, fiberMap_ptSecC]

end Conj
section DT

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable {D : SevenManifold} (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- The smooth inverse `θ₁⁻¹ : (Λ^{k+1})*⊗|Λ| → Λ^{6-k}` of the wedge pairing. -/
theorem thetaInv_ex {k : ℕ} (hk : k ≤ 6) :
    ∃ B : (x : D.M) → TestBundle D (k + 1) x →L[ℝ] FormBundle D (6 - k) x,
      SmoothHom (V₁ := TestBundle D (k + 1)) (V₂ := FormBundle D (6 - k)) 7
        (FormFibre (k + 1) →L[ℝ] ℝ) (FormFibre (6 - k)) B ∧
      ∀ x v, thetaMap o (6 - k) (k + 1) (by omega) x (B x v) = v :=
  smoothHom_inverse (thetaMap_smooth o (6 - k) (k + 1) (by omega))
    (thetaMap_bijective o (6 - k) (k + 1) (by omega))

/-- The chosen `θ₁⁻¹`. -/
noncomputable def thetaInv {k : ℕ} (hk : k ≤ 6) :
    (x : D.M) → TestBundle D (k + 1) x →L[ℝ] FormBundle D (6 - k) x :=
  (thetaInv_ex o hk).choose

/-- `θ₁⁻¹` is a smooth bundle map. -/
theorem thetaInv_smooth {k : ℕ} (hk : k ≤ 6) :
    SmoothHom (V₁ := TestBundle D (k + 1)) (V₂ := FormBundle D (6 - k)) 7
      (FormFibre (k + 1) →L[ℝ] ℝ) (FormFibre (6 - k)) (thetaInv o hk) :=
  (thetaInv_ex o hk).choose_spec.1

/-- `θ₁ ∘ θ₁⁻¹ = id`. -/
theorem thetaMap_thetaInv {k : ℕ} (hk : k ≤ 6) (x : D.M) (v : TestBundle D (k + 1) x) :
    thetaMap o (6 - k) (k + 1) (by omega) x (thetaInv o hk x v) = v :=
  (thetaInv_ex o hk).choose_spec.2 x v

/-- **The transpose of `d` on tests, explicitly:** `ψ ↦ (-1)^(k+1) θ₀ (d (θ₁⁻¹ ψ))`,
`θ₁ = thetaMap (6-k) (k+1)`, `θ₀ = thetaMap (6-k+1) k`. -/
noncomputable def dTransposeOp {k : ℕ} (hk : k ≤ 6) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ :=
  ptSec (smoothHom_smul (thetaMap_smooth o (6 - k + 1) k (by omega)) ((-1 : ℝ) ^ (k + 1))) ∘ₗ
    dSec D (6 - k) ∘ₗ ptSec (thetaInv_smooth o hk)

/-- `dTransposeOp` is a differential operator of order `1`. -/
theorem dTransposeOp_mem {k : ℕ} (hk : k ≤ 6) :
    dTransposeOp o hk ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ 1 :=
  dTrans_mem D (6 - k) k (smoothHom_smul (thetaMap_smooth o (6 - k + 1) k (by omega)) ((-1 : ℝ) ^ (k + 1)))
    (thetaInv_smooth o hk)

end DT

section DTrep

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable {D : SevenManifold} (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxHeartbeats 800000 in
/-- **Transposition identity of `dTransposeOp`** (copy of the proof of `dTranspose_of_theta`). -/
theorem dTransposeOp_dist {k : ℕ} (hk : k ≤ 6) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    distOf D (TauCeti.mextDeriv w) =
      TauCeti.BundleTest.localOperatorDualCLM (dTransposeOp o hk)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (dTransposeOp_mem o hk))
        (distOf D w) := by
  have h1 : (6 - k) + (k + 1) = 7 := by omega
  have h0 : (6 - k + 1) + k = 7 := by omega
  have hjk : (6 - k) + k = 6 := by omega
  have hPmem := dTransposeOp_mem o hk
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) :=
    TauCeti.isSmoothForm_mextDeriv hw (by simp)
  refine ContinuousLinearMap.ext fun ψ => ?_
  have hL : distOf D (TauCeti.mextDeriv w) ψ =
      TauCeti.integralDensity (fun x => ψ x (TauCeti.mextDeriv w x)) :=
    BundleDistribution.ofSection_apply (SmoothSec.locallyIntegrable (n := 7) (F₁ := FormFibre (k + 1))
      (V₁ := FormBundle D (k + 1)) (u := fun x => TauCeti.mextDeriv w x) hdw) ψ
  have hR : distOf D w (localOperatorCLM (dTransposeOp o hk)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hPmem) ψ) =
      TauCeti.integralDensity (fun x => (localOperatorCLM (dTransposeOp o hk)
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hPmem) ψ) x (w x)) :=
    BundleDistribution.ofSection_apply (SmoothSec.locallyIntegrable (n := 7) (F₁ := FormFibre k)
      (V₁ := FormBundle D k) (u := fun x => w x) hw) _
  refine (hL.trans ?_).trans (hR.symm.trans (localOperatorDualCLM_apply _ _ ψ).symm)
  set ψ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯ :=
    ((BundleTest.ofCompactlySupported _ _ _).symm ψ).val with hψ'
  let β : TauCeti.RoughForm 𝓘₇ D.M ℝ (6 - k) := fun x => thetaInv o hk x (ψ' x)
  have hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β := (ptSec (thetaInv_smooth o hk) ψ').contMDiff
  have hψ : ∀ x, ψ' x = thetaMap o (6 - k) (k + 1) h1 x (β x) :=
    fun x => (thetaMap_thetaInv o hk x (ψ' x)).symm
  have key := thetaMap_stokes o (6 - k) k hjk w β hw hβ
  have e1 : (fun x => ψ x (TauCeti.mextDeriv w x)) =
      fun x => thetaMap o (6 - k) (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x) := by
    funext x; rw [← hψ x]
  have hP : ∀ x, dTransposeOp o hk ψ' x =
      ((-1 : ℝ) ^ (k + 1)) • thetaMap o (6 - k + 1) k h0 x (TauCeti.mextDeriv β x) := by
    intro x
    show ((-1 : ℝ) ^ (k + 1)) • (thetaMap o (6 - k + 1) k h0 x
      (dSec D (6 - k) (ptSec (thetaInv_smooth o hk) ψ') x)) = _
    rw [dSec_apply]
    rfl
  have e2 : (fun x => (localOperatorCLM (dTransposeOp o hk)
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hPmem) ψ) x (w x)) =
      ((-1 : ℝ) ^ (k + 1)) • (fun x => thetaMap o (6 - k + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x)) := by
    funext x
    rw [localOperatorCLM_apply, hP x]
    rfl
  refine (congrArg TauCeti.integralDensity e1).trans ?_
  refine Eq.trans ?_ (congrArg TauCeti.integralDensity e2).symm
  rw [TauCeti.integralDensity_smul]
  exact key

end DTrep

section DExpl

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable {D : SevenManifold} (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- The principal symbol of `d` as exterior multiplication by `ξ`, in `castDeg`/`wpair` form. -/
theorem symbol_dSec_eq (j : ℕ) (x : D.M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) (α : FormBundle D j x) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
        ⟨dSec D j, dSec_mem D j⟩ ξ α =
      castDeg (Nat.add_comm 1 j) (wpair (ContinuousAlternatingMap.ofSubsingleton ℝ
        (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ℝ (0 : Fin 1) ξ) α) := by
  ext u
  rw [castDeg_apply]
  exact sectionPrincipalSymbol_mextDerivSection_apply BoundarylessManifold.isInteriorPoint ξ α u

set_option maxHeartbeats 800000 in
/-- **`d` with its explicit transpose and symbol.** `P = dTransposeOp`, `σ(P)(ξ)ψ = -ψ ∘ σ(d)(ξ)`. -/
noncomputable def explT_d {k : ℕ} (hk : k ≤ 6) :
    ExplT 7 (FormFibre k) (FormFibre (k + 1)) (V₁ := FormBundle D k) (V₂ := FormBundle D (k + 1))
      (fun w => TauCeti.mextDeriv w) where
  P := dTransposeOp o hk
  mem := dTransposeOp_mem o hk
  rep := fun w hw =>
    ⟨(mem_SmF_iff _).2 (isSmoothForm_mextDeriv' ((mem_SmF_iff _).1 hw)),
      dTransposeOp_dist o hk _ ((mem_SmF_iff _).1 hw)⟩
  symb := fun x ξ => sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7)
    BoundarylessManifold.isInteriorPoint ⟨dSec D k, dSec_mem D k⟩ ξ
  symb_eq := by
    intro x ξ ψ v
    have h := symbol_ptSec_conj (n := 7) (dSec_mem D (6 - k)) (thetaInv_smooth o hk)
      (smoothHom_smul (thetaMap_smooth o (6 - k + 1) k (by omega)) ((-1 : ℝ) ^ (k + 1)))
      (dTransposeOp_mem o hk) x ξ
    refine (congrArg (fun T => T ψ v) h).trans ?_
    have hψ : ψ = thetaMap o (6 - k) (k + 1) (by omega) x (thetaInv o hk x ψ) :=
      (thetaMap_thetaInv o hk x ψ).symm
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.smul_apply]
    rw [symbol_dSec_eq, symbol_dSec_eq]
    conv_rhs => rw [hψ]
    simp only [thetaMap_apply]
    exact wpair_symbol_d (by omega) _ v (thetaInv o hk x ψ) (nuC o x).toLinearMap

end DExpl

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
