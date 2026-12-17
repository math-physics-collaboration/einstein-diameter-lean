import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstOpsAux
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bPt
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bInv
import TauCeti.Geometry.Manifold.DifferentialOperator.ExteriorDerivative

/-!
# Transpose of `d` on the test bundles (helper of `SolvInstOpsAux2.lean`, lemma `exists_dTranspose`)

`dSec` is Tau Ceti's `mextDerivSection` read on the bundles `FormBundle D j`; `dTrans_mem`: the
operator `ptSec A ∘ dSec ∘ ptSec B` has order `1`; `dTranspose_of_theta`: from the data of
`exists_theta` (smooth bijective `θ` with the integration by parts identity) the transpose of `d`
is a differential operator of order `1`, namely `ψ ↦ (-1)^(k+1) θ (d (θ⁻¹ ψ))`.
-/

open Bundle Set Filter
open scoped ContDiff Manifold Distributions CompactConvergenceCLM Topology
set_option warn.classDefReducibility false
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux
open TauCeti TauCeti.BundleTest

section ExtDeriv2

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : SevenManifold}

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The exterior derivative on smooth sections of the form bundles (Tau Ceti `mextDerivSection`). -/
noncomputable def dSec (D : SevenManifold) (j : ℕ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre j, FormBundle D j⟯ →ₗ[ℝ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (j + 1), FormBundle D (j + 1)⟯ :=
  mextDerivSection 𝓘(ℝ, CoordinateSpace 7) D.M j

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- `dSec` is a differential operator of order `1`. -/
theorem dSec_mem (D : SevenManifold) (j : ℕ) :
    dSec D j ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre j, FormBundle D j⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (j + 1), FormBundle D (j + 1)⟯ 1 :=
  mextDerivSection_mem_differentialOperators_one (I := 𝓘(ℝ, CoordinateSpace 7)) (M := D.M) (k := j)

set_option maxHeartbeats 800000 in
/-- Values of `dSec`. -/
theorem dSec_apply (D : SevenManifold) (j : ℕ)
    (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre j, FormBundle D j⟯) (x : D.M) :
    dSec D j s x = TauCeti.mextDeriv (fun y => s y) x :=
  mextDerivSection_apply s x

set_option maxHeartbeats 800000 in
/-- The transpose-of-`d` operator `ptSec A ∘ d ∘ ptSec B` has order `1`. -/
theorem dTrans_mem (D : SevenManifold) (j k : ℕ)
    {A : (x : D.M) → FormBundle D (j + 1) x →L[ℝ] TestBundle D k x}
    (hA : SmoothHom (V₁ := FormBundle D (j + 1)) (V₂ := TestBundle D k) 7 (FormFibre (j + 1))
      (FormFibre k →L[ℝ] ℝ) A)
    {B : (x : D.M) → TestBundle D (k + 1) x →L[ℝ] FormBundle D j x}
    (hB : SmoothHom (V₁ := TestBundle D (k + 1)) (V₂ := FormBundle D j) 7 (FormFibre (k + 1) →L[ℝ] ℝ)
      (FormFibre j) B) :
    (ptSec hA ∘ₗ dSec D j ∘ₗ ptSec hB) ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem hA)
    (comp_mem_differentialOperators (dSec_mem D j) (ptSec_mem hB))

set_option maxHeartbeats 800000 in
set_option maxHeartbeats 800000 in
/-- **Transpose of `d` from the data of `exists_theta`.** -/
theorem dTranspose_of_theta {k : ℕ} (hk : k ≤ 6)
    (θ : (a b : ℕ) → a + b = 7 → (x : D.M) → FormBundle D a x →L[ℝ] TestBundle D b x)
    (hθs : ∀ a b h, SmoothHom (V₁ := FormBundle D a) (V₂ := TestBundle D b) 7 (FormFibre a)
        (FormFibre b →L[ℝ] ℝ) (θ a b h))
    (hθb : ∀ a b h x, Function.Bijective (θ a b h x))
    (hθi : ∀ (j k : ℕ) (h : j + k = 6) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
        (β : TauCeti.RoughForm 𝓘₇ D.M ℝ j), TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        TauCeti.IsSmoothForm 𝓘₇ ∞ β →
        TauCeti.integralDensity (fun x => θ j (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x)) =
          (-1 : ℝ) ^ (k + 1) *
            TauCeti.integralDensity (fun x => θ (j + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x))) :
    ∃ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯ →ₗ[ℝ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯,
      ∃ hP : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ 1,
      ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        distOf D (TauCeti.mextDeriv w) =
          TauCeti.BundleTest.localOperatorDualCLM P
            (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hP) (distOf D w) := by
  have h1 : (6 - k) + (k + 1) = 7 := by omega
  have h0 : (6 - k + 1) + k = 7 := by omega
  have hjk : (6 - k) + k = 6 := by omega
  obtain ⟨B, hB, hAB⟩ := smoothHom_inverse (hθs (6 - k) (k + 1) h1) (hθb (6 - k) (k + 1) h1)
  have hθ0 := hθs (6 - k + 1) k h0
  have hθ0c := smoothHom_smul hθ0 ((-1 : ℝ) ^ (k + 1))
  let P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯ →ₗ[ℝ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ :=
    ptSec hθ0c ∘ₗ dSec D (6 - k) ∘ₗ ptSec hB
  have hPmem : P ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre k →L[ℝ] ℝ, TestBundle D k⟯ 1 := by
    exact dTrans_mem D (6 - k) k hθ0c hB
  refine ⟨P, hPmem, ?_⟩
  intro w hw
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) := TauCeti.isSmoothForm_mextDeriv hw (by simp)
  refine ContinuousLinearMap.ext fun ψ => ?_
  have hL : distOf D (TauCeti.mextDeriv w) ψ =
      TauCeti.integralDensity (fun x => ψ x (TauCeti.mextDeriv w x)) :=
    BundleDistribution.ofSection_apply (SmoothSec.locallyIntegrable (n := 7) (F₁ := FormFibre (k + 1)) (V₁ := FormBundle D (k + 1)) (u := fun x => TauCeti.mextDeriv w x) hdw) ψ
  have hR : distOf D w (localOperatorCLM P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hPmem) ψ) =
      TauCeti.integralDensity (fun x => (localOperatorCLM P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hPmem) ψ) x (w x)) :=
    BundleDistribution.ofSection_apply (SmoothSec.locallyIntegrable (n := 7) (F₁ := FormFibre k) (V₁ := FormBundle D k) (u := fun x => w x) hw) _
  refine (hL.trans ?_).trans (hR.symm.trans (localOperatorDualCLM_apply _ _ ψ).symm)
  set ψ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre (k + 1) →L[ℝ] ℝ, TestBundle D (k + 1)⟯ :=
    ((BundleTest.ofCompactlySupported _ _ _).symm ψ).val with hψ'
  let β : TauCeti.RoughForm 𝓘₇ D.M ℝ (6 - k) := fun x => B x (ψ' x)
  have hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β := (ptSec hB ψ').contMDiff
  have hψ : ∀ x, ψ' x = θ (6 - k) (k + 1) h1 x (β x) := fun x => (hAB x (ψ' x)).symm
  have key := hθi (6 - k) k hjk w β hw hβ
  have e1 : (fun x => ψ x (TauCeti.mextDeriv w x)) =
      fun x => θ (6 - k) (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x) := by
    funext x; rw [← hψ x]
  have hP : ∀ x, P ψ' x = ((-1 : ℝ) ^ (k + 1)) • θ (6 - k + 1) k h0 x (TauCeti.mextDeriv β x) := by
    intro x
    show ((-1 : ℝ) ^ (k + 1)) • (θ (6 - k + 1) k h0 x (dSec D (6 - k) (ptSec hB ψ') x)) = _
    rw [dSec_apply]
    rfl
  have e2 : (fun x => (localOperatorCLM P (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq hPmem) ψ) x (w x)) =
      ((-1 : ℝ) ^ (k + 1)) • (fun x => θ (6 - k + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x)) := by
    funext x
    rw [localOperatorCLM_apply, hP x]
    rfl
  refine (congrArg TauCeti.integralDensity e1).trans ?_
  refine Eq.trans ?_ (congrArg TauCeti.integralDensity e2).symm
  rw [TauCeti.integralDensity_smul]
  exact key

end ExtDeriv2

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
