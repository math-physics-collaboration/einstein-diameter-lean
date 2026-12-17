import EinsteinSmallDiameter.Existence.SolvInstRegWAux2
import EinsteinSmallDiameter.Existence.SolvInstBackOpDFin

/-!
# `dRegW`, auxiliary file 3: weak identities for the test-side operators

`weak_transpose`: if `[χ]` represents the test `ψ` and `⟪[Op w], [χ]⟫ = Φ [w]` on smooth `w` with `Φ`
continuous on `L²_φ`, then `(toDistribution u)(Eᵗ ψ) = Φ(u)` for all `u ∈ H⁰`.
`comp_eq`: if this holds for every smooth `χ` with a `Φ_χ` such that `Φ_χ(z) = ⟪y, χ⟫`, then
`(toDistribution z) ∘ Eᵗ = toDistribution y`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace RegWA

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum)

set_option maxHeartbeats 800000 in
/-- On smooth forms the extended distribution of `Op w` is the transposed one. -/
theorem dist_op_smooth {a b : ℕ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ a) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (r s : ℝ) :
    (formSCP D.toSevenManifold b).toDistribution s
        (smH D.toSevenManifold b s (fun x => Op (fun y => w y) x)) =
      localOperatorDualCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
        ((formSCP D.toSevenManifold a).toDistribution r (smH D.toSevenManifold a r w)) := by
  have hw' : (fun x => w x : (x : D.M) → FormBundle D.toSevenManifold a x) ∈
      SmoothSec 7 (FormFibre a) (FormBundle D.toSevenManifold a) := hw
  obtain ⟨hO, hrep⟩ := E.rep (fun x => w x) hw'
  have hOs := (mem_SmF_iff _).1 hO
  have m1 := memSobolev_ofSection D.toSevenManifold w hw r
  have m2 := memSobolev_ofSection D.toSevenManifold (fun x => Op (fun y => w y) x) hOs s
  have t1 : (formSCP D.toSevenManifold a).toDistribution r (smH D.toSevenManifold a r w) =
      distOf D.toSevenManifold w := by
    unfold smH; rw [dif_pos m1]; exact (formSCP D.toSevenManifold a).toDistribution_ofMemSobolev r m1
  have t2 : (formSCP D.toSevenManifold b).toDistribution s
      (smH D.toSevenManifold b s (fun x => Op (fun y => w y) x)) =
      distOf D.toSevenManifold (fun x => Op (fun y => w y) x) := by
    unfold smH; rw [dif_pos m2]; exact (formSCP D.toSevenManifold b).toDistribution_ofMemSobolev s m2
  rw [t1, t2]
  exact hrep

set_option maxHeartbeats 800000 in
theorem weak_transpose {a b : ℕ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (Φ : L2F D a → ℝ) (hΦ : Continuous Φ) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ b)
    (ψ : BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre b →L[ℝ] ℝ) (TestBundle D.toSevenManifold b))
    (hψ : ∀ u : HF D.toSevenManifold b 0, ⟪toL2 D b u, smL D b χ⟫ =
      (formSCP D.toSevenManifold b).toDistribution 0 u ψ)
    (hw : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D b (fun x => Op (fun y => w y) x), smL D b χ⟫ = Φ (smL D a w))
    (u : HF D.toSevenManifold a 0) :
    (formSCP D.toSevenManifold a).toDistribution 0 u
      (localOperatorCLM E.P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem) ψ) =
      Φ (toL2 D a u) := by
  have hd : Dense ((smH D.toSevenManifold a 0) '' {w | TauCeti.IsSmoothForm 𝓘₇ ∞ w}) :=
    fun u => smH_dense D.toSevenManifold a 0 u
  have hc1 : Continuous fun u : HF D.toSevenManifold a 0 =>
      (formSCP D.toSevenManifold a).toDistribution 0 u
        (localOperatorCLM E.P
          (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem) ψ) :=
    (formSCP D.toSevenManifold a).continuous_toDistribution_apply 0 _
  have hc2 : Continuous fun u : HF D.toSevenManifold a 0 => Φ (toL2 D a u) :=
    hΦ.comp (toL2 D a).continuous
  refine congrFun (Continuous.ext_on hd hc1 hc2 ?_) u
  rintro _ ⟨w, hw', rfl⟩
  change (formSCP D.toSevenManifold a).toDistribution 0 (smH D.toSevenManifold a 0 w) _ =
    Φ (smL D a w)
  have h1 := dist_op_smooth D E w hw' 0 0
  have h2 := congrArg (fun T => T ψ) h1
  simp only [localOperatorDualCLM_apply] at h2
  rw [← h2, ← hψ]
  exact hw w hw'

set_option maxHeartbeats 800000 in
theorem comp_eq {a b : ℕ}
    {Op : ((x : D.M) → FormBundle D.toSevenManifold a x) → ((x : D.M) → FormBundle D.toSevenManifold b x)}
    (E : ExplT 7 (FormFibre a) (FormFibre b) (V₁ := FormBundle D.toSevenManifold a)
      (V₂ := FormBundle D.toSevenManifold b) Op)
    (z : HF D.toSevenManifold a 0) (y : HF D.toSevenManifold b 0)
    (H : ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ b, TauCeti.IsSmoothForm 𝓘₇ ∞ χ →
      ∃ Φ : L2F D a → ℝ, Continuous Φ ∧
        (∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
          ⟪smL D b (fun x => Op (fun y => w y) x), smL D b χ⟫ = Φ (smL D a w)) ∧
        Φ (toL2 D a z) = ⟪toL2 D b y, smL D b χ⟫) :
    localOperatorDualCLM E.P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq E.mem)
      ((formSCP D.toSevenManifold a).toDistribution 0 z) =
      (formSCP D.toSevenManifold b).toDistribution 0 y := by
  ext ψ
  rw [localOperatorDualCLM_apply]
  obtain ⟨χ, hχ, hψ⟩ := test_rep D b ψ
  obtain ⟨Φ, hΦ, hw, hfin⟩ := H χ hχ
  rw [weak_transpose D E Φ hΦ χ ψ hψ hw z, hfin, hψ y]

/-- `smL` is additive on smooth forms. -/
theorem smL_add' {k : ℕ} (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u)
    (hv : TauCeti.IsSmoothForm 𝓘₇ ∞ v) :
    smL D k (fun x => u x + v x) = smL D k u + smL D k v := by
  unfold smL
  rw [SolvOpsAux.smH_add _ 0 u v hu hv, map_add]

/-- `smL` is homogeneous on smooth forms. -/
theorem smL_smul' {k : ℕ} (c : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : TauCeti.IsSmoothForm 𝓘₇ ∞ u) :
    smL D k (fun x => c • u x) = c • smL D k u := by
  unfold smL
  rw [SolvOpsAux.smH_smul _ 0 c u hu, map_smul]

/-- `P w = dw - τ₀ Θ' w` on smooth forms, in `L²_φ` (and smoothness of `P w`). -/
theorem smL_P (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (D.P w) ∧
      smL D 4 (D.P w) = smL D 4 (TauCeti.mextDeriv w) -
        D.τ₀ • smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) := by
  have hd := SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) hw
  have hΘ : TauCeti.IsSmoothForm 𝓘₇ ∞
      (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4) : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) :=
    SolvOpsAux.isSmoothForm_dThetaL D w hw
  have hΘ' : TauCeti.IsSmoothForm 𝓘₇ ∞
      (fun x => (-D.τ₀) • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4) :
        TauCeti.RoughForm 𝓘₇ D.M ℝ 4) := hΘ.smul (-D.τ₀)
  have hP : D.P w = fun x => atPoint (k := 4) (TauCeti.mextDeriv w) x +
      (-D.τ₀) • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4) := by
    funext x
    have key : ∀ (a b : Alt 4) (c : ℝ), a - c • b = a + (-c) • b := fun a b c =>
      ContinuousAlternatingMap.ext fun v => by simp <;> ring
    exact key _ _ _
  refine ⟨?_, ?_⟩
  · rw [hP]; exact hd.add hΘ'
  · have h2 := smL_smul' D (-D.τ₀) (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) hΘ
    have h3 : smL D 4 (fun x => (-D.τ₀) • (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) =
        -(D.τ₀ • smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4))) := by
      exact h2.trans (neg_smul _ _)
    rw [hP]
    refine (smL_add' D (TauCeti.mextDeriv w) _ hd hΘ').trans ?_
    rw [sub_eq_add_neg]
    exact congrArg (fun t => smL D 4 (TauCeti.mextDeriv w) + t) h3

end RegWA
end Existence
end EinsteinSmallDiameter
