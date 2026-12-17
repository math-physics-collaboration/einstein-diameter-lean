import EinsteinSmallDiameter.Existence.SolvInstBackOpGFin
import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux6
import EinsteinSmallDiameter.Existence.SolvInstL2Forms
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitReg

/-!
# `gg_reg` (order-2 regularity for `𝔤*𝔤`), auxiliary file 1: the pairing `ψ_u` as a bundle map

The test section of the `L²`-transposition (`L2TAux.psiSec`) is `ψ_{w'}(x) = c ⟨·, w'(x)⟩_{g_φ} ν(vol_{g_φ})`.
Here it is made a smooth bundle map `psiL x : Λᵏ → (Λᵏ)* ⊗ |Λ|` (`u ↦ ψ_u`), positive definite with values in
the line spanned by `ρ' = c ν(vol)`, and an explicit-test version of `l2_transpose` (`ggr_l2T`) is proved.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GGR

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (c : ℝ)

/-- The linear map `om ↦ c ⟨om, u⟩_{g_φ} ν(vol_{g_φ})` on the fibre at `x`. -/
noncomputable def psiLinAt {k : ℕ} (x : D.M) (u : FormBundle D.toSevenManifold k x) :
    FormBundle D.toSevenManifold k x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x where
  toFun om := (c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x)
  map_add' om om' := by
    have h : innerKφ (D.φ x) (om + om') u = innerKφ (D.φ x) om u + innerKφ (D.φ x) om' u :=
      L2FormsAux.innerKφ_add_left _ _ _ _
    rw [h, mul_add, add_smul]
  map_smul' r om := by
    have h : innerKφ (D.φ x) (r • om) u = r * innerKφ (D.φ x) om u :=
      L2FormsAux.innerKφ_smul_left _ _ _ _
    rw [h]
    simp only [RingHom.id_apply, smul_smul]
    congr 1; ring

/-- `u ↦ ψ_u` as a bundle map `Λᵏ → (Λᵏ)* ⊗ |Λ|`. -/
noncomputable def psiL {k : ℕ} (x : D.M) :
    FormBundle D.toSevenManifold k x →L[ℝ] TestBundle D.toSevenManifold k x :=
  LinearMap.toContinuousLinearMap (E := FormBundle D.toSevenManifold k x)
    { toFun := fun u => LinearMap.toContinuousLinearMap (E := FormBundle D.toSevenManifold k x)
        (psiLinAt D o c x u)
      map_add' := fun u u' => ContinuousLinearMap.ext fun om => by
        have h : innerKφ (D.φ x) om (u + u') = innerKφ (D.φ x) om u + innerKφ (D.φ x) om u' :=
          L2FormsAux.innerKφ_add_right _ _ _ _
        show (c * innerKφ (D.φ x) om (u + u')) • SolvOpsAux.nuC o x (volG D o x) =
          (c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x) +
          (c * innerKφ (D.φ x) om u') • SolvOpsAux.nuC o x (volG D o x)
        rw [h, mul_add, add_smul]
      map_smul' := fun r u => ContinuousLinearMap.ext fun om => by
        have h : innerKφ (D.φ x) om (r • u) = r * innerKφ (D.φ x) om u :=
          L2FormsAux.innerKφ_smul_right _ _ _ _
        show (c * innerKφ (D.φ x) om (r • u)) • SolvOpsAux.nuC o x (volG D o x) =
          r • ((c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x))
        rw [h, smul_smul]
        congr 1; ring }

theorem psiL_apply {k : ℕ} (x : D.M) (u : FormBundle D.toSevenManifold k x)
    (om : FormBundle D.toSevenManifold k x) :
    psiL D o c x u om = (c * innerKφ (D.φ x) om u) • SolvOpsAux.nuC o x (volG D o x) := rfl

/-- `ψ_{w'(x)} = psiSec w' x`. -/
theorem psiL_eq_psiSec {k : ℕ} (w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    psiL D o c x (w' x : FormBundle D.toSevenManifold k x) = psiSec D o w' c x :=
  ContinuousLinearMap.ext fun om => (psiL_apply D o c x _ om).trans (psiSec_apply D o w' c x om).symm

/-- `psiL` is a smooth bundle map. -/
theorem psiL_smooth (k : ℕ) :
    SmoothHom (V₁ := FormBundle D.toSevenManifold k) (V₂ := TestBundle D.toSevenManifold k) 7
      (FormFibre k) (FormFibre k →L[ℝ] ℝ) (psiL D o c) := by
  refine smoothHom_of_forall _ fun u hu => ?_
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ k from fun x => u x) :=
    (mem_SmF_iff (D := D.toSevenManifold) (fun x => u x)).1 hu
  have := psiSec_smooth D o (fun x => u x) hu' c
  exact this

/-- `ψ_u(u) = |u|² ρ'` with `ρ' = c ν(vol)`: positivity of `psiL`. -/
theorem psiL_pos {k : ℕ} (x : D.M) (u : FormBundle D.toSevenManifold k x) :
    ∃ m : ℝ, 0 ≤ m ∧ (m = 0 → u = 0) ∧
      psiL D o c x u u = m • (c • SolvOpsAux.nuC o x (volG D o x)) := by
  refine ⟨innerKφ (D.φ x) u u, L2FormsAux.innerKφ_nonneg _ _, fun h => ?_, ?_⟩
  · by_contra hu
    exact absurd h (ne_of_gt (L2FormsAux.innerKφ_pos (D.positive x) hu))
  · rw [psiL_apply, smul_smul, mul_comm c]

/-- `ν(vol_{g_φ}) ≠ 0`. -/
theorem nuC_volG_ne (x : D.M) : SolvOpsAux.nuC o x (volG D o x) ≠ 0 := by
  intro h
  have h0 : volG D o x = 0 := (nuC_bij o x).1 (h.trans (map_zero _).symm)
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
    ⟨(Assembly.formMetric D).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
      ⟨(Assembly.formMetric D).toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle (Assembly.formMetric D).toContinuousRiemannianMetric
  exact TauCeti.riemannianVolumeForm_apply_ne_zero o x h0

end GGR
end Existence
end EinsteinSmallDiameter
