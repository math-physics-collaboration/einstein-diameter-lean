import EinsteinSmallDiameter.Existence.SolvInstOpsAux2
import EinsteinSmallDiameter.Existence.ChartSystemAuxNat2
import EinsteinSmallDiameter.Existence.CoreHodgeNAuxA2
import EinsteinSmallDiameter.Existence.SpacesLeavesAux
import EinsteinSmallDiameter.Assembly.EinsteinAux

/-!
# Two of the fourteen operator lemmas, derived from the generic layer

Derived from the generic layer `SolvInstOpsAux.lean`/`SolvInstOpsAux2.lean` (and the bridge lemma
`memSobolev_ofSection`):
* `solvOps_star31_derived` — the statement of `solvOps_star31` (order 0, `H¹ → H¹`);
* `solvOps_P_derived` — the statement of `solvOps_P` (`P = d - τ₀ Θ'`, order 1, `H¹ → L²`).
`SolvInstOpsParts.lean` uses them for its lemmas `solvOps_star31` and `solvOps_P`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (D : G2Datum)

/-- The pointwise Hodge star `⋆_{φ x} : Λ³ → Λ⁴` as a bundle map. -/
noncomputable def starL (x : D.M) :
    FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 4 x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun β => starφ (D.φ x) three_add_four β
       map_add' := slv_starφ_add (D.φ x) three_add_four
       map_smul' := slv_starφ_smul (D.φ x) three_add_four } : Alt 3 →ₗ[ℝ] Alt 4)

/-- The pointwise linearised `Θ`, `Θ'_{φ x} = DΘ(φ x) : Λ³ → Λ⁴`, as a bundle map. -/
noncomputable def dThetaL (x : D.M) :
    FormBundle D.toSevenManifold 3 x →L[ℝ] FormBundle D.toSevenManifold 4 x :=
  (fderiv ℝ Theta (D.φ x) : Alt 3 →L[ℝ] Alt 4)

/-- `⋆_φ` maps smooth 3-forms to smooth 4-forms (naturality criterion
`isSmoothForm_comp_natural`). -/
theorem isSmoothForm_starL (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from fun x => starL D x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact isSmoothForm_comp_natural (fun a b => starφ a three_add_four b) _ hUo
    (csn_contDiffOn_starφ.mono (fun p hp => ⟨hp, trivial⟩)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B three_add_four p.2) D.φ w D.smooth hw
    (fun x => D.positive x)

/-- `Θ'_φ` maps smooth 3-forms to smooth 4-forms. -/
theorem isSmoothForm_dThetaL (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from fun x => dThetaL D x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 3 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact isSmoothForm_comp_natural (fun a b => (fderiv ℝ Theta a b : Alt 4)) _ hUo
    csn_contDiffOn_fderivTheta (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => fderiv_Theta_pullAlt hp B p.2) D.φ w D.smooth hw (fun x => D.positive x)

attribute [local instance] charted7 isManifold7

/-- The statement of `solvOps_star31`. -/
theorem solvOps_star31_derived : ∃ st : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 4 1,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      st (smH _ 3 1 w) = smH _ 4 1 (fun x => starφ (D.φ x) three_add_four (w x)) := by
  have hA := smoothHom_form (starL D) (isSmoothForm_starL D)
  obtain ⟨T, hT⟩ := exists_clm_form (D := D.toSevenManifold) (isWeakOp_pt hA)
    (s := 1) (s' := 1) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

/-- The statement of `solvOps_P`:
`P_φ = d - τ₀ Θ'_φ`, a weak operator of order `1` (`isWeakOp_d` + `isWeakOp_pt`). -/
theorem solvOps_P_derived : ∃ P : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 4 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → P (smH _ 3 1 w) = smH _ 4 0 (D.P w) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  have hd := isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num)
  have hA := isWeakOp_pt (smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D))
  have hA' := (hA.smul (-D.τ₀) (smF_smul (-D.τ₀))).mono (r' := ((1 : ℕ) : ℝ)) (by norm_num)
  have hsum := IsWeakOp.add smF_locInt smF_add hd hA'
  have hP : IsWeakOp 7 (FormFibre 3) (FormFibre 4) (SmF D.toSevenManifold 3)
      (SmF D.toSevenManifold 4) ((1 : ℕ) : ℝ) (fun w => D.P w) := by
    refine hsum.congr fun w _ => ?_
    funext x
    simp only [G2Datum.P, atPoint, neg_smul]
    rfl
  obtain ⟨T, hT⟩ := exists_clm_form hP (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
