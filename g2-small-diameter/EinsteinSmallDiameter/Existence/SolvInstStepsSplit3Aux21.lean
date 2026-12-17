import EinsteinSmallDiameter.Existence.SolvInstStepsSplit3Aux10
import EinsteinSmallDiameter.Existence.SolvInstOpsAux7
import EinsteinSmallDiameter.Existence.SolvInstOpsAux6

/-!
# `step3_R_est`, auxiliary file 10: `P`, `dP`, `𝔤*` one order higher (`H² → H¹`)

`LM.exists_H2ops`: bounded `P₂ : H²(Λ³) → H¹(Λ⁴)`, `dP₂ : H²(Λ³) → H¹(Λ⁵)`, `G₂ : H²(Λ³) → H¹(Λ¹)` whose
inclusions into `H⁰` are `O.P`, `O.dP`, `O.gauge` composed with the inclusion `H² ⊂ H¹`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace LM

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open SolvOpsAux

variable {D : G2Datum}

/-- An order `≤ 1` weak operator on 3-forms gives a bounded `H² → H¹` operator compatible with its
`H¹ → H⁰` realisation `L`. -/
theorem lift_op2 {k : ℕ} {r : ℝ} (hr : r ≤ 1)
    {Op : TauCeti.RoughForm 𝓘₇ D.M ℝ 3 → TauCeti.RoughForm 𝓘₇ D.M ℝ k}
    (hW : IsWeakOp 7 (FormFibre 3) (FormFibre k) (SmF D.toSevenManifold 3) (SmF D.toSevenManifold k) r Op)
    (L : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold k 0)
    (hL : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      L (smH D.toSevenManifold 3 1 w) = smH D.toSevenManifold k 0 (Op w)) :
    ∃ T2 : HF D.toSevenManifold 3 2 →L[ℝ] HF D.toSevenManifold k 1, ∀ σ,
      (formSCP D.toSevenManifold k).inclusion (by norm_num : (0 : ℝ) ≤ 1) (T2 σ) =
        L ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (1 : ℝ) ≤ 2) σ) := by
  obtain ⟨T2, hT2⟩ := exists_clm_form hW (s := 2) (s' := 1) (by linarith)
  refine ⟨T2, fun σ => ?_⟩
  have hcl : IsClosed {σ : HF D.toSevenManifold 3 2 |
      (formSCP D.toSevenManifold k).inclusion (by norm_num : (0 : ℝ) ≤ 1) (T2 σ) =
        L ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (1 : ℝ) ≤ 2) σ)} :=
    isClosed_eq (((formSCP D.toSevenManifold k).inclusion _).continuous.comp T2.continuous)
      (L.continuous.comp ((formSCP D.toSevenManifold 3).inclusion _).continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 2 σ)
  rintro _ ⟨w, hw, rfl⟩
  show (formSCP D.toSevenManifold k).inclusion _ (T2 (smH D.toSevenManifold 3 2 w)) =
    L ((formSCP D.toSevenManifold 3).inclusion _ (smH D.toSevenManifold 3 2 w))
  rw [hT2 w hw, smH_incl (by norm_num) _ (by
      obtain ⟨hOw, -⟩ := hW.choose_spec.2.2 w ((mem_SmF_iff w).2 hw)
      exact (mem_SmF_iff _).1 hOw), smH_incl (by norm_num) w hw, hL w hw]

set_option maxRecDepth 200000 in
theorem exists_H2ops (O : SolvOps D) :
    (∃ P2 : HF D.toSevenManifold 3 2 →L[ℝ] HF D.toSevenManifold 4 1, ∀ σ,
      (formSCP D.toSevenManifold 4).inclusion (by norm_num : (0 : ℝ) ≤ 1) (P2 σ) =
        O.P ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (1 : ℝ) ≤ 2) σ)) ∧
    (∃ dP2 : HF D.toSevenManifold 3 2 →L[ℝ] HF D.toSevenManifold 5 1, ∀ σ,
      (formSCP D.toSevenManifold 5).inclusion (by norm_num : (0 : ℝ) ≤ 1) (dP2 σ) =
        O.dP ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (1 : ℝ) ≤ 2) σ)) ∧
    (∃ G2 : HF D.toSevenManifold 3 2 →L[ℝ] HF D.toSevenManifold 1 1, ∀ σ,
      (formSCP D.toSevenManifold 1).inclusion (by norm_num : (0 : ℝ) ≤ 1) (G2 σ) =
        O.gauge ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (1 : ℝ) ≤ 2) σ)) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  refine ⟨?_, ?_, ?_⟩
  · have hd := isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num)
    have hA := isWeakOp_pt (smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D))
    have hA' := (hA.smul (-D.τ₀) (smF_smul (-D.τ₀))).mono (r' := ((1 : ℕ) : ℝ)) (by norm_num)
    have hsum := IsWeakOp.add smF_locInt smF_add hd hA'
    have hP : IsWeakOp 7 (FormFibre 3) (FormFibre 4) (SmF D.toSevenManifold 3)
        (SmF D.toSevenManifold 4) ((1 : ℕ) : ℝ) (fun w => D.P w) := by
      refine hsum.congr fun w _ => ?_
      funext x
      simp only [G2Datum.P, atPoint, neg_smul]
      rfl
    exact lift_op2 (by norm_num) hP O.P (fun w hw => O.P_sm w hw)
  · exact lift_op2 (by norm_num) (isWeakOp_dP D o) O.dP (fun w hw => O.dP_sm w hw)
  · exact lift_op2 (by norm_num) (isWeakOp_gauge D o) O.gauge (fun w hw => O.gauge_sm w hw)


end LM
end Existence
end EinsteinSmallDiameter
