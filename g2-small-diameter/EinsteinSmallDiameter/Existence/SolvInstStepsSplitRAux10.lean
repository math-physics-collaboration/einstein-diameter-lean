import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux9

/-!
# Helpers 10: `𝔞 = A₁ ι + A₂ P + τ₀A₂Θ'ι` on `H¹`

Proofs for `SolvInstStepsSplitR.lean`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum}

/-- Helper `grpD_a_identity` (statement and use: see the module docstring). -/
theorem grpD_a_identity (O : SolvOps D) :
    ∃ (A1 : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 1 0)
      (A2 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 1 0)
      (Th : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 4 0),
      ∀ η : HF D.toSevenManifold 3 1,
        O.a η = A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) + A2 (O.P η) +
          D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η)) := by
  obtain ⟨A1, hA1⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_form (SolvOpsAux.sdoA1 D)
      (SolvOpsAux.sdoA1_smooth D))) (s := 0) (s' := 0) (by norm_num)
  obtain ⟨A2, hA2⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_form (SolvOpsAux.sdoA2 D)
      (SolvOpsAux.sdoA2_smooth D))) (s := 0) (s' := 0) (by norm_num)
  obtain ⟨Th, hTh⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt (SolvOpsAux.smoothHom_form (SolvOpsAux.dThetaL D)
      (SolvOpsAux.isSmoothForm_dThetaL D))) (s := 0) (s' := 0) (by norm_num)
  refine ⟨A1, A2, Th, fun η => ?_⟩
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 | O.a η =
      A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) + A2 (O.P η) +
        D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η))} := by
    refine isClosed_eq O.a.continuous ?_
    have hi := ((formSCP D.toSevenManifold 3).inclusion (show (0 : ℝ) ≤ 1 by norm_num)).continuous
    exact ((A1.continuous.comp hi).add (A2.continuous.comp O.P.continuous)).add
      ((A2.continuous.comp (Th.continuous.comp hi)).const_smul D.τ₀)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hw, rfl⟩
  have hP := isSmoothForm_P w hw
  have hs1 := SolvOpsAux.sdoA1_smooth D w hw
  have hs2 := SolvOpsAux.sdoA2_smooth D (D.P w) hP
  have hTw := SolvOpsAux.isSmoothForm_dThetaL D w hw
  have hs3 := SolvOpsAux.sdoA2_smooth D (fun x => SolvOpsAux.dThetaL D x (w x)) hTw
  show O.a (smH D.toSevenManifold 3 1 w) =
    A1 ((formSCP D.toSevenManifold 3).inclusion _ (smH D.toSevenManifold 3 1 w)) +
      A2 (O.P (smH D.toSevenManifold 3 1 w)) +
      D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion _ (smH D.toSevenManifold 3 1 w)))
  have a1 := hA1 w hw
  have a2 := hA2 (D.P w) hP
  have a3 := hA2 (fun x => SolvOpsAux.dThetaL D x (w x)) hTw
  have t := hTh w hw
  rw [O.a_sm w hw, O.P_sm w hw, smH_incl (by norm_num) w hw, a1, t, a2, a3]
  have hfun : aForm D w = fun x =>
      ((SolvOpsAux.sdoA1 D x (w x) + SolvOpsAux.sdoA2 D x (D.P w x)) +
        D.τ₀ • SolvOpsAux.sdoA2 D x (SolvOpsAux.dThetaL D x (w x))) := by
    funext x
    have e1 := SolvOpsAux.sdo_aForm_eq D w x
    let d : FormBundle D.toSevenManifold 4 x := atPoint (k := 4) (TauCeti.mextDeriv w) x
    let Pw : FormBundle D.toSevenManifold 4 x := D.P w x
    let th : FormBundle D.toSevenManifold 4 x := SolvOpsAux.dThetaL D x (w x)
    have key : d = Pw + D.τ₀ • th := by
      have hP' : Pw = d - D.τ₀ • th := rfl
      rw [hP']; abel
    have e1' : aForm D w x = SolvOpsAux.sdoA1 D x (w x) + SolvOpsAux.sdoA2 D x d := e1
    rw [e1', key, map_add, map_smul]
    exact (add_assoc _ _ _).symm
  have h12 := SolvOpsAux.smH_add D.toSevenManifold 0
    (fun x => SolvOpsAux.sdoA1 D x (w x)) (fun x => SolvOpsAux.sdoA2 D x (D.P w x)) hs1 hs2
  have h3 := SolvOpsAux.smH_smul D.toSevenManifold 0 D.τ₀
    (fun x => SolvOpsAux.sdoA2 D x (SolvOpsAux.dThetaL D x (w x))) hs3
  have h123 := SolvOpsAux.smH_add D.toSevenManifold 0
    (fun x => SolvOpsAux.sdoA1 D x (w x) + SolvOpsAux.sdoA2 D x (D.P w x))
    (fun x => D.τ₀ • SolvOpsAux.sdoA2 D x (SolvOpsAux.dThetaL D x (w x))) (hs1.add hs2) (hs3.smul D.τ₀)
  rw [hfun]
  exact h123.trans (congrArg₂ (· + ·) h12 h3)

end Existence
end EinsteinSmallDiameter
