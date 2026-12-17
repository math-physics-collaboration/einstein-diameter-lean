import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux1
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux3

/-!
# Helpers (2): `smooth_sol_of_reg`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpF

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- `gaugeForm1` as a sum of two bundle maps. -/
theorem gaugeForm1_eq (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    gaugeForm1 D.φ w = fun x => SolvOpsAux.sdoG2 D x
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) +
      SolvOpsAux.sdoG1 D x (w x) := by
  funext x
  exact ((SolvOpsAux.sdo_gauge_pt (D.φ x) (D.φ x) _ _ _).trans rfl).symm

/-- `𝔤*_φ` of a smooth form is smooth. -/
theorem isSmoothForm_gaugeForm1 (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) : TauCeti.IsSmoothForm 𝓘₇ ∞ (gaugeForm1 D.φ w) := by
  rw [gaugeForm1_eq]
  exact (SolvOpsAux.sdoG2_smooth D _ (TauCeti.isSmoothForm_mextDeriv
    (SolvOpsAux.isSmoothForm_starL D w hw) (by simp))).add (SolvOpsAux.sdoG1_smooth D w hw)

/-- `gaugeForm1 = 0` gives the pointwise gauge functional zero. -/
theorem gaugeFun_zero_of_form (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (h : gaugeForm1 D.φ w = 0)
    (x : D.M) (Z : E7) : gaugeFun D.φ w x Z = 0 := by
  have hg : ∀ Z, gaugeFun D.φ w x Z = sdoFG2 (D.φ x) (D.φ x)
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) Z +
      sdoFG1 (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (w x) Z :=
    fun Z => rfl
  have hadd : ∀ Z Z', gaugeFun D.φ w x (Z + Z') = gaugeFun D.φ w x Z + gaugeFun D.φ w x Z' := by
    intro Z Z'
    have h2 := sdoFG2_add_Z (D.φ x) (D.φ x)
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) Z Z'
    have h1 := sdoFG1_add_Z (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (w x) Z Z'
    rw [hg, hg, hg, h2, h1]; ring
  have hsm : ∀ (c : ℝ) Z, gaugeFun D.φ w x (c • Z) = c * gaugeFun D.φ w x Z := by
    intro c Z
    have h2 := sdoFG2_smul_Z (D.φ x) (D.φ x)
      (atPoint (k := 5) (TauCeti.mextDeriv (fun y => SolvOpsAux.starL D y (w y))) x) c Z
    have h1 := sdoFG1_smul_Z (D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) (w x) c Z
    rw [hg, hg, h2, h1]; ring
  have h1 := sdo_basisForm_apply (gaugeFun D.φ w x) hadd hsm (fun _ => Z)
  have h2 : gaugeForm1 D.φ w x = 0 := by rw [h]; rfl
  have h3 : basisForm (gaugeFun D.φ w x) = 0 := h2
  rw [h3] at h1
  simpa using h1.symm

/-- From regularity of every order to smooth representatives. -/
theorem smooth_sol_of_reg_aux (x : XTH O) (v : VH O)
    (hx : ∀ s : ℝ, 1 ≤ s → RegF s (XTH.val O x))
    (hV : ∀ s : ℝ, 1 ≤ s → RegV s (VH.val O v).1) (hu : ∀ s : ℝ, 1 ≤ s → RegF s (VH.val O v).2) :
    ∃ (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (Vf : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ),
      TauCeti.IsSmoothForm 𝓘₇ ∞ η ∧ SmoothVF D.toSevenManifold Vf ∧
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u ∧ GaugeCondT D.φ η ∧ AdmPair D Vf u ∧ repX O x η ∧
      repV O v Vf u := by
  obtain ⟨η, hη, hηe⟩ := smooth_of_regF _ hx
  obtain ⟨Vf, hVf, hVe⟩ := smoothV_of_regV _ hV
  obtain ⟨w, hw, hwe⟩ := smooth_of_regF _ hu
  have hu' : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun x => w x 0) := by
    rw [← TauCeti.isSmoothForm_ofFunction_iff, ← TauCeti.RoughForm.eq_ofFunction w]
    exact hw
  have hwe' : smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => w x 0)) =
      (VH.val O v).2 := by
    rw [← TauCeti.RoughForm.eq_ofFunction w]; exact hwe
  -- gauge condition
  have hgx : O.gaugeT (XTH.val O x) = 0 := LinearMap.mem_ker.mp (show ↥(XTS O) from x).2
  rw [← hηe, O.gaugeT_sm η hη] at hgx
  have hsm : TauCeti.IsSmoothForm 𝓘₇ ∞ (gaugeForm1 D.φ (opTForm D.φ η)) :=
    isSmoothForm_gaugeForm1 _ (SolvOpsAux.isSmoothForm_opTL D η hη)
  have hzero : gaugeForm1 D.φ (opTForm D.φ η) = 0 :=
    smH_injective _ _ hsm (TauCeti.IsSmoothForm.zero _) (hgx.trans (smH_zero _ _ _).symm)
  -- admissibility
  have hm : admMap O (VH.val O v) = 0 := LinearMap.mem_ker.mp (show ↥(VS O) from v).2
  have hm1 : O.dstar (VH.val O v).1 = 0 := congrArg Prod.fst hm
  have hm2 : O.intU (VH.val O v).2 = 0 := congrArg Prod.snd hm
  rw [← hVe, O.dstar_sm Vf hVf] at hm1
  have hc : TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ Vf)) = 0 :=
    smH_injective _ _ (GrpC.dstar_smooth_aux Vf hVf) (TauCeti.IsSmoothForm.zero _)
      (hm1.trans (smH_zero _ _ _).symm)
  rw [← hwe', O.intU_sm _ hu'] at hm2
  refine ⟨η, Vf, fun x => w x 0, hη, hVf, hu', fun y Z => gaugeFun_zero_of_form _ hzero y Z,
    ⟨fun y => ?_, hm2⟩, ⟨hη, hηe.symm⟩, ⟨hVf, hu', ?_⟩⟩
  · have := congrArg (fun a => a (![] : Fin 0 → E7)) (congrFun hc y)
    exact this
  · exact Prod.ext hVe.symm hwe'.symm

end GrpF
end Existence
end EinsteinSmallDiameter
