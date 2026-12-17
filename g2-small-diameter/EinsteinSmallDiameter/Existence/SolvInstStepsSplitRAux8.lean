import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux7

/-!
# Helpers 8: `⋆𝔤` of `H²` classes, `B(Pη) = τ₀⁻¹𝔞(η)`, `B((P - 𝖱)η) = 0`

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

/-- Helper `grpD_SS` (statement and use: see the module docstring). -/
theorem grpD_SS (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (V : HVF D.toSevenManifold 2) :
    S (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num)
      (O.star31 (O.gmap2 V)))) =
    toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) V)) := by
  have hcl : IsClosed {V : HVF D.toSevenManifold 2 | S (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion
      (by norm_num) (O.star31 (O.gmap2 V)))) =
      toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) V))} :=
    isClosed_eq (S.continuous.comp ((toL2 D 4).continuous.comp
      (((formSCP D.toSevenManifold 4).inclusion _).continuous.comp
        (O.star31.continuous.comp O.gmap2.continuous))))
      ((toL2 D 3).continuous.comp (O.gmap.continuous.comp
        ((vecSCP D.toSevenManifold).inclusion _).continuous))
  refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 2 V)
  rintro _ ⟨Z, hZ, rfl⟩
  have hg := grpD_smooth_gaugeMap Z hZ
  have hst : TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from fun x => starφ (D.φ x) three_add_four (D.gaugeMap Z x)) :=
    SolvOpsAux.isSmoothForm_starL D _ hg
  show S (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion _ (O.star31 (O.gmap2 (smV D.toSevenManifold 2 Z))))) =
    toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion _ (smV D.toSevenManifold 2 Z)))
  rw [O.gmap2_sm Z hZ, O.star31_sm _ hg, smH_incl (by norm_num) _ hst, smV_incl (by norm_num) Z hZ,
    O.gmap_sm Z hZ]
  show S (smL D 4 _) = smL D 3 _
  rw [hS _ hst]
  congr 2
  funext x
  exact grpD_star_star _ _

/-- Helper `grpD_B_P` (statement and use: see the module docstring). -/
theorem grpD_B_P (O : SolvOps D) (η : HF D.toSevenManifold 3 1) :
    O.B (O.P η, O.dP η) = D.τ₀⁻¹ • O.a η := by
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 | O.B (O.P η, O.dP η) = D.τ₀⁻¹ • O.a η} :=
    isClosed_eq (O.B.continuous.comp (O.P.continuous.prodMk O.dP.continuous))
      (O.a.continuous.const_smul D.τ₀⁻¹)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hw, rfl⟩
  have hP := isSmoothForm_P w hw
  show O.B (O.P (smH D.toSevenManifold 3 1 w), O.dP (smH D.toSevenManifold 3 1 w)) =
    D.τ₀⁻¹ • O.a (smH D.toSevenManifold 3 1 w)
  rw [O.P_sm w hw, O.dP_sm w hw, O.B_sm _ hP, noether_P D w hw, O.a_sm w hw]
  exact SolvOpsAux.smH_smul D.toSevenManifold 0 D.τ₀⁻¹ (aForm D w) (grpD_smooth_aForm w hw)

/-- Helper `grpD_B_sub` (statement and use: see the module docstring). -/
theorem grpD_B_sub (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0)
    (hd : ∀ f, O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (d41 f))
    (η : HF D.toSevenManifold 3 1) (V : HVF D.toSevenManifold 2) (f : HF D.toSevenManifold 4 1)
    (hf : f = O.star31 (O.gmap2 V))
    (hweak : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪toL2 D 3 (O.gmap ((vecSCP D.toSevenManifold).inclusion (by norm_num) V)),
        smL D 3 (D.gaugeMap Z)⟫ = ⟪toL2 D 1 (O.a η), smL D 1 (flatφ D.φ Z)⟫) :
    O.B (O.P η - (formSCP D.toSevenManifold 4).inclusion (by norm_num) f,
      O.dP η - d41 f) = 0 := by
  subst hf
  have e : (O.P η - (formSCP D.toSevenManifold 4).inclusion (by norm_num) (O.star31 (O.gmap2 V)),
      O.dP η - d41 (O.star31 (O.gmap2 V))) =
      (O.P η, O.dP η) - ((formSCP D.toSevenManifold 4).inclusion (by norm_num) (O.star31 (O.gmap2 V)), d41 (O.star31 (O.gmap2 V))) := rfl
  rw [e, map_sub, grpD_B_P]
  have hu : toL2 D 1 (D.τ₀⁻¹ • O.a η - O.B ((formSCP D.toSevenManifold 4).inclusion (by norm_num) (O.star31 (O.gmap2 V)), d41 (O.star31 (O.gmap2 V)))) = 0 := by
    refine grpD_eq_zero_of_flat _ (fun Z hZ => ?_)
    rw [map_sub, map_smul, inner_sub_left, real_inner_smul_left,
      grpD_key_B O S hS d41 hd (O.star31 (O.gmap2 V)) Z hZ, grpD_SS O S hS V, hweak Z hZ]
    ring
  exact (toL2 D 1).map_eq_zero_iff.1 hu

end Existence
end EinsteinSmallDiameter
