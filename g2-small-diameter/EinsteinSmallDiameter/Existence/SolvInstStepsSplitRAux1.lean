import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDt
import EinsteinSmallDiameter.Existence.SolvInstBackOpJ

/-!
# Helpers 1: `⋆_φ`, `Θ'_φ` on `L²_φ` and `d : H¹(Λ⁴) → L²(Λ⁵)` (lemmas of `SolvInstStepsSplitR.lean`)

Proofs of `exists_starL2F`, `exists_thetaL2F`, `exists_d41` (stated there, proved here).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- Helper `grpD_innerKφ_star` (statement and use: see the module docstring). -/
theorem grpD_innerKφ_star (w : Alt 3) {k l : ℕ} (hkl : k + l = Module.finrank ℝ E7) (β β' : Alt k) :
    innerKφ w (starφ w hkl β) (starφ w hkl β') = innerKφ w β β' := by
  set A : E7 ≃L[ℝ] E7 := frame w with hA
  have key : ∀ x : Alt l, pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt (A : E7 →L[ℝ] E7) x) = x := by
    intro x
    rw [← pullAlt_comp]
    convert pullAlt_id x using 2
    ext v; simp
  unfold innerKφ starφ
  rw [← hA, key, key, L2FormsAux.altInnerK_eq, L2FormsAux.altInnerK_eq]
  exact G2.o7.alternatingFormInner_formHodgeStar _ _ _

/-- Helper `exists_starL2F'` (statement and use: see the module docstring). -/
theorem exists_starL2F' (D : G2Datum) : ∃ S : L2F D 4 →L[ℝ] L2F D 3,
    (∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x))) ∧
    ∀ u, ‖S u‖ = ‖u‖ := by
  have hA := SolvOpsAux.smoothHom_starLg D (a := 4) (b := 3) (by norm_num)
  obtain ⟨T, hT⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt hA) (s := 0) (s' := 0) (by norm_num)
  let S : L2F D 4 →L[ℝ] L2F D 3 :=
    ((toL2 D 3 : HF D.toSevenManifold 3 0 →L[ℝ] L2F D 3).comp T).comp
      ((toL2 D 4).symm : L2F D 4 →L[ℝ] HF D.toSevenManifold 4 0)
  have h1 : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)) := by
    intro w hw
    show toL2 D 3 (T ((toL2 D 4).symm (toL2 D 4 (smH D.toSevenManifold 4 0 w)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, hT w hw]
    rfl
  refine ⟨S, h1, fun u => ?_⟩
  have hcl : IsClosed {x : HF D.toSevenManifold 4 0 | ‖S (toL2 D 4 x)‖ = ‖toL2 D 4 x‖} :=
    isClosed_eq (continuous_norm.comp (S.continuous.comp (toL2 D 4).continuous))
      (continuous_norm.comp (toL2 D 4).continuous)
  have hmem := closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 0 ((toL2 D 4).symm u))
  · simpa using hmem
  · rintro _ ⟨w, hw, rfl⟩
    show ‖S (smL D 4 w)‖ = ‖smL D 4 w‖
    rw [h1 w hw]
    have hs : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => starφ (D.φ x) Models.four_add_three (w x)) :=
      SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) w hw
    have e := inner_smL D _ _ hs hs
    have e' := inner_smL D w w hw hw
    have hint : (∫ z, pairK D (fun x => starφ (D.φ x) Models.four_add_three (w x))
        (fun x => starφ (D.φ x) Models.four_add_three (w x)) z ∂Models.normVol D) =
        ∫ z, pairK D w w z ∂Models.normVol D := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      exact grpD_innerKφ_star _ _ _ _
    rw [hint, ← e'] at e
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at e
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e

/-- Helper `exists_thetaL2F'` (statement and use: see the module docstring). -/
theorem exists_thetaL2F' (D : G2Datum) : ∃ T : L2F D 3 →L[ℝ] L2F D 4,
    ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T (smL D 3 w) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) := by
  have hA := SolvOpsAux.smoothHom_form (D := D.toSevenManifold) (SolvOpsAux.dThetaL D)
    (SolvOpsAux.isSmoothForm_dThetaL D)
  obtain ⟨T, hT⟩ := SolvOpsAux.exists_clm_form (D := D.toSevenManifold)
    (SolvOpsAux.isWeakOp_pt hA) (s := 0) (s' := 0) (by norm_num)
  refine ⟨((toL2 D 4 : HF D.toSevenManifold 4 0 →L[ℝ] L2F D 4).comp T).comp
    ((toL2 D 3).symm : L2F D 3 →L[ℝ] HF D.toSevenManifold 3 0), fun w hw => ?_⟩
  show toL2 D 4 (T ((toL2 D 3).symm (toL2 D 3 (smH D.toSevenManifold 3 0 w)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, hT w hw]
  rfl


variable {D : G2Datum} (O : SolvOps D)

/-- Helper `exists_d41'` (statement and use: see the module docstring). -/
theorem exists_d41' : ∃ d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0, ∀ f,
    O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (d41 f) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  have hd := SolvOpsAux.isWeakOp_d (D := D.toSevenManifold) o (k := 4) (by norm_num)
  obtain ⟨T, hT⟩ := SolvOpsAux.exists_clm_form hd (s := 1) (s' := 0) (by norm_num)
  refine ⟨T, fun f => ?_⟩
  have hcl : IsClosed {f : HF D.toSevenManifold 4 1 |
      O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (T f)} :=
    isClosed_eq (O.d4.continuous.comp ((formSCP D.toSevenManifold 4).inclusion _).continuous)
      ((incl5 (D := D)).continuous.comp T.continuous)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 1 f)
  rintro _ ⟨w, hw, rfl⟩
  show O.d4 ((formSCP D.toSevenManifold 4).inclusion _ (smH _ 4 1 w)) = incl5 (T (smH _ 4 1 w))
  rw [smH_incl (by norm_num) w hw, O.d4_sm w hw, hT w hw]
  exact (smH_incl (by norm_num) _ (SolvOpsAux.isSmoothForm_mextDeriv' hw)).symm

end Existence
end EinsteinSmallDiameter
