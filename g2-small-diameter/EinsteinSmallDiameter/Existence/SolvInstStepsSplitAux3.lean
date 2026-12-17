import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux1
import EinsteinSmallDiameter.Existence.SolvInstOpsAux7

/-!
# Helpers (3): `reg_eta_step`

`mu_clm_gen`: `μ` maps `H^s → H^{s'}` for `s' + 1 ≤ s`, compatible with `smH`; `mu_gain`: `μ` of a
class of regularity `k + 1` has regularity `k`. `reg_eta_step_aux`.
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

open SolvOpsAux

variable {D : G2Datum} (O : SolvOps D)

/-- Inclusion of classes of smooth vector fields (copy of `smV_incl`). -/
theorem smV_incl_f {D : SevenManifold} {s r : ℝ} (hrs : r ≤ s) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : SmoothVF D V) : (vecSCP D).inclusion hrs (smV D s V) = smV D r V := by
  have h1 := memSobolev_ofVF' V hV s
  have h2 := memSobolev_ofVF' V hV r
  unfold smV
  rw [dif_pos h1, dif_pos h2]
  exact (vecSCP D).inclusion_ofMemSobolev hrs h1

/-- `μ` as a bounded operator `H^s → H^{s'}` (`s' + 1 ≤ s`), compatible with `smH`. -/
theorem mu_clm_gen (s s' : ℝ) (hs : s' + 1 ≤ s) :
    ∃ T : HVF D.toSevenManifold s × HF D.toSevenManifold 0 s →L[ℝ] HF D.toSevenManifold 4 s',
      ∀ V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
        T (smV _ s V, smH _ 0 s (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = smH _ 4 s' (muGen D.φ V u) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T1, hT1⟩ := exists_clm_vec (isWeakOp_muVec D o) (s := s) (s' := s') (by simpa using hs)
  obtain ⟨T2, hT2⟩ := exists_clm_form (isWeakOp_muFun D o) (s := s) (s' := s') (by simpa using hs)
  refine ⟨T1.coprod T2, fun V u hV hu => ?_⟩
  have hu0 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have ha : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V D.ψ) :=
    (sdo_ψ_smooth D).interior hV
  have hb : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from
      fun x => scalL D x (TauCeti.RoughForm.ofFunction 𝓘₇ u x)) :=
    isSmoothForm_scalL D _ hu0
  rw [ContinuousLinearMap.coprod_apply, hT1 V hV, hT2 _ hu0]
  have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from
      TauCeti.mextDeriv (fun x => intL D D.ψ x (V x))) :=
    isSmoothForm_mextDeriv' (D := D.toSevenManifold) ha
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 4 from
      TauCeti.mextDeriv (fun x => scalL D x (TauCeti.RoughForm.ofFunction 𝓘₇ u x))) :=
    isSmoothForm_mextDeriv' (D := D.toSevenManifold) hb
  have hsum := smH_add D.toSevenManifold (k := 4) s' _ _ h1 h2
  refine hsum.symm.trans ?_
  refine congrArg (smH D.toSevenManifold 4 s') (funext fun x => ?_)
  exact (congrFun (sdo_muGen_eq D V u ha hu) x).symm

/-- `μ` gains: a pair of regularity `k + 1` has `μ` of regularity `k`. -/
theorem mu_gain (k : ℕ) (V' : HVF D.toSevenManifold ((k : ℝ) + 1))
    (u' : HF D.toSevenManifold 0 ((k : ℝ) + 1)) :
    RegF (k : ℝ) (O.mu ((vecSCP D.toSevenManifold).inclusion (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) V',
      (formSCP D.toSevenManifold 0).inclusion (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]) u')) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h0 : (0 : ℝ) ≤ (k : ℝ) := hk0
  obtain ⟨T, hT⟩ := mu_clm_gen (D := D) ((k : ℝ) + 1) (k : ℝ) le_rfl
  refine ⟨h0, T (V', u'), ?_⟩
  have hcl : IsClosed {p : HVF D.toSevenManifold ((k : ℝ) + 1) × HF D.toSevenManifold 0 ((k : ℝ) + 1) |
      (formSCP D.toSevenManifold 4).inclusion h0 (T p) =
        O.mu ((vecSCP D.toSevenManifold).inclusion h1 p.1,
          (formSCP D.toSevenManifold 0).inclusion h1 p.2)} := by
    refine isClosed_eq ?_ ?_
    · exact ((formSCP D.toSevenManifold 4).inclusion h0).continuous.comp T.continuous
    · exact O.mu.continuous.comp
        ((((vecSCP D.toSevenManifold).inclusion h1).continuous.comp continuous_fst).prodMk
          (((formSCP D.toSevenManifold 0).inclusion h1).continuous.comp continuous_snd))
  have hsub : (closure {x | ∃ V, SmoothVF D.toSevenManifold V ∧ smV D.toSevenManifold _ V = x}) ×ˢ
      (closure {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
        smH D.toSevenManifold 0 ((k : ℝ) + 1) (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x}) ⊆
      {p | (formSCP D.toSevenManifold 4).inclusion h0 (T p) =
        O.mu ((vecSCP D.toSevenManifold).inclusion h1 p.1,
          (formSCP D.toSevenManifold 0).inclusion h1 p.2)} := by
    rw [← closure_prod_eq]
    refine closure_minimal ?_ hcl
    rintro ⟨_, _⟩ ⟨⟨V, hV, rfl⟩, ⟨f, hf, rfl⟩⟩
    have hf0 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ f) :=
      TauCeti.isSmoothForm_ofFunction_iff.2 hf
    show (formSCP D.toSevenManifold 4).inclusion h0
        (T (smV _ ((k : ℝ) + 1) V, smH _ 0 ((k : ℝ) + 1) (TauCeti.RoughForm.ofFunction 𝓘₇ f))) =
      O.mu ((vecSCP D.toSevenManifold).inclusion h1 (smV _ ((k : ℝ) + 1) V),
        (formSCP D.toSevenManifold 0).inclusion h1
          (smH _ 0 ((k : ℝ) + 1) (TauCeti.RoughForm.ofFunction 𝓘₇ f)))
    rw [hT V f hV hf, smV_incl_f h1 V hV, smH_incl h1 _ hf0, O.mu_sm V f hV hf]
    have hmu : TauCeti.IsSmoothForm 𝓘₇ ∞ (muGen D.φ V f) := by
      have ha : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V D.ψ) :=
        (sdo_ψ_smooth D).interior hV
      rw [sdo_muGen_eq D V f ha hf]
      exact (isSmoothForm_mextDeriv' (D := D.toSevenManifold) ha).add
        (isSmoothForm_mextDeriv' (D := D.toSevenManifold) (D.smooth.fun_smul hf))
    exact smH_incl h0 _ hmu
  exact (hsub (a := (V', u')) ⟨smV_dense _ _ V', smFun_dense _ _ u'⟩)

end GrpF
end Existence
end EinsteinSmallDiameter
