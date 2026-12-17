import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux8
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux1

/-!
# Helpers (9): `reg_v_step`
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

/-- `(𝔻⁽⁰⁾ w).1 = B(μ w, 0) - τ₀⁻¹ A₂(μ w)` for every pair `w ∈ H¹ × H¹`. -/
theorem dirac0_formula
    (A2 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (hA2 : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      A2 (smH D.toSevenManifold 4 0 w) = smH D.toSevenManifold 1 0 (fun x => sdoA2 D x (w x)))
    (w : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    (O.dirac 0 w).1 = O.B (O.mu w, 0) - D.τ₀⁻¹ • A2 (O.mu w) := by
  have h : (ContinuousLinearMap.fst ℝ _ _).comp (O.dirac 0) =
      O.B.comp ((O.mu).prod 0) - D.τ₀⁻¹ • A2.comp O.mu := by
    apply GrpC.clm_ext_smooth
    intro V u hV hu
    have hμ := sdo_muGen_smooth D V hV u hu
    have hP1 := sdoP1_smooth D _ hμ
    have hA2s := sdoA2_smooth D _ hμ
    have eL : (O.dirac 0 (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))).1 =
        smH D.toSevenManifold 1 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x)) := by
      rw [GrpC.dirac_eval O 0 V u hV hu]; simp
    have eB : O.B (O.mu (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)), 0) =
        smH D.toSevenManifold 1 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => sdoB1 D x (atPoint (k := 4) (muGen D.φ V u) x)) := by
      rw [GrpC.B_mu_dirac1_aux O, GrpC.dirac_eval O 1 V u hV hu]; simp
    have eA : A2 (O.mu (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))) =
        smH D.toSevenManifold 1 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => sdoA2 D x (atPoint (k := 4) (muGen D.φ V u) x)) := by
      rw [O.mu_sm V u hV hu]; exact hA2 _ hμ
    have hfun : (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => sdoB1 D x (atPoint (k := 4) (muGen D.φ V u) x)) =
        fun x => (1 : ℝ) • sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x) +
          D.τ₀⁻¹ • sdoA2 D x (atPoint (k := 4) (muGen D.φ V u) x) := by
      funext x
      rw [one_smul]
      exact sdoB1_eq x _
    have hlin := smH_lin D.toSevenManifold 0 1 D.τ₀⁻¹
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
        fun x => sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x))
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
        fun x => sdoA2 D x (atPoint (k := 4) (muGen D.φ V u) x)) hP1 hA2s
    show (O.dirac 0 _).1 = O.B (O.mu _, 0) - D.τ₀⁻¹ • A2 (O.mu _)
    have hlin' : smH D.toSevenManifold 1 0 (fun x =>
          (1 : ℝ) • sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x) +
            D.τ₀⁻¹ • sdoA2 D x (atPoint (k := 4) (muGen D.φ V u) x)) =
        (1 : ℝ) • smH D.toSevenManifold 1 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x)) +
          D.τ₀⁻¹ • smH D.toSevenManifold 1 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
          fun x => sdoA2 D x (atPoint (k := 4) (muGen D.φ V u) x)) := hlin
    rw [eL, eB, eA, hfun, hlin']
    simp
  exact congrArg (fun L => L w) h

/-- The two components of `(P - μ)` on `(x, v)` in terms of the smooth `f`. -/
theorem PTc_facts (x : XTH O) (v : VH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : repY O (PTc O x - muc O v) f) :
    O.P (XTH.val O x) = smH D.toSevenManifold 4 0 f + O.mu (VH.val O v) ∧
    O.dP (XTH.val O x) = smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f) := by
  obtain ⟨hfs, hfd⟩ := sub_components O x v
  have hfsm := hf.1
  have hdf : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv f) :=
    TauCeti.isSmoothForm_mextDeriv hfsm (by simp)
  refine ⟨?_, ?_⟩
  · have := hf.2
    rw [hfs] at this
    rw [← this]; abel
  · have hmem : O.d4 (YH.val O (PTc O x - muc O v)).fst =
        incl5 (YH.val O (PTc O x - muc O v)).snd := (show ↥(YS O) from (PTc O x - muc O v)).2
    rw [hf.2, hfd, O.d4_sm f hfsm] at hmem
    have h2 : incl5 (D := D) (smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f)) =
        smH D.toSevenManifold 5 (-1) (TauCeti.mextDeriv f) := smH_incl (by norm_num) _ hdf
    have h3 : incl5 (O.dP (XTH.val O x)) = incl5 (smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f)) :=
      hmem.symm.trans h2.symm
    apply (formSCP D.toSevenManifold 5).toDistribution_injective 0
    have := congrArg ((formSCP D.toSevenManifold 5).toDistribution (-1)) h3
    unfold incl5 at this
    rwa [(formSCP D.toSevenManifold 5).toDistribution_inclusion,
      (formSCP D.toSevenManifold 5).toDistribution_inclusion] at this

/-- One bootstrap step for `v`. -/
theorem reg_v_step_aux (x : XTH O) (v : VH O) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : repY O (PTc O x - muc O v) f) (k : ℕ)
    (hx : RegF (k : ℝ) (XTH.val O x)) :
    RegV ((k : ℝ) + 1) (VH.val O v).1 ∧ RegF ((k : ℝ) + 1) (VH.val O v).2 := by
  obtain ⟨A1, A2, Th, hA1, hA2, hTh⟩ := exists_a_ops (D := D)
  obtain ⟨hfst, hsnd⟩ := PTc_facts O x v f hf
  have hfsm := hf.1
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hdf : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv f) :=
    TauCeti.isSmoothForm_mextDeriv hfsm (by simp)
  have hτ : D.τ₀⁻¹ * D.τ₀ = 1 := inv_mul_cancel₀ D.τ₀_ne
  apply diracReg_zero O k (VH.val O v)
  · have hμeq : O.mu (VH.val O v) = O.P (XTH.val O x) - smH D.toSevenManifold 4 0 f := by
      rw [hfst]; abel
    have hB : O.B (O.mu (VH.val O v), 0) = D.τ₀⁻¹ • O.a (XTH.val O x) -
        smH D.toSevenManifold 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f)) := by
      have e : ((O.mu (VH.val O v), (0 : HF D.toSevenManifold 5 0)) :
          HF D.toSevenManifold 4 0 × HF D.toSevenManifold 5 0) =
          (O.P (XTH.val O x), O.dP (XTH.val O x)) -
            (smH D.toSevenManifold 4 0 f, smH D.toSevenManifold 5 0 (TauCeti.mextDeriv f)) := by
        refine Prod.ext ?_ ?_
        · exact hμeq
        · show (0 : HF D.toSevenManifold 5 0) = _ - _
          rw [hsnd]; simp
      rw [e, map_sub, grpD_B_P O (XTH.val O x), O.B_sm f hfsm]
    have key : (O.dirac 0 (VH.val O v)).1 =
        D.τ₀⁻¹ • A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XTH.val O x)) +
          D.τ₀⁻¹ • A2 (smH D.toSevenManifold 4 0 f) +
          A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) (XTH.val O x))) -
          smH D.toSevenManifold 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f)) := by
      rw [dirac0_formula O A2 hA2 (VH.val O v), hB,
        a_identity_of_spec O A1 A2 Th hA1 hA2 hTh (XTH.val O x), hfst, map_add]
      simp only [smul_add, smul_sub, smul_smul, hτ, one_smul]
      abel
    rw [key]
    have hι : RegF (k : ℝ) ((formSCP D.toSevenManifold 3).inclusion (by norm_num : (0 : ℝ) ≤ 1)
        (XTH.val O x)) := regF_incl _ hx
    have r1 := pt_regF (sdoA1 D) (sdoA1_smooth D) A1 hA1 _ hι
    have r3 := pt_regF (sdoA2 D) (sdoA2_smooth D) A2 hA2 _
      (pt_regF (dThetaL D) (isSmoothForm_dThetaL D) Th hTh _ hι)
    have r2 : RegF (k : ℝ) (A2 (smH D.toSevenManifold 4 0 f)) := by
      rw [hA2 f hfsm]; exact regF_sm _ hk0 _ (sdoA2_smooth D f hfsm)
    have r4 : RegF (k : ℝ) (smH D.toSevenManifold 1 0 (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f))) :=
      regF_sm _ hk0 _ (grpD_smooth_noether f hfsm)
    exact regF_sub (regF_add (regF_add (regF_smul _ r1) (regF_smul _ r2)) r3) r4
  · rw [GrpC.dirac_snd_aux O 0 (VH.val O v)]
    have hm : admMap O (VH.val O v) = 0 := LinearMap.mem_ker.mp (show ↥(VS O) from v).2
    have hm1 : O.dstar (VH.val O v).1 = 0 := congrArg Prod.fst hm
    rw [hm1]
    exact regF_zero _ hk0

end GrpF
end Existence
end EinsteinSmallDiameter
