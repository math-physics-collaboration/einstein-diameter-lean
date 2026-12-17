import EinsteinSmallDiameter.Existence.SolvInstStepsSplitAux7

/-!
# Helpers (8): `reg_v_step`, assembly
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

/-- Regularity of a scalar multiple. -/
theorem regF_smul {D : SevenManifold} {k : ℕ} {r s : ℝ} (c : ℝ) {u : HF D k r}
    (hu : RegF s u) : RegF s (c • u) := by
  obtain ⟨h, u', hu'⟩ := hu
  exact ⟨h, c • u', by rw [map_smul, hu']⟩

/-- Regularity of a difference. -/
theorem regF_sub {D : SevenManifold} {k : ℕ} {r s : ℝ} {u w : HF D k r}
    (hu : RegF s u) (hw : RegF s w) : RegF s (u - w) := by
  obtain ⟨h, u', hu'⟩ := hu
  obtain ⟨_, w', hw'⟩ := hw
  exact ⟨h, u' - w', by rw [map_sub, hu', hw']⟩

/-- Regularity of `u ∈ H^r` gives regularity of its image in a lower space. -/
theorem regF_incl {D : SevenManifold} {k : ℕ} {r r' s : ℝ} (hr : r' ≤ r) {u : HF D k r}
    (hu : RegF s u) : RegF s ((formSCP D k).inclusion hr u) := by
  obtain ⟨h, u', hu'⟩ := hu
  refine ⟨hr.trans h, u', ?_⟩
  rw [← hu', (formSCP D k).inclusion_inclusion]

/-- A pointwise operator commutes with the inclusions of Sobolev orders. -/
theorem pt_compat {D : SevenManifold} {a b : ℕ} {r s : ℝ} (hrs : r ≤ s)
    (A : TauCeti.RoughForm 𝓘₇ D.M ℝ a → TauCeti.RoughForm 𝓘₇ D.M ℝ b)
    (hA : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → TauCeti.IsSmoothForm 𝓘₇ ∞ (A w))
    (Tr : HF D a r →L[ℝ] HF D b r) (Ts : HF D a s →L[ℝ] HF D b s)
    (hTr : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → Tr (smH D a r w) = smH D b r (A w))
    (hTs : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w → Ts (smH D a s w) = smH D b s (A w))
    (u : HF D a s) :
    (formSCP D b).inclusion hrs (Ts u) = Tr ((formSCP D a).inclusion hrs u) := by
  have hcl : IsClosed {u : HF D a s | (formSCP D b).inclusion hrs (Ts u) =
      Tr ((formSCP D a).inclusion hrs u)} :=
    isClosed_eq (((formSCP D b).inclusion hrs).continuous.comp Ts.continuous)
      (Tr.continuous.comp ((formSCP D a).inclusion hrs).continuous)
  refine closure_minimal ?_ hcl (smH_dense D a s u)
  rintro _ ⟨w, hw, rfl⟩
  show (formSCP D b).inclusion hrs (Ts (smH D a s w)) =
    Tr ((formSCP D a).inclusion hrs (smH D a s w))
  rw [hTs w hw, smH_incl hrs _ (hA w hw), smH_incl hrs w hw, hTr w hw]

/-- A pointwise smooth operator preserves regularity of every order. -/
theorem pt_regF {a b : ℕ} (A : (x : D.M) → FormBundle D.toSevenManifold a x →L[ℝ] FormBundle D.toSevenManifold b x)
    (hA : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ a, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ b from fun x => A x (w x)))
    (T0 : HF D.toSevenManifold a 0 →L[ℝ] HF D.toSevenManifold b 0)
    (hT0 : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T0 (smH D.toSevenManifold a 0 w) = smH D.toSevenManifold b 0 (fun x => A x (w x)))
    {k : ℕ} (u : HF D.toSevenManifold a 0) (hu : RegF (k : ℝ) u) : RegF (k : ℝ) (T0 u) := by
  obtain ⟨hk, u', hu'⟩ := hu
  obtain ⟨Tk, hTk⟩ := exists_clm_form (D := D.toSevenManifold)
    (isWeakOp_pt (smoothHom_form A hA)) (s := (k : ℝ)) (s' := (k : ℝ)) (by norm_num)
  refine ⟨hk, Tk u', ?_⟩
  rw [← hu']
  exact pt_compat hk (fun w => fun x => A x (w x)) hA T0 Tk hT0 hTk u'

/-- The pointwise operators `A₁`, `A₂`, `Θ'` of `𝔞` on `H⁰`, with their specifications. -/
theorem exists_a_ops :
    ∃ (A1 : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 1 0)
      (A2 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 1 0)
      (Th : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 4 0),
      (∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        A1 (smH D.toSevenManifold 3 0 w) = smH D.toSevenManifold 1 0 (fun x => sdoA1 D x (w x))) ∧
      (∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        A2 (smH D.toSevenManifold 4 0 w) = smH D.toSevenManifold 1 0 (fun x => sdoA2 D x (w x))) ∧
      (∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        Th (smH D.toSevenManifold 3 0 w) = smH D.toSevenManifold 4 0 (fun x => dThetaL D x (w x))) := by
  obtain ⟨A1, hA1⟩ := exists_clm_form (D := D.toSevenManifold)
    (isWeakOp_pt (smoothHom_form (sdoA1 D) (sdoA1_smooth D))) (s := 0) (s' := 0) (by norm_num)
  obtain ⟨A2, hA2⟩ := exists_clm_form (D := D.toSevenManifold)
    (isWeakOp_pt (smoothHom_form (sdoA2 D) (sdoA2_smooth D))) (s := 0) (s' := 0) (by norm_num)
  obtain ⟨Th, hTh⟩ := exists_clm_form (D := D.toSevenManifold)
    (isWeakOp_pt (smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D))) (s := 0) (s' := 0)
    (by norm_num)
  exact ⟨A1, A2, Th, hA1, hA2, hTh⟩

/-- `𝔞 = A₁ι + A₂P + τ₀A₂Θ'ι` on `H¹` (copy of `grpD_a_identity`, with the operators
fixed by their specifications). -/
theorem a_identity_of_spec
    (A1 : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (A2 : HF D.toSevenManifold 4 0 →L[ℝ] HF D.toSevenManifold 1 0)
    (Th : HF D.toSevenManifold 3 0 →L[ℝ] HF D.toSevenManifold 4 0)
    (hA1 : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      A1 (smH D.toSevenManifold 3 0 w) = smH D.toSevenManifold 1 0 (fun x => sdoA1 D x (w x)))
    (hA2 : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      A2 (smH D.toSevenManifold 4 0 w) = smH D.toSevenManifold 1 0 (fun x => sdoA2 D x (w x)))
    (hTh : ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      Th (smH D.toSevenManifold 3 0 w) = smH D.toSevenManifold 4 0 (fun x => dThetaL D x (w x)))
    (η : HF D.toSevenManifold 3 1) :
    O.a η = A1 ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η) + A2 (O.P η) +
      D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion (by norm_num) η)) := by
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
  have hs1 := sdoA1_smooth D w hw
  have hs2 := sdoA2_smooth D (D.P w) hP
  have hTw := isSmoothForm_dThetaL D w hw
  have hs3 := sdoA2_smooth D (fun x => dThetaL D x (w x)) hTw
  show O.a (smH D.toSevenManifold 3 1 w) =
    A1 ((formSCP D.toSevenManifold 3).inclusion _ (smH D.toSevenManifold 3 1 w)) +
      A2 (O.P (smH D.toSevenManifold 3 1 w)) +
      D.τ₀ • A2 (Th ((formSCP D.toSevenManifold 3).inclusion _ (smH D.toSevenManifold 3 1 w)))
  have a1 := hA1 w hw
  have a2 := hA2 (D.P w) hP
  have a3 := hA2 (fun x => dThetaL D x (w x)) hTw
  have t := hTh w hw
  rw [O.a_sm w hw, O.P_sm w hw, smH_incl (by norm_num) w hw, a1, t, a2, a3]
  have hfun : aForm D w = fun x =>
      ((sdoA1 D x (w x) + sdoA2 D x (D.P w x)) +
        D.τ₀ • sdoA2 D x (dThetaL D x (w x))) := by
    funext x
    have e1 := sdo_aForm_eq D w x
    let d : FormBundle D.toSevenManifold 4 x := atPoint (k := 4) (TauCeti.mextDeriv w) x
    let Pw : FormBundle D.toSevenManifold 4 x := D.P w x
    let th : FormBundle D.toSevenManifold 4 x := dThetaL D x (w x)
    have key : d = Pw + D.τ₀ • th := by
      have hP' : Pw = d - D.τ₀ • th := rfl
      rw [hP']; abel
    have e1' : aForm D w x = sdoA1 D x (w x) + sdoA2 D x d := e1
    rw [e1', key, map_add, map_smul]
    exact (add_assoc _ _ _).symm
  have h12 := smH_add D.toSevenManifold 0
    (fun x => sdoA1 D x (w x)) (fun x => sdoA2 D x (D.P w x)) hs1 hs2
  have h3 := smH_smul D.toSevenManifold 0 D.τ₀
    (fun x => sdoA2 D x (dThetaL D x (w x))) hs3
  have h123 := smH_add D.toSevenManifold 0
    (fun x => sdoA1 D x (w x) + sdoA2 D x (D.P w x))
    (fun x => D.τ₀ • sdoA2 D x (dThetaL D x (w x))) (hs1.add hs2) (hs3.smul D.τ₀)
  rw [hfun]
  exact h123.trans (congrArg₂ (· + ·) h12 h3)

end GrpF
end Existence
end EinsteinSmallDiameter
