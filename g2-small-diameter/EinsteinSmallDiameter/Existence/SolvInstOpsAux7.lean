import EinsteinSmallDiameter.Existence.SolvInstOpsAux6

/-!
# Derivations of `solvOps_mu` and `solvOps_dP`

Derived from the generic layer `SolvInstOpsAux.lean`/`SolvInstOpsAux2.lean` and the bridge lemma
`memSobolev_ofSection`.
* `solvOps_mu_derived`: `μ_φ(V,u) = d(ι_Vψ) + d(uφ)` as `coprod` of the weak operators
  `d ∘ intL ψ` (vector fields) and `d ∘ pt(u ↦ uφ)` (functions as `0`-forms);
* `solvOps_dP_derived`: `d(Pη) = -τ₀ d(Θ'η)` on smooth `η` (`d² = 0`), a weak operator of order `1`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-! ### `μ` -/

/-- `c ↦ c φ`, the bundle map `Λ⁰ → Λ³` (a function `u`, read as a `0`-form, goes to `u φ`). -/
noncomputable def scalL (x : D.M) :
    FormBundle D.toSevenManifold 0 x →L[ℝ] FormBundle D.toSevenManifold 3 x :=
  (ContinuousLinearMap.smulRight (ContinuousAlternatingMap.apply ℝ E7 ℝ (![] : Fin 0 → E7))
    (show Alt 3 from D.φ x) : Alt 0 →L[ℝ] Alt 3)

/-- `scalL` maps smooth `0`-forms to smooth `3`-forms. -/
theorem isSmoothForm_scalL (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 0) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from fun x => scalL D x (w x)) := by
  have e : w = TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => w x (![] : Fin 0 → E7)) := by
    funext x
    ext v
    rw [Subsingleton.elim v (![] : Fin 0 → E7)]
    rfl
  have hw' : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => w x (![] : Fin 0 → E7))) := e ▸ hw
  have hf : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun x => w x (![] : Fin 0 → E7)) :=
    TauCeti.isSmoothForm_ofFunction_iff.1 hw'
  exact D.smooth.fun_smul hf

/-- `V ↦ d(ι_V ψ)` has a weak form of order `0 + 1`. -/
theorem isWeakOp_muVec (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (CoordinateSpace 7) (FormFibre 4) (SmVF D.toSevenManifold) (SmF D.toSevenManifold 4)
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (fun V => TauCeti.mextDeriv (fun x => intL D D.ψ x (V x))) :=
  (isWeakOp_pt (smoothHom_intL D D.ψ (sdo_ψ_smooth D))).comp
    (isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num))

/-- `u ↦ d(u φ)` (on `0`-forms) has a weak form of order `0 + 1`. -/
theorem isWeakOp_muFun (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (FormFibre 0) (FormFibre 4) (SmF D.toSevenManifold 0) (SmF D.toSevenManifold 4)
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (fun w => TauCeti.mextDeriv (fun x => scalL D x (w x))) :=
  (isWeakOp_pt (smoothHom_form (scalL D) (isSmoothForm_scalL D))).comp
    (isWeakOp_d (D := D.toSevenManifold) o (k := 3) (by norm_num))

/-- The statement of `solvOps_mu`. -/
theorem solvOps_mu_derived : ∃ mu : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ]
    HF D.toSevenManifold 4 0, ∀ V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      mu (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = smH _ 4 0 (muGen D.φ V u) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T1, hT1⟩ := exists_clm_vec (isWeakOp_muVec D o) (s := 1) (s' := 0) (by norm_num)
  obtain ⟨T2, hT2⟩ := exists_clm_form (isWeakOp_muFun D o) (s := 1) (s' := 0) (by norm_num)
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
  have hsum := smH_add D.toSevenManifold (k := 4) 0 _ _ h1 h2
  refine hsum.symm.trans ?_
  refine congrArg (smH D.toSevenManifold 4 0) (funext fun x => ?_)
  exact (congrFun (sdo_muGen_eq D V u ha hu) x).symm

/-! ### `dP` -/

/-- `η ↦ d(P_φ η)` has a weak form of order `0 + 1`
(`-τ₀ • d ∘ pt(Θ')`, because `d² = 0`). -/
theorem isWeakOp_dP (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (FormFibre 3) (FormFibre 5) (SmF D.toSevenManifold 3) (SmF D.toSevenManifold 5)
      (((0 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) (fun w => TauCeti.mextDeriv (D.P w)) := by
  have h := (isWeakOp_pt (smoothHom_form (dThetaL D) (isSmoothForm_dThetaL D))).comp
    (isWeakOp_d (D := D.toSevenManifold) o (k := 4) (by norm_num))
  have h' := h.smul (-D.τ₀) (smF_smul (-D.τ₀))
  refine h'.congr fun w hw => ?_
  have hw' : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 3 from w) :=
    (mem_SmF_iff _).1 hw
  funext x
  exact (congrFun (sdo_dP_eq D w hw') x).symm

/-- The statement of `solvOps_dP`. -/
theorem solvOps_dP_derived : ∃ dP : HF D.toSevenManifold 3 1 →L[ℝ] HF D.toSevenManifold 5 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      dP (smH _ 3 1 w) = smH _ 5 0 (TauCeti.mextDeriv (D.P w)) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := exists_clm_form (isWeakOp_dP D o) (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
