import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux8B
import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux4

/-!
# `index_nonneg_dirac1`, auxiliary file 9: the order-zero operators `T₁`, `T₂`

`ρ(V,u) = topRatio(n(V,u) ∧ dφ) = ρ₁(V) + ρ₂ u` with `ρ₁(V) = ⋆(ι_Vψ ∧ dφ)` (a smooth bundle map
`TM → Λ⁰`) and `ρ₂ u = r u`, `r = topRatio(φ ∧ dφ)`.  Their bounded extensions `T₁ : H⁰(TM) → H⁰`,
`T₂ : H⁰ → H⁰` (weak operators of order `0`) give `κ` in `SolvInstDiracFredAux10`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- `a ↦ a ∧ b` from `Λ³` to `Λ⁷`, for a fixed `4`-form `b`. -/
noncomputable def wedgeR34 (b : Alt 4) : Alt 3 →L[ℝ] Alt 7 :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun a => sdoCast44 (ContinuousAlternatingMap.wedge a b)
       map_add' := fun a a' => by
         rw [ContinuousAlternatingMap.wedge_add_left, map_add]
       map_smul' := fun c a => by
         rw [ContinuousAlternatingMap.wedge_smul_left, map_smul]
         rfl } : Alt 3 →ₗ[ℝ] Alt 7)

theorem wedgeR34_apply (b : Alt 4) (a : Alt 3) : wedgeR34 b a = sdoW44 a b := rfl

/-- `x ↦ ⋆(κ ∧ f)` is a smooth `0`-form for smooth `κ` (a `3`-form), `f` (a `4`-form). -/
theorem starTop_wedge_smooth (κ : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ ∞ κ) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x =>
      SolvOpsAux.starTopL D x (sdoW44 (atPoint (k := 3) κ x) (atPoint (k := 4) f x))) := by
  have h7 := SolvOpsAux.isSmoothForm_castDeg (show 3 + 4 = 7 from rfl) (hκ.wedge hf)
  have h0 := SolvOpsAux.isSmoothForm_starTopL D _ h7
  have e : (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x =>
      SolvOpsAux.starTopL D x (sdoW44 (atPoint (k := 3) κ x) (atPoint (k := 4) f x))) =
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => SolvOpsAux.starTopL D x
        (SolvOpsAux.castDeg (show 3 + 4 = 7 from rfl)
          ((TauCeti.RoughForm.wedge κ f : TauCeti.RoughForm 𝓘₇ D.M ℝ (3 + 4)) x))) := by
    funext x
    rw [sdoW44_eq_castDeg]
    have := SolvJetAux.ps_wedge_ev κ f x
    exact congrArg (fun t => SolvOpsAux.starTopL D x (SolvOpsAux.castDeg (show 3 + 4 = 7 from rfl) t))
      this.symm
  rw [e]
  exact h0

/-- `V ↦ ⋆(ι_Vψ ∧ dφ)`, the bundle map `TM → Λ⁰`. -/
noncomputable def rho1L (x : D.M) :
    TangentSpace 𝓘₇ x →L[ℝ] FormBundle D.toSevenManifold 0 x :=
  (SolvOpsAux.starTopL D x).comp
    ((wedgeR34 (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)).comp (sdoCLL 3 (Theta (D.φ x))))

theorem rho1L_apply (V : (x : D.M) → TangentSpace 𝓘₇ x) (x : D.M) :
    rho1L D x (V x) = SolvOpsAux.starTopL D x
      (sdoW44 ((Theta (atPoint (k := 3) D.φ x)).curryLeft (V x))
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)) := by
  have h : rho1L D x (V x) = SolvOpsAux.starTopL D x
      (((wedgeR34 (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)).comp
        (sdoCLL 3 (Theta (atPoint (k := 3) D.φ x)))) (V x)) :=
    ContinuousLinearMap.comp_apply _ _ _
  have h2 : (((wedgeR34 (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)).comp
        (sdoCLL 3 (Theta (atPoint (k := 3) D.φ x)))) (V x) : Alt 7) =
      sdoW44 ((Theta (atPoint (k := 3) D.φ x)).curryLeft (V x))
        (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x) := rfl
  rw [h, h2]

theorem rho1L_smooth (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho1L D x (V x)) := by
  have ha : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior V D.ψ) :=
    (SolvOpsAux.sdo_ψ_smooth D).interior hV
  have hd : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.φ) :=
    SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) D.smooth
  have h0 := starTop_wedge_smooth D _ _ ha hd
  have e : (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho1L D x (V x)) =
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => SolvOpsAux.starTopL D x
        (sdoW44 (atPoint (k := 3) (TauCeti.RoughForm.interior V D.ψ) x)
          (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x))) := by
    funext x
    rw [rho1L_apply]
    rfl
  rw [e]
  exact h0

/-- `r = topRatio(φ ∧ dφ)`. -/
noncomputable def rr (x : D.M) : ℝ := siaI D D.φ (TauCeti.mextDeriv D.φ) x

theorem rr_eq (x : D.M) : rr D x = (SolvOpsAux.starTopL D x
    (sdoW44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)) : Alt 0) 0 := by
  have h := GrpC.starφ_top_eq (D.φ x)
    (sdoW44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x))
  have hv : (0 : Fin 0 → E7) = ![] := Subsingleton.elim _ _
  have e : (SolvOpsAux.starTopL D x
    (sdoW44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)) : Alt 0) 0 =
      starφ (D.φ x) seven_add_zero
        (sdoW44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x)) ![] := by
    rw [← hv]; rfl
  rw [e, h]
  rfl

theorem rr_smooth : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (rr D) := by
  have hd : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.φ) :=
    SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) D.smooth
  have h0 := starTop_wedge_smooth D D.φ (TauCeti.mextDeriv D.φ) D.smooth hd
  let G : TauCeti.RoughForm 𝓘₇ D.M ℝ 0 := fun x => SolvOpsAux.starTopL D x
      (sdoW44 (atPoint (k := 3) D.φ x) (atPoint (k := 4) (TauCeti.mextDeriv D.φ) x))
  have h1 : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun x => (G x : Alt 0) 0) := by
    rw [← TauCeti.isSmoothForm_ofFunction_iff, ← TauCeti.RoughForm.eq_ofFunction G]
    exact h0
  have h2 : rr D = fun x => (G x : Alt 0) 0 := funext (rr_eq D)
  rw [h2]
  exact h1

/-- Multiplication by `r` on `Λ⁰`. -/
noncomputable def rho2L (x : D.M) : FormBundle D.toSevenManifold 0 x →L[ℝ] FormBundle D.toSevenManifold 0 x :=
  rr D x • ContinuousLinearMap.id ℝ _

theorem rho2L_apply (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 0) (x : D.M) :
    rho2L D x (w x) = rr D x • w x := rfl

theorem rho2L_smooth (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 0) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho2L D x (w x)) :=
  hw.fun_smul (rr_smooth D)

open SolvOpsAux in
theorem exists_T1 : ∃ T : HVF D.toSevenManifold 0 →L[ℝ] HF D.toSevenManifold 0 0,
    ∀ V, SmoothVF D.toSevenManifold V →
      T (smV _ 0 V) = smH _ 0 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho1L D x (V x)) := by
  have h : IsWeakOp 7 (CoordinateSpace 7) (FormFibre 0) (SmVF D.toSevenManifold)
      (SmF D.toSevenManifold 0) ((0 : ℕ) : ℝ)
      (fun V => (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho1L D x (V x))) := by
    refine (isWeakOp_pt (smoothHom_vec (D := D.toSevenManifold) (rho1L D)
      (rho1L_smooth D))).congr fun V _ => ?_
    funext x
    rfl
  exact exists_clm_vec h (by simp)

open SolvOpsAux in
theorem exists_T2 : ∃ T : HF D.toSevenManifold 0 0 →L[ℝ] HF D.toSevenManifold 0 0,
    ∀ w, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T (smH _ 0 0 w) = smH _ 0 0 (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => rho2L D x (w x)) := by
  have hA := smoothHom_form (D := D.toSevenManifold) (rho2L D) (rho2L_smooth D)
  obtain ⟨T, hT⟩ := exists_clm_form (D := D.toSevenManifold) (isWeakOp_pt hA)
    (s := 0) (s' := 0) (by norm_num)
  exact ⟨T, fun w hw => hT w hw⟩

end DiracSym
end Existence
end EinsteinSmallDiameter
