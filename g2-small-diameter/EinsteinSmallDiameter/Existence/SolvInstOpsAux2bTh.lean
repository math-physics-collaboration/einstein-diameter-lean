import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.SolvInstOpsAux
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bNu
import EinsteinSmallDiameter.Existence.SolvInstOpsAux2bW

/-!
# Proofs of `exists_nu` and `exists_theta` (helpers of `SolvInstOpsAux2.lean`)

With the generic helpers `SolvInstOpsAux2bNu` (top forms <-> densities) and `SolvInstOpsAux2bW`
(`castDeg`, `wpair`, `stokes_pair`, `wpair_nondeg`): `exists_nu_pf` is the density isomorphism of
top forms, `thetaMap` the wedge-pairing identification `Lambda^a -> (Lambda^b)* (x) |Lambda|`,
with smoothness (`thetaMap_smooth`), bijectivity (`thetaMap_bijective`: injective by
`wpair_nondeg`, then a dimension count) and the Stokes identity (`thetaMap_stokes`).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : SevenManifold}

/-- **Proof of `exists_nu`.** The density isomorphism of top forms (`nuH` with `m = 7`). -/
theorem exists_nu_pf (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    ∃ ν : (x : D.M) → FormBundle D 7 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x,
      SmoothHom 7 (FormFibre 7) ℝ ν ∧ (∀ x, Function.Bijective (ν x)) ∧
      ∀ γ : TauCeti.RoughForm 𝓘₇ D.M ℝ 7, TauCeti.IsSmoothForm 𝓘₇ ∞ γ →
        TauCeti.integralDensity (fun x => ν x (γ x)) = TauCeti.integralTopForm o γ := by
  have _i1 : IsManifold 𝓘(ℝ, CoordinateSpace 7) ∞ D.M := inferInstance
  let o' : TauCeti.Manifold.Orientation 𝓘(ℝ, CoordinateSpace 7) D.M (Fin 7) := o
  obtain ⟨ν, hb, hs, hi⟩ := nuH (E := CoordinateSpace 7) (I := 𝓘(ℝ, CoordinateSpace 7)) (M := D.M) 7
    (by simp [CoordinateSpace]) o'
  exact ⟨ν, smoothHom_of_forall ν fun u hu => hs u hu, hb, fun γ _ => hi γ⟩


/-- The chosen density isomorphism `ν`. -/
noncomputable def nuC (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    (x : D.M) → FormBundle D 7 x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x :=
  (exists_nu_pf o).choose

/-- `ν` is a smooth bundle map. -/
theorem nuC_smooth (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    SmoothHom 7 (FormFibre 7) ℝ (nuC o) := (exists_nu_pf o).choose_spec.1

/-- The integral of `ν γ` is the oriented integral of the smooth top form `γ`. -/
theorem nuC_int (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (γ : TauCeti.RoughForm 𝓘₇ D.M ℝ 7)
    (hγ : TauCeti.IsSmoothForm 𝓘₇ ∞ γ) :
    TauCeti.integralDensity (fun x => nuC o x (γ x)) = TauCeti.integralTopForm o γ :=
  (exists_nu_pf o).choose_spec.2.2 γ hγ

/-- `ν` is bijective on each fibre. -/
theorem nuC_bij (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (x : D.M) :
    Function.Bijective (nuC o x) := (exists_nu_pf o).choose_spec.2.1 x


/-- The pairing at a point: `ω ↦ ν (ω ∧ β)` (top form read through `castDeg`), linear in `ω`. -/
noncomputable def pairLin (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) {a b : ℕ} (h : b + a = 7)
    (x : D.M) (β : FormBundle D a x) :
    FormBundle D b x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x where
  toFun om := nuC o x (castDeg h (wpair om β))
  map_add' om om' := by
    simp only [wpair, ContinuousAlternatingMap.pairedWedge_add_left, castDeg_add, map_add]
  map_smul' c om := by
    simp only [wpair, ContinuousAlternatingMap.pairedWedge_smul_left, castDeg_smul, map_smul, RingHom.id_apply]


/-- The wedge-pairing identification `θ a b h : Λᵃ → (Λᵇ)* ⊗ |Λ|`, `β ↦ (ω ↦ ν (ω ∧ β))`. -/
noncomputable def thetaMap (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (a b : ℕ) (h : a + b = 7)
    (x : D.M) : FormBundle D a x →L[ℝ] TestBundle D b x :=
  LinearMap.toContinuousLinearMap (E := FormBundle D a x)
    { toFun := fun β => LinearMap.toContinuousLinearMap (E := FormBundle D b x)
        (pairLin o (show b + a = 7 by omega) x β)
      map_add' := fun β β' => by
        ext om
        simp only [LinearMap.coe_toContinuousLinearMap', pairLin, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.add_apply, wpair, ContinuousAlternatingMap.pairedWedge_add_right, castDeg_add, map_add]
      map_smul' := fun c β => by
        ext om
        simp only [LinearMap.coe_toContinuousLinearMap', pairLin, LinearMap.coe_mk, AddHom.coe_mk,
          ContinuousLinearMap.smul_apply, wpair, ContinuousAlternatingMap.pairedWedge_smul_right, castDeg_smul, map_smul,
          RingHom.id_apply] }

/-- Evaluation formula for `thetaMap`. -/
theorem thetaMap_apply (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (a b : ℕ) (h : a + b = 7)
    (x : D.M) (β : FormBundle D a x) (om : FormBundle D b x) :
    thetaMap o a b h x β om = nuC o x (castDeg (show b + a = 7 by omega) (wpair om β)) := rfl


/-- `castDeg` preserves vanishing. -/
theorem castDeg_eq_zero_iff {V : Type*} [AddCommMonoid V] [Module ℝ V] [TopologicalSpace V]
    {n n' : ℕ} (h : n = n') (γ : V [⋀^Fin n]→L[ℝ] ℝ) : castDeg h γ = 0 ↔ γ = 0 := by
  subst h; rfl

/-- The tangent space of a seven-manifold has dimension `7`. -/
theorem finrank_tangent7 (x : D.M) :
    Module.finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) = 7 := by
  show Module.finrank ℝ (CoordinateSpace 7) = 7
  simp [CoordinateSpace]

/-- `thetaMap` is injective on each fibre (nondegeneracy of the wedge pairing). -/
theorem thetaMap_injective (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (a b : ℕ)
    (h : a + b = 7) (x : D.M) : Function.Injective (thetaMap o a b h x) := by
  rw [injective_iff_map_eq_zero]
  intro β hβ
  by_contra hne
  obtain ⟨om, hom⟩ := wpair_nondeg a b (by rw [finrank_tangent7]; omega) β hne
  apply hom
  have h1 := congrArg (fun T => T om) hβ
  simp only [thetaMap_apply, ContinuousLinearMap.zero_apply] at h1
  have h2 : castDeg (show b + a = 7 by omega) (wpair om β) = 0 :=
    (nuC_bij o x).1 (by rw [h1, map_zero])
  exact (castDeg_eq_zero_iff _ _).1 h2


/-- The density fibre is one-dimensional (isomorphic to `Λ⁷` through `ν`). -/
theorem finrank_dens (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (x : D.M) :
    FiniteDimensional ℝ (DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) ∧
      Module.finrank ℝ (DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) = 1 := by
  let e : FormBundle D 7 x ≃ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x :=
    LinearEquiv.ofBijective (nuC o x : FormBundle D 7 x →ₗ[ℝ] _) (nuC_bij o x)
  have hb : Module.Basis (Fin 7) ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :=
    Module.finBasisOfFinrankEq ℝ _ (finrank_tangent7 x)
  have h1 : Module.finrank ℝ (FormBundle D 7 x) = 1 := Module.Basis.finrank_continuousAlternatingMap_eq_one hb
  exact ⟨LinearEquiv.finiteDimensional e, by rw [← e.finrank_eq, h1]⟩

/-- The test fibre is finite-dimensional. -/
theorem finite_test (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (x : D.M) (c : ℕ) :
    FiniteDimensional ℝ (TestBundle D c x) := by
  obtain ⟨hfd, -⟩ := finrank_dens o x
  haveI : FiniteDimensional ℝ (FormBundle D c x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :=
    Module.Finite.linearMap _ _ _ _
  exact LinearEquiv.finiteDimensional (LinearMap.toContinuousLinearMap (E := FormBundle D c x))

/-- The test fibre `(Λᶜ)* ⊗ |Λ|` has the dimension of `Λᶜ`. -/
theorem finrank_test (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (x : D.M) (c : ℕ) :
    Module.finrank ℝ (TestBundle D c x) = Module.finrank ℝ (FormBundle D c x) := by
  obtain ⟨hfd, hfr⟩ := finrank_dens o x
  let L : (FormBundle D c x →L[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) ≃ₗ[ℝ]
      (FormBundle D c x →ₗ[ℝ] DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) :=
    (LinearMap.toContinuousLinearMap (E := FormBundle D c x)).symm
  rw [L.finrank_eq, Module.finrank_linearMap, hfr, mul_one]

/-- Injectivity of `θ a b` gives `dim Λᵃ ≤ dim Λᵇ`. -/
theorem finrank_form_le (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (a b : ℕ)
    (h : a + b = 7) (x : D.M) :
    Module.finrank ℝ (FormBundle D a x) ≤ Module.finrank ℝ (FormBundle D b x) := by
  haveI := finite_test o x b
  rw [← finrank_test o x b]
  exact LinearMap.finrank_le_finrank_of_injective (thetaMap_injective o a b h x)

/-- Injective linear maps between finite-dimensional spaces of equal dimension are onto. -/
theorem surj_aux {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W) (hf : Function.Injective f)
    (h : Module.finrank ℝ V = Module.finrank ℝ W) : Function.Surjective f :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).1 hf

/-- `thetaMap` is bijective on each fibre. -/
theorem thetaMap_bijective (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (a b : ℕ)
    (h : a + b = 7) (x : D.M) : Function.Bijective (thetaMap o a b h x) := by
  refine ⟨thetaMap_injective o a b h x, ?_⟩
  haveI := finite_test o x b
  have heq : Module.finrank ℝ (FormBundle D a x) = Module.finrank ℝ (TestBundle D b x) :=
    (le_antisymm (finrank_form_le o a b h x) (finrank_form_le o b a (by omega) x)).trans
      (finrank_test o x b).symm
  exact surj_aux (V := FormBundle D a x) (W := TestBundle D b x) (thetaMap o a b h x).toLinearMap
    (thetaMap_injective o a b h x) heq

/-- `thetaMap` is a smooth bundle map. -/
theorem thetaMap_smooth (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (a b : ℕ) (h : a + b = 7) :
    SmoothHom (V₁ := FormBundle D a) (V₂ := TestBundle D b) 7 (FormFibre a)
      (FormFibre b →L[ℝ] ℝ) (thetaMap o a b h) := by
  refine smoothHom_of_forall _ fun β hβ => ?_
  refine (TauCeti.Manifold.contMDiff_hom_iff (fun x => thetaMap o a b h x (β x))).2 fun om hom => ?_
  have hγ : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 7 from
      fun x => castDeg (show b + a = 7 by omega) (wpair (om x) (β x))) :=
    isSmoothForm_castDeg _ ((show TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ b from fun x => om x) from hom).wedge
      (show TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ a from fun x => β x) from hβ))
  exact (nuC_smooth o).apply_mem hγ

/-- The integration by parts identity `∫ θ(β)(dw) = (-1)^(k+1) ∫ θ(dβ)(w)` (Stokes). -/
theorem thetaMap_stokes (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) (j k : ℕ) (h : j + k = 6)
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (β : TauCeti.RoughForm 𝓘₇ D.M ℝ j)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) (hβ : TauCeti.IsSmoothForm 𝓘₇ ∞ β) :
    TauCeti.integralDensity (fun x => thetaMap o j (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x)) =
      (-1 : ℝ) ^ (k + 1) *
        TauCeti.integralDensity (fun x => thetaMap o (j + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x)) := by
  have hdw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv w) :=
    TauCeti.isSmoothForm_mextDeriv hw (by simp)
  have hdβ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv β) :=
    TauCeti.isSmoothForm_mextDeriv hβ (by simp)
  have hγ1 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 7 from
      fun x => castDeg (show k + 1 + j = 7 by omega) (wpair (TauCeti.mextDeriv w x) (β x))) :=
    isSmoothForm_castDeg _ (hdw.wedge hβ)
  have hγ2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (show TauCeti.RoughForm 𝓘₇ D.M ℝ 7 from
      fun x => castDeg (show k + (j + 1) = 7 by omega) (wpair (w x) (TauCeti.mextDeriv β x))) :=
    isSmoothForm_castDeg _ (hw.wedge hdβ)
  have e1 : (fun x => thetaMap o j (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x)) =
      fun x => nuC o x ((show TauCeti.RoughForm 𝓘₇ D.M ℝ 7 from
        fun x => castDeg (show k + 1 + j = 7 by omega) (wpair (TauCeti.mextDeriv w x) (β x))) x) := rfl
  have e2 : (fun x => thetaMap o (j + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x)) =
      fun x => nuC o x ((show TauCeti.RoughForm 𝓘₇ D.M ℝ 7 from
        fun x => castDeg (show k + (j + 1) = 7 by omega) (wpair (w x) (TauCeti.mextDeriv β x))) x) := rfl
  rw [e1, e2, nuC_int o _ hγ1, nuC_int o _ hγ2]
  exact stokes_pair k j 7 (by omega) o hw hβ


/-- **`exists_theta`** (statement as in `SolvInstOpsAux2.lean`), proved from the parts above. -/
theorem exists_theta_pf (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    ∃ θ : (a b : ℕ) → a + b = 7 → (x : D.M) → FormBundle D a x →L[ℝ] TestBundle D b x,
      (∀ a b h, SmoothHom (V₁ := FormBundle D a) (V₂ := TestBundle D b) 7 (FormFibre a)
        (FormFibre b →L[ℝ] ℝ) (θ a b h)) ∧
      (∀ a b h x, Function.Bijective (θ a b h x)) ∧
      ∀ (j k : ℕ) (h : j + k = 6) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
        (β : TauCeti.RoughForm 𝓘₇ D.M ℝ j), TauCeti.IsSmoothForm 𝓘₇ ∞ w →
        TauCeti.IsSmoothForm 𝓘₇ ∞ β →
        TauCeti.integralDensity (fun x => θ j (k + 1) (by omega) x (β x) (TauCeti.mextDeriv w x)) =
          (-1 : ℝ) ^ (k + 1) *
            TauCeti.integralDensity (fun x => θ (j + 1) k (by omega) x (TauCeti.mextDeriv β x) (w x)) :=
  ⟨thetaMap o, thetaMap_smooth o, thetaMap_bijective o, thetaMap_stokes o⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
