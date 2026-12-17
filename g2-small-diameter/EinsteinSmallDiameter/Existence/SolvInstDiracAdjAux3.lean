import EinsteinSmallDiameter.Existence.SolvInstDiracAdjAux2

/-!
# `exists_c_diracAdjReg`, auxiliary file 3: the primal Dirac pair operator `qDom : DomB → WuB`

`qDom s (V, u) = (𝔻⁽ˢ⁾(V,u), d*V♭)` as a first order operator on sections of `TM ×ᵇ Λ⁰` with values in
`Λ¹ ×ᵇ Λ⁰`, its membership in `differentialOperators … 1`, its principal symbol and the bijectivity of
the symbol under injectivity of the stacked symbol (`hI` of `dg_hreg`; square system).
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracAdj

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux GGR

variable (D : G2Datum) (s : ℝ)

/-- `V ↦ E_s d(ι_Vψ)`. -/
noncomputable def QA : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ :=
  ptSec (smoothHom_diracL D s) ∘ₗ dSec D.toSevenManifold 3 ∘ₗ
    ptSec (smoothHom_intL D D.ψ (sdo_ψ_smooth D))

/-- `u ↦ E_s d(uφ)`. -/
noncomputable def QB : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0, FormBundle D.toSevenManifold 0⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ :=
  ptSec (smoothHom_diracL D s) ∘ₗ dSec D.toSevenManifold 3 ∘ₗ
    ptSec (smoothHom_form (scalL D) (isSmoothForm_scalL D))

/-- `V ↦ d* V♭`. -/
noncomputable def QC : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0, FormBundle D.toSevenManifold 0⟯ :=
  ptSec (smoothHom_form (negStarL70 D) (isSmoothForm_negStarL70 D)) ∘ₗ dSec D.toSevenManifold 6 ∘ₗ
    ptSec (pairAbs_comp (smoothHom_flatL D) (smoothHom_form (starL16 D) (isSmoothForm_starL16 D)))

theorem QA_mem : QA D s ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem _)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 3) (ptSec_mem _))

theorem QB_mem : QB D s ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0, FormBundle D.toSevenManifold 0⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1, FormBundle D.toSevenManifold 1⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem _)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 3) (ptSec_mem _))

theorem QC_mem : QC D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0, FormBundle D.toSevenManifold 0⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem _)
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 6) (ptSec_mem _))

set_option maxHeartbeats 800000 in
theorem QA_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨QA D s, QA_mem D s⟩ ξ V = diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) := by
  unfold QA
  rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 3) _ (smoothHom_diracL D s) (QA_mem D s) x ξ]
  rfl

set_option maxHeartbeats 800000 in
theorem QB_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (u : FormBundle D.toSevenManifold 0 x) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨QB D s, QB_mem D s⟩ ξ u = diracL D s x (dSymb D 3 x ξ (scalL D x u)) := by
  unfold QB
  rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 3) _ (smoothHom_diracL D s) (QB_mem D s) x ξ]
  rfl

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem QC_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨QC D, QC_mem D⟩ ξ V = negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) := by
  unfold QC
  rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 6) _
    (smoothHom_form (negStarL70 D) (isSmoothForm_negStarL70 D)) (QC_mem D) x ξ]
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply]

/-- Projection `DomB → TM`. -/
theorem hFst : SmoothHom (V₁ := DomB D) (V₂ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) 7
    (CoordinateSpace 7 × FormFibre 0) (CoordinateSpace 7)
    (fun x => ContinuousLinearMap.fst ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (FormBundle D.toSevenManifold 0 x)) :=
  prodHom_fst (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0)

/-- Projection `DomB → Λ⁰`. -/
theorem hSnd : SmoothHom (V₁ := DomB D) (V₂ := FormBundle D.toSevenManifold 0) 7
    (CoordinateSpace 7 × FormFibre 0) (FormFibre 0)
    (fun x => ContinuousLinearMap.snd ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (FormBundle D.toSevenManifold 0 x)) :=
  prodHom_snd (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
    (V₂ := FormBundle D.toSevenManifold 0)

/-- Inclusion `Λ¹ → WuB`. -/
theorem hInl : SmoothHom (V₁ := FormBundle D.toSevenManifold 1) (V₂ := WuB D) 7
    (FormFibre 1) (FormFibre 1 × FormFibre 0)
    (fun x => ContinuousLinearMap.inl ℝ (FormBundle D.toSevenManifold 1 x)
      (FormBundle D.toSevenManifold 0 x)) :=
  prodHom_inl (V₁ := FormBundle D.toSevenManifold 1) (V₂ := FormBundle D.toSevenManifold 0)

/-- Inclusion `Λ⁰ → WuB`. -/
theorem hInr : SmoothHom (V₁ := FormBundle D.toSevenManifold 0) (V₂ := WuB D) 7
    (FormFibre 0) (FormFibre 1 × FormFibre 0)
    (fun x => ContinuousLinearMap.inr ℝ (FormBundle D.toSevenManifold 1 x)
      (FormBundle D.toSevenManifold 0 x)) :=
  prodHom_inr (V₁ := FormBundle D.toSevenManifold 1) (V₂ := FormBundle D.toSevenManifold 0)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
/-- The primal Dirac pair operator `(V, u) ↦ (𝔻⁽ˢ⁾(V,u), d*V♭)` on `TM ×ᵇ Λ⁰ → Λ¹ ×ᵇ Λ⁰`. -/
noncomputable def qDom : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7 × FormFibre 0, DomB D⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1 × FormFibre 0, WuB D⟯ :=
  ptSec (hInl D) ∘ₗ QA D s ∘ₗ ptSec (hFst D) +
    ptSec (hInl D) ∘ₗ QB D s ∘ₗ ptSec (hSnd D) +
    ptSec (hInr D) ∘ₗ QC D ∘ₗ ptSec (hFst D)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem qDom_mem : qDom D s ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7 × FormFibre 0, DomB D⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1 × FormFibre 0, WuB D⟯ 1 :=
  add_mem (add_mem
    (comp_mem_differentialOperators (ptSec_mem (hInl D))
      (comp_mem_differentialOperators (QA_mem D s) (ptSec_mem (hFst D))))
    (comp_mem_differentialOperators (ptSec_mem (hInl D))
      (comp_mem_differentialOperators (QB_mem D s) (ptSec_mem (hSnd D)))))
    (comp_mem_differentialOperators (ptSec_mem (hInr D))
      (comp_mem_differentialOperators (QC_mem D) (ptSec_mem (hFst D))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 1600000 in
theorem qDom_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ)
    (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨qDom D s, qDom_mem D s⟩ ξ (V, u) =
    (diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) + diracL D s x (dSymb D 3 x ξ (scalL D x u)),
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V)))) := by
  have h1 := comp_mem_differentialOperators (ptSec_mem (hInl D))
    (comp_mem_differentialOperators (QA_mem D s) (ptSec_mem (hFst D)))
  have h2 := comp_mem_differentialOperators (ptSec_mem (hInl D))
    (comp_mem_differentialOperators (QB_mem D s) (ptSec_mem (hSnd D)))
  have h3 := comp_mem_differentialOperators (ptSec_mem (hInr D))
    (comp_mem_differentialOperators (QC_mem D) (ptSec_mem (hFst D)))
  rw [show (⟨qDom D s, qDom_mem D s⟩ : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7 × FormFibre 0, DomB D⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 1 × FormFibre 0, WuB D⟯ 1) =
    (⟨_, h1⟩ + ⟨_, h2⟩) + ⟨_, h3⟩ from rfl]
  rw [sectionPrincipalSymbol_add, sectionPrincipalSymbol_add,
    symbol_ptSec_conj (n := 7) (QA_mem D s) (hFst D) (hInl D) h1 x ξ,
    symbol_ptSec_conj (n := 7) (QB_mem D s) (hSnd D) (hInl D) h2 x ξ,
    symbol_ptSec_conj (n := 7) (QC_mem D) (hFst D) (hInr D) h3 x ξ]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, QA_symb, QB_symb, QC_symb]
  ext <;> simp

/-- `dim Λ¹ = dim TM` on each fibre (through `♭`). -/
theorem finrank_form1_eq (x : D.M) :
    Module.finrank ℝ (FormBundle D.toSevenManifold 1 x) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :=
  (LinearEquiv.ofBijective (flatL D x).toLinearMap (flatL_bijective D x)).finrank_eq.symm

set_option maxHeartbeats 1600000 in
/-- The principal symbol of `qDom` is bijective at nonzero covectors (square system, injective by `hI`). -/
theorem qDom_symb_bij
    (hI : ∀ (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ), ξ ≠ 0 →
      ∀ (V : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) (u : FormBundle D.toSevenManifold 0 x),
      diracL D s x (dSymb D 3 x ξ (intL D D.ψ x V)) +
        diracL D s x (dSymb D 3 x ξ (scalL D x u)) = 0 →
      negStarL70 D x (dSymb D 6 x ξ (starL16 D x (flatL D x V))) = 0 → V = 0 ∧ u = 0)
    (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) (hξ : ξ ≠ 0) :
    Function.Bijective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7)
      BoundarylessManifold.isInteriorPoint ⟨qDom D s, qDom_mem D s⟩ ξ) := by
  have hinj : Function.Injective (sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7)
      BoundarylessManifold.isInteriorPoint ⟨qDom D s, qDom_mem D s⟩ ξ) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨V, u⟩ h
    rw [qDom_symb] at h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    obtain ⟨hV, hu⟩ := hI x ξ hξ V u h1 h2
    rw [hV, hu]; rfl
  refine ⟨hinj, ?_⟩
  have hfin : Module.finrank ℝ ((DomB D) x) = Module.finrank ℝ ((WuB D) x) := by
    show Module.finrank ℝ (TangentSpace 𝓘(ℝ, CoordinateSpace 7) x × FormBundle D.toSevenManifold 0 x) =
      Module.finrank ℝ (FormBundle D.toSevenManifold 1 x × FormBundle D.toSevenManifold 0 x)
    rw [Module.finrank_prod, Module.finrank_prod, finrank_form1_eq]
  exact surj_aux (V := (DomB D) x) (W := (WuB D) x) _ hinj hfin

end DiracAdj
end Existence
end EinsteinSmallDiameter
