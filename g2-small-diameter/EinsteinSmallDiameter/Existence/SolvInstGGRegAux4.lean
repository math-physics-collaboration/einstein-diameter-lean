import EinsteinSmallDiameter.Existence.SolvInstGGRegAux3

/-!
# `gg_reg`, auxiliary file 4: the primal operator `𝔤` and the distributional identity

* `ggQ`: `Z ↦ d(ι_Zφ) + ι_Z dφ` as a first order operator on sections of `TM`, with `ggQ Z = 𝔤 Z` pointwise
  and symbol equal to the symbol of `explT_gmap`.
* `ggr_dist_id`: for a weak solution `⟪𝔤W, 𝔤Z⟫ = ⟪a, Z♭⟫`, the distribution `(T_W ∘ 𝔤ᵗ) ∘ B` (`B = ψ ∘ 𝔤 ∘ J⁻¹`)
  equals `T_a ∘ M` with `M` a pointwise smooth bundle map, hence is `H⁰`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GGR

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

theorem ggr_hI3 : SmoothHom 7 (FormFibre 3) (FormFibre 3)
    (fun x => ContinuousLinearMap.id ℝ (FormBundle D.toSevenManifold 3 x)) :=
  smoothHom_of_forall _ fun u hu => hu

theorem ggr_hK : SmoothHom 7 (CoordinateSpace 7) (FormFibre 3) (intL D (TauCeti.mextDeriv D.φ)) :=
  smoothHom_intL D (TauCeti.mextDeriv D.φ) (isSmoothForm_mextDeriv' D.smooth)

/-- The `d ∘ ι` part of `𝔤`. -/
noncomputable def ggQ1 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ :=
  ptSec (ggr_hI3 D) ∘ₗ dSec D.toSevenManifold 2 ∘ₗ ptSec (smoothHom_intL D D.φ D.smooth)

theorem ggQ1_mem : ggQ1 D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ 1 :=
  comp_mem_differentialOperators (ptSec_mem (ggr_hI3 D))
    (comp_mem_differentialOperators (dSec_mem D.toSevenManifold 2)
      (ptSec_mem (smoothHom_intL D D.φ D.smooth)))

/-- The full gauge operator `Z ↦ 𝔤 Z` on sections of `TM`. -/
noncomputable def ggQ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯ →ₗ[ℝ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ :=
  ggQ1 D + ptSec (ggr_hK D)

theorem ggQ_mem : ggQ D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ 1 :=
  Submodule.add_mem _ (ggQ1_mem D)
    (differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ggr_hK D)))

/-- Values of `ggQ`: `𝔤 Z`. -/
theorem ggQ_apply (t : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
      fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯) (x : D.M) :
    ggQ D t x = D.gaugeMap (fun y => (t y : TangentSpace 𝓘₇ y)) x := by
  show ggQ1 D t x + ptSec (ggr_hK D) t x = _
  rw [ptSec_apply]
  show (ContinuousLinearMap.id ℝ _) (dSec D.toSevenManifold 2 (ptSec (smoothHom_intL D D.φ D.smooth) t) x) +
    _ = _
  rw [ContinuousLinearMap.id_apply, dSec_apply]
  rfl

set_option maxHeartbeats 800000 in
/-- `σ(ggQ) = σ(explT_gmap)`. -/
theorem ggQ_symb (x : D.M) (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] ℝ) :
    sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨ggQ D, ggQ_mem D⟩ ξ = (explT_gmap D o).symb x ξ := by
  have hint := smoothHom_intL D D.φ D.smooth
  have hQ := ggQ1_mem D
  have e : (⟨ggQ D, ggQ_mem D⟩ : differentialOperators ℝ C^∞⟮𝓘(ℝ, CoordinateSpace 7), D.M; ℝ⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); CoordinateSpace 7,
        fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x⟯
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 3, FormBundle D.toSevenManifold 3⟯ 1) =
      ⟨ggQ1 D, ggQ1_mem D⟩ + ⟨ptSec (ggr_hK D),
        differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ggr_hK D))⟩ := rfl
  rw [e, sectionPrincipalSymbol_add]
  have h0 := sectionPrincipalSymbol_eq_zero_of_mem_differentialOperators
    (I := 𝓘(ℝ, CoordinateSpace 7)) (BoundarylessManifold.isInteriorPoint (x := x)) (m := 0)
    ⟨ptSec (ggr_hK D), differentialOperators_mono (Nat.zero_le 1) (ptSec_mem (ggr_hK D))⟩
    (ptSec_mem (ggr_hK D)) ξ
  rw [h0, add_zero]
  have hs : sectionPrincipalSymbol 𝓘(ℝ, CoordinateSpace 7) BoundarylessManifold.isInteriorPoint
      ⟨ggQ1 D, ggQ1_mem D⟩ ξ = (explT_gmap D o).symb x ξ := by
    unfold ggQ1
    rw [symbol_ptSec_conj (n := 7) (dSec_mem D.toSevenManifold 2) hint (ggr_hI3 D) (ggQ1_mem D) x ξ]
    ext v
    rw [explT_gmap_symb]
    rfl
  exact hs

/-- `c ≠ 0` for the normalising constant of `density_volG`. -/
theorem ggr_c_ne (c : ℝ)
    (hc : ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g) :
    c ≠ 0 := by
  intro h0
  have h1 := hc (fun _ => 1) contMDiff_const
  haveI := normVol_isProbability D
  have e1 : (fun x : D.M => SolvOpsAux.nuC o x ((c * (fun _ : D.M => (1 : ℝ)) x) • volG D o x)) =
      (0 : (x : D.M) → DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) := by
    funext x
    simp [h0]
    exact map_zero _
  rw [e1] at h1
  have hz : TauCeti.integralDensity (0 : (x : D.M) → DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x) = 0 :=
    TauCeti.integralDensity_zero
  rw [hz] at h1
  have e2 : D.intU (fun _ => (1 : ℝ)) = 1 := by
    simp [G2Datum.intU]
  rw [e2] at h1
  exact zero_ne_one h1

end GGR
end Existence
end EinsteinSmallDiameter
