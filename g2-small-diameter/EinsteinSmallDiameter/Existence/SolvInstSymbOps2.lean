import EinsteinSmallDiameter.Existence.SolvInstSymbD
import EinsteinSmallDiameter.Existence.SolvInstSymbN
import EinsteinSmallDiameter.Existence.SolvInstOpsAux7
import EinsteinSmallDiameter.Existence.SpacesLeavesAux2
import EinsteinSmallDiameter.Existence.SpacesFlat
import EinsteinSmallDiameter.Existence.SpacesLeavesAux

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

variable (D : G2Datum)

/-- `V ↦ V♭_φ` as a bundle map `TM → Λ¹`. -/
noncomputable def flatL (x : D.M) :
    TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] FormBundle D.toSevenManifold 1 x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun V => ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)
          ((innerSL ℝ ((frame (D.φ x) : E7 ≃L[ℝ] E7) V)).comp ((frame (D.φ x) : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7))
       map_add' := fun V V' => by ext u; simp [inner_add_left]
       map_smul' := fun c V => by ext u; simp [inner_smul_left] } : E7 →ₗ[ℝ] Alt 1)

/-- `flatL` is `flatφ` pointwise. -/
theorem flatL_apply (V : (x : D.M) → TangentSpace 𝓘₇ x) (x : D.M) :
    flatL D x (V x) = flatφ D.φ V x := rfl

/-- `flatL` is a smooth bundle map. -/
theorem smoothHom_flatL :
    SmoothHom 7 (CoordinateSpace 7) (FormFibre 1) (flatL D) :=
  smoothHom_vec (D := D.toSevenManifold) (flatL D) fun V hV => slv_isSmoothForm_flatφ D V hV

/-- The pointwise Hodge star `Λ¹ → Λ⁶`. -/
noncomputable def starL16 (x : D.M) :
    FormBundle D.toSevenManifold 1 x →L[ℝ] FormBundle D.toSevenManifold 6 x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun β => starφ (D.φ x) one_add_six β
       map_add' := slv_starφ_add (D.φ x) one_add_six
       map_smul' := slv_starφ_smul (D.φ x) one_add_six } : Alt 1 →ₗ[ℝ] Alt 6)

/-- `⋆ : Λ¹ → Λ⁶` maps smooth forms to smooth forms. -/
theorem isSmoothForm_starL16 (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 1)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => starL16 D x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 1 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact symb_isSmoothForm_comp_natural (fun a b => starφ a one_add_six b) _ hUo
    (slv_contDiffOn_starφ one_add_six) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B one_add_six p.2) D.φ w D.smooth hw
    (fun x => D.positive x)

/-- `c ↦ -⋆c`, the bundle map `Λ⁷ → Λ⁰` of `d*` on functions. -/
noncomputable def negStarL70 (x : D.M) :
    FormBundle D.toSevenManifold 7 x →L[ℝ] FormBundle D.toSevenManifold 0 x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun β => -(starφ (D.φ x) seven_add_zero β)
       map_add' := fun a b => (congrArg Neg.neg (slv_starφ_add (D.φ x) seven_add_zero a b)).trans (neg_add _ _)
       map_smul' := fun c a => (congrArg Neg.neg (slv_starφ_smul (D.φ x) seven_add_zero c a)).trans (smul_neg _ _).symm } : Alt 7 →ₗ[ℝ] Alt 0)

/-- `c ↦ -⋆c : Λ⁷ → Λ⁰` maps smooth forms to smooth forms. -/
theorem isSmoothForm_negStarL70 (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 7)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => negStarL70 D x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 7 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have h := symb_isSmoothForm_comp_natural (fun a b => starφ a seven_add_zero b) _ hUo
    (slv_contDiffOn_starφ seven_add_zero) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B seven_add_zero p.2) D.φ w D.smooth hw
    (fun x => D.positive x)
  exact h.neg

/-- Value of `negStarL70`. -/
theorem negStarL70_apply (x : D.M) (c : FormBundle D.toSevenManifold 7 x) :
    negStarL70 D x c = -(starφ (D.φ x) seven_add_zero c) := rfl

/-- Value of `starL16`. -/
theorem starL16_apply (x : D.M) (c : FormBundle D.toSevenManifold 1 x) :
    starL16 D x c = starφ (D.φ x) one_add_six c := rfl

set_option maxHeartbeats 800000 in
/-- `d* V♭` pointwise: `-⋆ d (⋆ (V♭))` read through the bundle maps. -/
theorem dstar_pt (V : (x : D.M) → TangentSpace 𝓘₇ x) (x : D.M)
    (v : Fin 0 → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) :
    (negStarL70 D x (TauCeti.mextDeriv (fun y => starL16 D y (flatL D y (V y))) x)) v =
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)) x) v := by
  rw [negStarL70_apply]
  have hf : (fun y => starL16 D y (flatL D y (V y))) =
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from slvStar1 D.φ (flatφ D.φ V)) := rfl
  rw [hf]
  rw [Subsingleton.elim v ![]]
  rfl

variable (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

set_option maxHeartbeats 800000 in
/-- `V ↦ d* V♭ = -⋆ d ⋆ V♭` (`codiff1 D.φ (flatφ D.φ V)`, as a `0`-form): `P_T = flatᵗ ∘ ⋆ᵗ ∘ d₆ᵗ ∘ (-⋆)ᵗ`. -/
noncomputable def explT_dstar :
    ExplT 7 (CoordinateSpace 7) (FormFibre 0)
      (V₁ := fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)
      (V₂ := FormBundle D.toSevenManifold 0)
      (fun V => TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) :=
  ((((explT_d (D := D.toSevenManifold) o (k := 6) (by norm_num)).compPt
      (smoothHom_form (starL16 D) (isSmoothForm_starL16 D))).compPt (smoothHom_flatL D)).ptComp
      (smoothHom_form (negStarL70 D) (isSmoothForm_negStarL70 D))).congr
    fun V _ => by
      funext x
      ext v
      rw [Subsingleton.elim v ![]]
      exact dstar_pt D V x v

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
