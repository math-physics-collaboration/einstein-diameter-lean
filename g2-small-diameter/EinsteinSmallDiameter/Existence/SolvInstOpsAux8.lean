import EinsteinSmallDiameter.Existence.SolvInstOpsAux7

/-!
# WP-S6: derivation of `solvOps_dstar`

`d*V♭ = -⋆ d ⋆ V♭` (`codiff1`): the pointwise bundle map `starFlatL : TM → Λ⁶`, `V ↦ ⋆_φ V♭`, whose
smoothness on smooth vector fields uses `Assembly.formInner_contMDiff` (the metric `g_φ` is a smooth
section of `TM* ⊗ TM*`), `ContMDiff.clm_bundle_apply` and `TauCeti.isSmoothForm_ofSubsingleton_iff`;
then `d` on `6`-forms (`isWeakOp_d`) and the pointwise `⋆ : Λ⁷ → Λ⁰` (`starTopL`).
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem sdo_flat_smooth (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : SmoothVF D.toSevenManifold V) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ V) := by
  have hf := Assembly.formInner_contMDiff D.φ D.smooth D.positive
  have h2 := ContMDiff.clm_bundle_apply (E₁ := fun b : D.M => TangentSpace 𝓘₇ b)
    (E₂ := fun b : D.M => TangentSpace 𝓘₇ b →L[ℝ] ℝ) (F₁ := E7) (F₂ := E7 →L[ℝ] ℝ) (n := ∞) hf hV
  have h3 := (TauCeti.isSmoothForm_ofSubsingleton_iff (I := 𝓘₇) (F := ℝ) (n := ∞)
    (α := fun x => Assembly.formInner (D.φ x) (V x))).2 h2
  exact h3

/-- `V ↦ ⋆_φ V♭`, the bundle map `TM → Λ⁶`. -/
noncomputable def starFlatL (D : G2Datum) (x : D.M) :
    TangentSpace 𝓘(ℝ, CoordinateSpace 7) x →L[ℝ] FormBundle D.toSevenManifold 6 x :=
  (LinearMap.toContinuousLinearMap
    ({ toFun := fun β => starφ (D.φ x) one_add_six β
       map_add' := slv_starφ_add (D.φ x) one_add_six
       map_smul' := slv_starφ_smul (D.φ x) one_add_six } : Alt 1 →ₗ[ℝ] Alt 6)).comp
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E7) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv :
        (E7 →L[ℝ] ℝ) →L[ℝ] Alt 1).comp (Assembly.formInner (D.φ x)))

theorem starFlatL_apply (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x) (x : D.M) :
    starFlatL D x (V x) = starφ (D.φ x) one_add_six (atPoint (k := 1) (flatφ D.φ V) x) := rfl

theorem starFlatL_smooth (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : SmoothVF D.toSevenManifold V) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => starFlatL D x (V x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 1 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact chna_isSmoothForm_comp_natural (fun a b => starφ a one_add_six b) _ hUo
    (chna_contDiffOn_starφ_pair one_add_six |>.mono (fun p hp => ⟨hp, trivial⟩))
    (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B one_add_six p.2) D.φ _ D.smooth
    (sdo_flat_smooth D V hV) (fun x => D.positive x)

/-- `c ↦ ⋆_φ c`, the bundle map `Λ⁷ → Λ⁰`. -/
noncomputable def starTopL (D : G2Datum) (x : D.M) :
    FormBundle D.toSevenManifold 7 x →L[ℝ] FormBundle D.toSevenManifold 0 x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun β => starφ (D.φ x) seven_add_zero β
       map_add' := slv_starφ_add (D.φ x) seven_add_zero
       map_smul' := slv_starφ_smul (D.φ x) seven_add_zero } : Alt 7 →ₗ[ℝ] Alt 0)

theorem isSmoothForm_starTopL (D : G2Datum) (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 7)
    (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ 0 from fun x => starTopL D x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt 7 | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact chna_isSmoothForm_comp_natural (fun a b => starφ a seven_add_zero b) _ hUo
    (chna_contDiffOn_starφ_pair seven_add_zero |>.mono (fun p hp => ⟨hp, trivial⟩))
    (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B seven_add_zero p.2) D.φ w D.smooth hw
    (fun x => D.positive x)


set_option maxRecDepth 200000 in
/-- `V ↦ d* V♭` as a function (0-form). -/
theorem dstar_eq (D : G2Datum) (V : (x : D.M) → TangentSpace 𝓘₇ x) :
    TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)) =
      fun x => (-1 : ℝ) • starTopL D x
        (TauCeti.mextDeriv (fun y => starFlatL D y (V y)) x) := by
  funext x
  ext v
  rw [Subsingleton.elim v (![] : Fin 0 → E7)]
  show -(_ : ℝ) = (-1 : ℝ) * _
  rw [neg_one_mul]
  rfl

variable (D : G2Datum)

theorem isWeakOp_dstar (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    IsWeakOp 7 (CoordinateSpace 7) (FormFibre 0) (SmVF D.toSevenManifold) (SmF D.toSevenManifold 0)
      (1 : ℝ) (fun V => TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) := by
  have h1 := isWeakOp_pt (smoothHom_vec (D := D.toSevenManifold) (starFlatL D) (starFlatL_smooth D))
  have h2 := isWeakOp_d (D := D.toSevenManifold) o (k := 6) (by norm_num)
  have h3 := isWeakOp_pt (smoothHom_form (starTopL D) (isSmoothForm_starTopL D))
  have hc := (h1.comp h2).comp h3
  have hc' := (hc.mono (r' := (1 : ℝ)) (by norm_num)).smul (-1 : ℝ) (smF_smul (-1 : ℝ))
  refine hc'.congr fun V hV => ?_
  exact (dstar_eq D V).symm


/-- The statement of `solvOps_dstar`: `V ↦ d*V♭` is the
composite `⋆ ∘ d ∘ (V ↦ ⋆V♭)` of two pointwise maps and `d` on `6`-forms (order `1`). -/
theorem solvOps_dstar_derived : ∃ ds : HVF D.toSevenManifold 1 →L[ℝ] HF D.toSevenManifold 0 0,
    ∀ V, SmoothVF D.toSevenManifold V → ds (smV _ 1 V) =
      smH _ 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨T, hT⟩ := exists_clm_vec (isWeakOp_dstar D o) (s := 1) (s' := 0) (by norm_num)
  exact ⟨T, fun V hV => hT V hV⟩

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
