import EinsteinSmallDiameter.Existence.SolvInstSymbSymb
import EinsteinSmallDiameter.Existence.SolvInstSymbSqReg

/-!
# Backward operators, part J: the metric pairing `J_a : Λᵃ → (Λᵃ)* ⊗ |Λ|`

`J_a u (v) = ν (v ∧ ⋆_φ u) = ⟨v, u⟩_{g_φ} ν(vol_φ)` is a smooth, symmetric, positive pairing on
`Λᵃ`.  It is used to turn a first order primal operator `Op : Γ(Λᵃ) → Γ(Λᶜ)` into the backward
operator `B = J_c ∘ Op ∘ J_a⁻¹` on test sections, whose symbol is `J_c σ(Op) J_a⁻¹`; then
`σ(Pᵗ) σ(B) = -J_a (σ(Op)ᵗ σ(Op)) J_a⁻¹` is bijective as soon as `σ(Op)` is injective.

Contents: `starLg` (Hodge star `Λᵃ → Λᵇ`, `a + b = 7`, as a smooth bundle map), `wpair_star_self`
(`u ∧ ⋆u = |u|² vol`), `jMap` and its properties, the smooth right inverse `jInv`.
-/

open scoped Manifold ContDiff
open Bundle TauCeti

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem backJ_ab {a b : ℕ} (h : a + b = 7) : a + b = Module.finrank ℝ E7 := by
  rw [G2.finrank_E7.out]; exact h

/-- The pointwise Hodge star `Λᵃ → Λᵇ` of `φ x`, `a + b = 7`, as a bundle map. -/
noncomputable def starLg (D : G2Datum) {a b : ℕ} (h : a + b = 7) (x : D.M) :
    FormBundle D.toSevenManifold a x →L[ℝ] FormBundle D.toSevenManifold b x :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun β => starφ (D.φ x) (backJ_ab h) β
       map_add' := slv_starφ_add (D.φ x) (backJ_ab h)
       map_smul' := slv_starφ_smul (D.φ x) (backJ_ab h) } : Alt a →ₗ[ℝ] Alt b)

/-- `starLg` maps smooth forms to smooth forms. -/
theorem isSmoothForm_starLg (D : G2Datum) {a b : ℕ} (h : a + b = 7)
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ a) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    TauCeti.IsSmoothForm 𝓘₇ ∞
      (show TauCeti.RoughForm 𝓘₇ D.M ℝ b from fun x => starLg D h x (w x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt a | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  exact symb_isSmoothForm_comp_natural (fun a' b' => starφ a' (backJ_ab h) b') _ hUo
    (slv_contDiffOn_starφ (backJ_ab h)) (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => csn_starφ_pullAlt hp B (backJ_ab h) p.2) D.φ w D.smooth hw
    (fun x => D.positive x)

theorem smoothHom_starLg (D : G2Datum) {a b : ℕ} (h : a + b = 7) :
    SmoothHom 7 (FormFibre a) (FormFibre b) (starLg D h) :=
  smoothHom_form (D := D.toSevenManifold) (starLg D h) (isSmoothForm_starLg D h)

/-- `u ∧ ⋆_w u = |u|² vol_w`, with `|u|² ≥ 0` vanishing only for `u = 0`. -/
theorem wpair_star_self {w : Alt 3} (hw : IsPositive w) {a b : ℕ} (h : a + b = 7) (u : Alt a) :
    ∃ n : ℝ, 0 ≤ n ∧ (n = 0 → u = 0) ∧
      castDeg h (wpair u (starφ w (backJ_ab h) u)) = n • volφ w := by
  set A : E7 ≃L[ℝ] E7 := frame w with hAdef
  set β : Alt a := pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) u with hβ
  have hu : u = pullAlt (A : E7 →L[ℝ] E7) β := by
    rw [hβ, ← pullAlt_comp]
    convert (pullAlt_id u).symm using 2
    ext v; simp
  refine ⟨alternatingFormInner E7 a β β, alternatingFormInner_self_nonneg β, ?_, ?_⟩
  · intro h0
    have : β = 0 := alternatingFormInner_self_eq_zero.1 h0
    rw [hu, this]
    ext v; simp [pullAlt]
  · have e1 : starφ w (backJ_ab h) u =
        pullAlt (A : E7 →L[ℝ] E7) (G2.o7.formHodgeStar (backJ_ab h) β) := by
      unfold starφ; rfl
    rw [e1]
    have e2 : wpair u (pullAlt (A : E7 →L[ℝ] E7) (G2.o7.formHodgeStar (backJ_ab h) β)) =
        pullAlt (A : E7 →L[ℝ] E7) (wpair β (G2.o7.formHodgeStar (backJ_ab h) β)) := by
      conv_lhs => rw [hu]
      exact ContinuousAlternatingMap.wedge_compContinuousLinearMap (A : E7 →L[ℝ] E7) β
        (G2.o7.formHodgeStar (backJ_ab h) β)
    rw [e2]
    unfold volφ
    ext v
    rw [castDeg_apply]
    simp only [pullAlt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      ContinuousAlternatingMap.smul_apply, smul_eq_mul]
    have := G2.o7.wedge_formHodgeStar_apply (backJ_ab h) β β (fun i => A (v (Fin.cast h i)))
    exact this

/-- The volume form of a positive 3-form is nonzero. -/
theorem backJ_volφ_ne_zero {w : Alt 3} (hw : IsPositive w) : volφ w ≠ 0 := by
  intro h
  have h1 := congrArg (fun γ : Alt 7 => γ (fun i => ((frame w).symm (E7.e i)))) h
  have h2 : G2.o7.volumeForm (fun i => E7.e i) = -1 := G2.vol_e_id
  simp only [volφ, pullAlt, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, Function.comp_def] at h1
  have h3 : G2.o7.volumeForm (fun i => E7.e i) = 0 := h1
  rw [h2] at h3
  norm_num at h3

section JMap
variable (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))

/-- Composition of smooth bundle maps. -/
theorem backJ_smoothHom_comp {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    [FiniteDimensional ℝ F₃] {V₃ : D.M → Type*} [TopologicalSpace (TotalSpace F₃ V₃)]
    [∀ x, AddCommGroup (V₃ x)] [∀ x, Module ℝ (V₃ x)] [∀ x, TopologicalSpace (V₃ x)]
    [∀ x, IsTopologicalAddGroup (V₃ x)] [∀ x, ContinuousSMul ℝ (V₃ x)]
    [FiberBundle F₃ V₃] [VectorBundle ℝ F₃ V₃]
    [ContMDiffVectorBundle ∞ F₃ V₃ 𝓘(ℝ, CoordinateSpace 7)]
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
    {V₁ V₂ : D.M → Type*} [TopologicalSpace (TotalSpace F₁ V₁)] [TopologicalSpace (TotalSpace F₂ V₂)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, IsTopologicalAddGroup (V₁ x)] [∀ x, ContinuousSMul ℝ (V₁ x)]
    [∀ x, AddCommGroup (V₂ x)] [∀ x, Module ℝ (V₂ x)] [∀ x, TopologicalSpace (V₂ x)]
    [∀ x, IsTopologicalAddGroup (V₂ x)] [∀ x, ContinuousSMul ℝ (V₂ x)]
    [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁] [ContMDiffVectorBundle ∞ F₁ V₁ 𝓘(ℝ, CoordinateSpace 7)]
    [FiberBundle F₂ V₂] [VectorBundle ℝ F₂ V₂] [ContMDiffVectorBundle ∞ F₂ V₂ 𝓘(ℝ, CoordinateSpace 7)]
    {A : (x : D.M) → V₁ x →L[ℝ] V₂ x} {B : (x : D.M) → V₂ x →L[ℝ] V₃ x}
    (hA : SmoothHom 7 F₁ F₂ A) (hB : SmoothHom 7 F₂ F₃ B) :
    SmoothHom 7 F₁ F₃ (fun x => (B x).comp (A x)) :=
  smoothHom_of_forall _ fun u hu => hB.apply_mem (hA.apply_mem hu)

/-- `J_a : Λᵃ → (Λᵃ)* ⊗ |Λ|`, `u ↦ (v ↦ ν (v ∧ ⋆u))`. -/
noncomputable def jMap {a b : ℕ} (h : a + b = 7) (x : D.M) :
    FormBundle D.toSevenManifold a x →L[ℝ] TestBundle D.toSevenManifold a x :=
  (thetaMap o b a (by omega) x).comp (starLg D h x)

theorem jMap_smooth {a b : ℕ} (h : a + b = 7) :
    SmoothHom (V₁ := FormBundle D.toSevenManifold a) (V₂ := TestBundle D.toSevenManifold a) 7
      (FormFibre a) (FormFibre a →L[ℝ] ℝ) (jMap D o h) :=
  backJ_smoothHom_comp D (smoothHom_starLg D h) (thetaMap_smooth o b a (by omega))

/-- The density `ρ = ν (vol_φ)`. -/
noncomputable def jRho (x : D.M) : DensityBundle 𝓘(ℝ, CoordinateSpace 7) D.M x :=
  nuC o x (volφ (D.φ x))

theorem jRho_ne_zero (x : D.M) : jRho D o x ≠ 0 := by
  intro h
  have h' : nuC o x (volφ (D.φ x)) = 0 := h
  exact backJ_volφ_ne_zero (D.positive x) ((nuC_bij o x).1 (h'.trans (map_zero (nuC o x)).symm))

/-- `J_a u u = |u|² ρ`. -/
theorem jMap_self {a b : ℕ} (h : a + b = 7) (x : D.M) (u : FormBundle D.toSevenManifold a x) :
    ∃ n : ℝ, 0 ≤ n ∧ (n = 0 → u = 0) ∧ jMap D o h x u u = n • jRho D o x := by
  obtain ⟨n, hn0, hn1, hn2⟩ := wpair_star_self (D.positive x) h u
  refine ⟨n, hn0, hn1, ?_⟩
  show nuC o x (castDeg _ (wpair u (starφ (D.φ x) (backJ_ab h) u))) = n • nuC o x (volφ (D.φ x))
  exact (congrArg (nuC o x) hn2).trans (map_smul _ _ _)

theorem jMap_injective {a b : ℕ} (h : a + b = 7) (x : D.M) : Function.Injective (jMap D o h x) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨n, -, hn1, hn2⟩ := jMap_self D o h x u
  rw [hu, ContinuousLinearMap.zero_apply] at hn2
  rcases smul_eq_zero.1 hn2.symm with h0 | h0
  · exact hn1 h0
  · exact absurd h0 (jRho_ne_zero D o x)

theorem jMap_bijective {a b : ℕ} (h : a + b = 7) (x : D.M) : Function.Bijective (jMap D o h x) := by
  refine ⟨jMap_injective D o h x, ?_⟩
  haveI := finite_test o x a
  have heq : Module.finrank ℝ (FormBundle D.toSevenManifold a x) =
      Module.finrank ℝ (TestBundle D.toSevenManifold a x) := (finrank_test o x a).symm
  exact surj_aux (V := FormBundle D.toSevenManifold a x) (W := TestBundle D.toSevenManifold a x)
    (jMap D o h x).toLinearMap (jMap_injective D o h x) heq

theorem jInv_ex {a b : ℕ} (h : a + b = 7) :
    ∃ B : (x : D.M) → TestBundle D.toSevenManifold a x →L[ℝ] FormBundle D.toSevenManifold a x,
      SmoothHom (V₁ := TestBundle D.toSevenManifold a) (V₂ := FormBundle D.toSevenManifold a) 7
        (FormFibre a →L[ℝ] ℝ) (FormFibre a) B ∧ ∀ x v, jMap D o h x (B x v) = v :=
  smoothHom_inverse (jMap_smooth D o h) (jMap_bijective D o h)

end JMap

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
