import EinsteinSmallDiameter.Existence.CoreLiouville

/-!
# Linear algebra of `V ↦ V♭`

`flatφ φ V` (`CoreLiouville.lean`) is pointwise `Z ↦ ⟪A V, A Z⟫` with `A = frame φ(x)`: it is
linear in `V`, injective and onto the 1-forms (pointwise Riesz). All proved.
-/

open scoped Manifold

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E7 M]

theorem flatφ_apply (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V : (x : M) → TangentSpace 𝓘₇ x)
    (x : M) (v : Fin 1 → E7) :
    flatφ φ V x v = inner ℝ ((frame (φ x) : E7 ≃L[ℝ] E7) (V x)) ((frame (φ x) : E7 ≃L[ℝ] E7) (v 0)) :=
  rfl

theorem flatφ_add (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V W : (x : M) → TangentSpace 𝓘₇ x) :
    flatφ φ (V + W) = flatφ φ V + flatφ φ W := by
  funext x; ext v
  change inner ℝ (_ : E7) (_ : E7) = inner ℝ (_ : E7) (_ : E7) + inner ℝ (_ : E7) (_ : E7)
  exact (congrArg (fun t : E7 => (inner ℝ t _ : ℝ)) ((frame (φ x)).map_add (V x : E7) (W x))).trans
    (inner_add_left _ _ _)

theorem flatφ_smul (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (c : ℝ) (V : (x : M) → TangentSpace 𝓘₇ x) :
    flatφ φ (c • V) = c • flatφ φ V := by
  funext x; ext v
  change inner ℝ (_ : E7) (_ : E7) = c * inner ℝ (_ : E7) (_ : E7)
  exact (congrArg (fun t : E7 => (inner ℝ t _ : ℝ)) ((frame (φ x)).map_smul c (V x : E7))).trans
    (real_inner_smul_left _ _ _)

theorem flatφ_zero (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) :
    flatφ φ (0 : (x : M) → TangentSpace 𝓘₇ x) = 0 := by
  simpa using flatφ_smul φ 0 0

theorem flatφ_sub (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (V W : (x : M) → TangentSpace 𝓘₇ x) :
    flatφ φ (V - W) = flatφ φ V - flatφ φ W := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ W, flatφ_add, flatφ_smul, neg_one_smul, ← sub_eq_add_neg]

/-- `V♭ = 0` forces `V = 0`. -/
theorem flatφ_injective (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) :
    Function.Injective (flatφ φ) := by
  intro V W h
  have h0 : flatφ φ (V - W) = 0 := by rw [flatφ_sub, h, sub_self]
  funext x
  have h1 := congrArg (fun a : Alt 1 => a (fun _ => (V - W) x)) (congrFun h0 x)
  have h1' : inner ℝ ((frame (φ x) : E7 ≃L[ℝ] E7) ((V - W) x))
      ((frame (φ x) : E7 ≃L[ℝ] E7) ((V - W) x)) = 0 := h1
  have h2 : (frame (φ x) : E7 ≃L[ℝ] E7) ((V - W) x) = 0 := inner_self_eq_zero.1 h1'
  have h3 : (V - W) x = 0 := (frame (φ x)).map_eq_zero_iff.1 h2
  exact sub_eq_zero.1 h3

/-- Every 1-form is `V♭` for some `V` (pointwise Riesz representation). -/
theorem exists_flatφ_eq (φ : TauCeti.RoughForm 𝓘₇ M ℝ 3) (a : TauCeti.RoughForm 𝓘₇ M ℝ 1) :
    ∃ V : (x : M) → TangentSpace 𝓘₇ x, flatφ φ V = a := by
  classical
  let ℓ : M → (E7 →L[ℝ] ℝ) := fun x =>
    (ContinuousAlternatingMap.ofSubsingleton ℝ E7 ℝ (0 : Fin 1)).symm (a x)
  refine ⟨fun x => (frame (φ x)).symm ((InnerProductSpace.toDual ℝ E7).symm
    ((ℓ x).comp ((frame (φ x)).symm : E7 →L[ℝ] E7))), ?_⟩
  funext x; ext v
  change inner ℝ ((frame (φ x) : E7 ≃L[ℝ] E7) ((frame (φ x)).symm _))
    ((frame (φ x) : E7 ≃L[ℝ] E7) (v 0)) = a x v
  rw [ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearEquiv.coe_coe, ℓ]
  erw [(frame (φ x)).symm_apply_apply (v 0 : E7)]
  have : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
  conv_rhs => rw [this]
  rfl

end Existence
end EinsteinSmallDiameter
