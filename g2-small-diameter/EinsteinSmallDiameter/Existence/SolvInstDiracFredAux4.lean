import EinsteinSmallDiameter.Existence.SolvInstRegWAux4

/-!
# `index_nonneg_dirac1`, auxiliary file 4: `♭ : H^s(TM) ≃ H^s(Λ¹)` on the Sobolev scale

`DiracIdx.flatE D s`: the continuous linear equivalence `H^s(TM) ≃L H^s(Λ¹)` extending `V ↦ V♭_φ`
(a smooth fibrewise-bijective bundle map; weak operator of order `0`; inverse `♯` from
`smoothHom_inverse`; `♯ ∘ ♭ = id` and `♭ ∘ ♯ = id` by density of smooth sections).
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracIdx

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

open SolvOpsAux RegWA

variable (D : G2Datum)

theorem exists_flatCLM (s : ℝ) :
    ∃ T : HVF D.toSevenManifold s →L[ℝ] HF D.toSevenManifold 1 s,
      ∀ V, SmoothVF D.toSevenManifold V → T (smV _ s V) = smH _ 1 s (flatφ D.φ V) := by
  have h : IsWeakOp 7 (CoordinateSpace 7) (FormFibre 1) (SmVF D.toSevenManifold)
      (SmF D.toSevenManifold 1) ((0 : ℕ) : ℝ) (fun V => flatφ D.φ V) := by
    refine (isWeakOp_pt (smoothHom_flatL D)).congr fun V _ => ?_
    funext x
    rfl
  exact exists_clm_vec h (by simp)

/-- The `♯` map on `H^s`, with its values on smooth forms. -/
theorem exists_sharpCLM (s : ℝ) :
    ∃ T : HF D.toSevenManifold 1 s →L[ℝ] HVF D.toSevenManifold s,
      ∀ V, SmoothVF D.toSevenManifold V → T (smH _ 1 s (flatφ D.φ V)) = smV _ s V := by
  obtain ⟨B, hBs, hB⟩ := smoothHom_inverse (smoothHom_flatL D) (RegWA.flatL_bijective D)
  have h : IsWeakOp 7 (FormFibre 1) (CoordinateSpace 7) (SmF D.toSevenManifold 1)
      (SmVF D.toSevenManifold) ((0 : ℕ) : ℝ) (fun (χ : (x : D.M) → FormBundle D.toSevenManifold 1 x)
        x => B x (χ x)) := isWeakOp_pt hBs
  obtain ⟨T, hT⟩ := h.exists_clm (formSCP D.toSevenManifold 1) (vecSCP D.toSevenManifold)
    (s := s) (s' := s) (by simp)
  refine ⟨T, fun V hV => ?_⟩
  have hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ (flatφ D.φ V) := slv_isSmoothForm_flatφ D V hV
  have hχ' := (mem_SmF_iff (flatφ D.φ V)).2 hχ
  have hBV : (fun x => B x (flatφ D.φ V x) : (x : D.M) → TangentSpace 𝓘₇ x) = fun x => V x := by
    funext x
    apply flatL_injective D x
    rw [hB x (flatφ D.φ V x)]
    exact (flatL_apply D V x).symm
  have h₁ := memSobolev_ofSection D.toSevenManifold (flatφ D.φ V) hχ s
  have h₂ : (vecSCP D.toSevenManifold).MemSobolev s (BundleDistribution.ofSection
      𝓘(ℝ, CoordinateSpace 7) (CoordinateSpace 7)
      (fun x => B x ((fun x => (flatφ D.φ V x : FormBundle D.toSevenManifold 1 x)) x))) := by
    show (vecSCP D.toSevenManifold).MemSobolev s (BundleDistribution.ofSection
      𝓘(ℝ, CoordinateSpace 7) (CoordinateSpace 7) (fun x => B x (flatφ D.φ V x)))
    rw [hBV]
    exact memSobolev_ofVF V hV s
  have hT' := hT (fun x => (flatφ D.φ V x : FormBundle D.toSevenManifold 1 x)) hχ' h₁ h₂
  unfold smH smV
  rw [dif_pos h₁, dif_pos (memSobolev_ofVF V hV s)]
  have key : ∀ (d d' : BundleDistribution 𝓘(ℝ, CoordinateSpace 7) D.M (CoordinateSpace 7)
      (fun x => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x)) (e : d = d')
      (h : (vecSCP D.toSevenManifold).MemSobolev s d) (h' : (vecSCP D.toSevenManifold).MemSobolev s d'),
      (vecSCP D.toSevenManifold).ofMemSobolev s h = (vecSCP D.toSevenManifold).ofMemSobolev s h' := by
    intro d d' e; subst e; intros; rfl
  refine hT'.trans (key _ _ ?_ _ _)
  show BundleDistribution.ofSection 𝓘(ℝ, CoordinateSpace 7) (CoordinateSpace 7)
      (fun x => B x (flatφ D.φ V x)) = _
  rw [hBV]
  rfl


/-- The chosen `♭` on `H^s`. -/
noncomputable def flatCLM (s : ℝ) : HVF D.toSevenManifold s →L[ℝ] HF D.toSevenManifold 1 s :=
  (exists_flatCLM D s).choose

/-- The chosen `♯` on `H^s`. -/
noncomputable def sharpCLM (s : ℝ) : HF D.toSevenManifold 1 s →L[ℝ] HVF D.toSevenManifold s :=
  (exists_sharpCLM D s).choose

theorem flatCLM_sm (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V) :
    flatCLM D s (smV _ s V) = smH _ 1 s (flatφ D.φ V) := (exists_flatCLM D s).choose_spec V hV

theorem sharpCLM_sm (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V) :
    sharpCLM D s (smH _ 1 s (flatφ D.φ V)) = smV _ s V := (exists_sharpCLM D s).choose_spec V hV

theorem sharp_flat_apply (s : ℝ) (v : HVF D.toSevenManifold s) :
    sharpCLM D s (flatCLM D s v) = v := by
  have hcl : IsClosed {v : HVF D.toSevenManifold s | sharpCLM D s (flatCLM D s v) = v} :=
    isClosed_eq ((sharpCLM D s).continuous.comp (flatCLM D s).continuous) continuous_id
  refine (closure_minimal ?_ hcl) (smV_dense D.toSevenManifold s v)
  rintro _ ⟨V, hV, rfl⟩
  show sharpCLM D s (flatCLM D s (smV _ s V)) = smV _ s V
  rw [flatCLM_sm D s V hV, sharpCLM_sm D s V hV]

theorem flat_sharp_apply (s : ℝ) (a : HF D.toSevenManifold 1 s) :
    flatCLM D s (sharpCLM D s a) = a := by
  have hcl : IsClosed {a : HF D.toSevenManifold 1 s | flatCLM D s (sharpCLM D s a) = a} :=
    isClosed_eq ((flatCLM D s).continuous.comp (sharpCLM D s).continuous) continuous_id
  refine (closure_minimal ?_ hcl) (smH_dense D.toSevenManifold 1 s a)
  rintro _ ⟨χ, hχ, rfl⟩
  obtain ⟨Z, hZ, rfl⟩ := exists_smooth_flat D χ hχ
  show flatCLM D s (sharpCLM D s (smH _ 1 s (flatφ D.φ Z))) = smH _ 1 s (flatφ D.φ Z)
  rw [sharpCLM_sm D s Z hZ, flatCLM_sm D s Z hZ]

/-- `♭ : H^s(TM) ≃ H^s(Λ¹)`. -/
noncomputable def flatE (s : ℝ) : HVF D.toSevenManifold s ≃L[ℝ] HF D.toSevenManifold 1 s :=
  { (flatCLM D s : HVF D.toSevenManifold s →ₗ[ℝ] HF D.toSevenManifold 1 s) with
    invFun := sharpCLM D s
    left_inv := sharp_flat_apply D s
    right_inv := flat_sharp_apply D s
    continuous_toFun := (flatCLM D s).continuous
    continuous_invFun := (sharpCLM D s).continuous }

theorem flatE_apply (s : ℝ) (v : HVF D.toSevenManifold s) : flatE D s v = flatCLM D s v := rfl

end DiracIdx
end Existence
end EinsteinSmallDiameter
