import EinsteinSmallDiameter.Existence.SolvInstStepsAux1

/-!
# Helpers for `SolvInstStepsSplitDt.lean` (easy lemmas)

* `clm_ext_smooth`: two continuous linear maps on `H¹(TM) × H¹` agreeing on smooth pairs are equal;
* `dirac_eval`: the value of `O.dirac s` on a smooth pair, affine in `s`;
* `continuous_dirac_aux`, `dirac_snd_aux`, `B_mu_dirac1_aux`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpC

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- Continuous linear maps on `H¹(TM) × H¹` that agree on smooth pairs are equal. -/
theorem clm_ext_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L₁ L₂ : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 →L[ℝ] W)
    (h : ∀ V u, SmoothVF D.toSevenManifold V → ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      L₁ (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
        L₂ (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))) : L₁ = L₂ := by
  have hcl : IsClosed {v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1 | L₁ v = L₂ v} :=
    isClosed_eq L₁.continuous L₂.continuous
  have hsub : (closure {x | ∃ V, SmoothVF D.toSevenManifold V ∧ smV D.toSevenManifold 1 V = x}) ×ˢ
      (closure {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
        smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x}) ⊆
      {v | L₁ v = L₂ v} := by
    rw [← closure_prod_eq]
    refine closure_minimal ?_ hcl
    rintro ⟨_, _⟩ ⟨⟨V, hV, rfl⟩, ⟨f, hf, rfl⟩⟩
    exact h V f hV hf
  refine ContinuousLinearMap.ext fun v => ?_
  exact hsub ⟨smV_dense _ _ v.1, smFun_dense _ _ v.2⟩

/-- The three smooth classes entering `𝔻⁽ˢ⁾` on a smooth pair. -/
theorem dirac_eval (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    O.dirac s (smV _ 1 V, smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
      ((1 - s) • smH D.toSevenManifold 1 0
          (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
            fun x => SolvOpsAux.sdoP1 D x (atPoint (k := 4) (muGen D.φ V u) x)) +
        s • smH D.toSevenManifold 1 0
          (show TauCeti.RoughForm 𝓘₇ D.M ℝ 1 from
            fun x => SolvOpsAux.sdoB1 D x (atPoint (k := 4) (muGen D.φ V u) x)),
        smH D.toSevenManifold 0 0
          (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) := by
  have hμ := SolvOpsAux.sdo_muGen_smooth D V hV u hu
  rw [O.dirac_sm s V u hV hu, SolvOpsAux.sdo_diracS_eq D s V u]
  refine Prod.ext ?_ rfl
  exact SolvOpsAux.smH_lin D.toSevenManifold 0 (1 - s) s _ _ (SolvOpsAux.sdoP1_smooth D _ hμ)
    (SolvOpsAux.sdoB1_smooth D _ hμ)

/-- `s ↦ 𝔻⁽ˢ⁾` is affine. -/
theorem dirac_affine (s : ℝ) : O.dirac s = (1 - s) • O.dirac 0 + s • O.dirac 1 := by
  apply clm_ext_smooth
  intro V u hV hu
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
    dirac_eval O s V u hV hu, dirac_eval O 0 V u hV hu, dirac_eval O 1 V u hV hu]
  refine Prod.ext ?_ ?_
  · simp
  · show _ = (1 - s) • _ + s • _
    rw [← add_smul]; simp

/-- `continuous_dirac`. -/
theorem continuous_dirac_aux : Continuous O.dirac := by
  have : O.dirac = fun s : ℝ => (1 - s) • O.dirac 0 + s • O.dirac 1 := funext (dirac_affine O)
  rw [this]
  fun_prop

/-- `dirac_snd`. -/
theorem dirac_snd_aux (s : ℝ) (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    (O.dirac s v).2 = O.dstar v.1 := by
  have h : (ContinuousLinearMap.snd ℝ _ _).comp (O.dirac s) =
      O.dstar.comp (ContinuousLinearMap.fst ℝ _ _) := by
    apply clm_ext_smooth
    intro V u hV hu
    show (O.dirac s _).2 = O.dstar (smV _ 1 V)
    rw [dirac_eval O s V u hV hu, O.dstar_sm V hV]
  exact congrArg (fun L => L v) h

/-- `B_mu_dirac1`. -/
theorem B_mu_dirac1_aux (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    O.B (O.mu v, 0) = (O.dirac 1 v).1 := by
  have h : O.B.comp ((O.mu).prod 0) = (ContinuousLinearMap.fst ℝ _ _).comp (O.dirac 1) := by
    apply clm_ext_smooth
    intro V u hV hu
    have hμ := SolvOpsAux.sdo_muGen_smooth D V hV u hu
    show O.B (O.mu _, 0) = (O.dirac 1 _).1
    rw [dirac_eval O 1 V u hV hu, O.mu_sm V u hV hu]
    have e := O.B_sm _ hμ
    rw [mextDeriv_muGen D V u hV hu, smH_zero] at e
    rw [e]
    have e2 : noetherForm D.φ D.τ₀ (muGen D.φ V u) 0 =
        (fun x => SolvOpsAux.sdoB1 D x (atPoint (k := 4) (muGen D.φ V u) x)) := by
      funext x
      exact SolvOpsAux.sdoB1_zero_eq D _ x
    rw [e2]
    simp
  exact congrArg (fun L => L v) h

end GrpC
end Existence
end EinsteinSmallDiameter
