import EinsteinSmallDiameter.Existence.SolvInstBackOpReg
import EinsteinSmallDiameter.Existence.SolvInstSymbDirac
import EinsteinSmallDiameter.Existence.SolvInstSymbOps2
import EinsteinSmallDiameter.Existence.SolvInstOpsAux9

/-!
# Backward operators, Dirac pair: distributional identity of `O.dirac s`

`dirac_dist_eq`: for every `v = (V, u) ∈ H¹(TM) × H¹(Λ⁰)`, the distribution of the first component of
`O.dirac s v` is `T_V ∘ D₁ᵗ + T_u ∘ D₂ᵗ` (`explT_diracVec`, `explT_diracFun`) and that of the second is
`T_V ∘ (d*)ᵗ` (`explT_dstar`), by density of smooth pairs and continuity of both sides.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM
open Bundle TauCeti TauCeti.BundleTest

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- Density of smooth pairs for real-valued continuous functions on `H¹(TM) × H¹(Λ⁰)`. -/
theorem dirac_pair_dense (D : SevenManifold) (F G : HVF D 1 × HF D 0 1 → ℝ)
    (hF : Continuous F) (hG : Continuous G)
    (h : ∀ (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ), SmoothVF D V →
      ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      F (smV D 1 V, smH D 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
        G (smV D 1 V, smH D 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)))
    (v : HVF D 1 × HF D 0 1) : F v = G v := by
  have hv : v ∈ closure ({x | ∃ V, SmoothVF D V ∧ smV D 1 V = x} ×ˢ
      {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
        smH D 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x}) := by
    rw [closure_prod_eq]
    exact ⟨smV_dense D 1 v.1, smFun_dense D 1 v.2⟩
  have hS : ({x | ∃ V, SmoothVF D V ∧ smV D 1 V = x} ×ˢ
      {x | ∃ f : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ f ∧
        smH D 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ f) = x}) ⊆ {v | F v = G v} := by
    rintro ⟨a, b⟩ ⟨⟨V, hV, ha⟩, ⟨f, hf, hb⟩⟩
    simp only at ha hb
    subst ha hb
    exact h V f hV hf
  exact (closure_minimal hS (isClosed_eq hF hG)) hv

set_option maxHeartbeats 800000 in
/-- The two distributional identities on smooth pairs. -/
theorem dirac_dist_smooth (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (O : SolvOps D) (s : ℝ) (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    (formSCP D.toSevenManifold 1).toDistribution 0
        (O.dirac s (smV D.toSevenManifold 1 V,
          smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))).1 =
      localOperatorDualCLM (explT_diracVec D o s).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracVec D o s).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 (smV D.toSevenManifold 1 V)) +
      localOperatorDualCLM (explT_diracFun D o s).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracFun D o s).mem)
        ((formSCP D.toSevenManifold 0).toDistribution 1
          (smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))) ∧
    (formSCP D.toSevenManifold 0).toDistribution 0
        (O.dirac s (smV D.toSevenManifold 1 V,
          smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u))).2 =
      localOperatorDualCLM (explT_dstar D o).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dstar D o).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 (smV D.toSevenManifold 1 V)) := by
  have hV' : (fun x => V x : (x : D.M) → TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) ∈
      SmoothSec 7 (CoordinateSpace 7) (fun x : D.M => TangentSpace 𝓘(ℝ, CoordinateSpace 7) x) := hV
  have hw0 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hw' : (fun x => (TauCeti.RoughForm.ofFunction 𝓘₇ u) x :
      (x : D.M) → FormBundle D.toSevenManifold 0 x) ∈ SmoothSec 7 (FormFibre 0) (FormBundle D.toSevenManifold 0) :=
    (mem_SmF_iff _).2 hw0
  obtain ⟨hA, hrA⟩ := (explT_diracVec D o s).rep _ hV'
  obtain ⟨hB, hrB⟩ := (explT_diracFun D o s).rep _ hw'
  obtain ⟨hC, hrC⟩ := (explT_dstar D o).rep _ hV'
  have t1 : (vecSCP D.toSevenManifold).toDistribution 1 (smV D.toSevenManifold 1 V) =
      distOfV D.toSevenManifold V := by
    unfold smV; rw [dif_pos (memSobolev_ofVF' V hV 1)]
    exact (vecSCP D.toSevenManifold).toDistribution_ofMemSobolev 1 _
  have t2 : (formSCP D.toSevenManifold 0).toDistribution 1
      (smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) =
      distOf D.toSevenManifold (TauCeti.RoughForm.ofFunction 𝓘₇ u) := by
    unfold smH; rw [dif_pos (memSobolev_ofSection D.toSevenManifold _ hw0 1)]
    exact (formSCP D.toSevenManifold 0).toDistribution_ofMemSobolev 1 _
  rw [O.dirac_sm s V u hV hu, t1, t2]
  refine ⟨?_, ?_⟩
  · have e := diracS_eq_add D s V u hV hu
    have hμ := sdo_muGen_smooth D V hV u hu
    have hdS : TauCeti.IsSmoothForm 𝓘₇ ∞ (diracS D s V u) := by
      rw [sdo_diracS_eq D s V u]
      exact ((sdoP1_smooth D _ hμ).smul (1 - s)).add ((sdoB1_smooth D _ hμ).smul s)
    have hm := memSobolev_ofSection D.toSevenManifold (diracS D s V u) hdS 0
    show (formSCP D.toSevenManifold 1).toDistribution 0
        (smH D.toSevenManifold 1 0 (diracS D s V u)) = _
    unfold smH; rw [dif_pos hm, (formSCP D.toSevenManifold 1).toDistribution_ofMemSobolev 0 hm]
    unfold distOf distOfV
    rw [e]
    rw [BundleDistribution.ofSection_add (SmoothSec.locallyIntegrable hA)
      (SmoothSec.locallyIntegrable hB), hrA, hrB]
  · have hm := memSobolev_ofSection D.toSevenManifold
      (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V))) ((mem_SmF_iff _).1 hC) 0
    show (formSCP D.toSevenManifold 0).toDistribution 0
        (smH D.toSevenManifold 0 0 (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ V)))) = _
    unfold smH; rw [dif_pos hm, (formSCP D.toSevenManifold 0).toDistribution_ofMemSobolev 0 hm]
    unfold distOf distOfV
    exact hrC

set_option maxHeartbeats 800000 in
/-- **`dirac_dist_eq`.** For every `v = (V, u)`, the distribution of `(O.dirac s v).1` is
`T_V ∘ D₁ᵗ + T_u ∘ D₂ᵗ` and that of `(O.dirac s v).2` is `T_V ∘ (d*)ᵗ`. -/
theorem dirac_dist_eq (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (O : SolvOps D) (s : ℝ) (v : HVF D.toSevenManifold 1 × HF D.toSevenManifold 0 1) :
    (formSCP D.toSevenManifold 1).toDistribution 0 (O.dirac s v).1 =
      localOperatorDualCLM (explT_diracVec D o s).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracVec D o s).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 v.1) +
      localOperatorDualCLM (explT_diracFun D o s).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracFun D o s).mem)
        ((formSCP D.toSevenManifold 0).toDistribution 1 v.2) ∧
    (formSCP D.toSevenManifold 0).toDistribution 0 (O.dirac s v).2 =
      localOperatorDualCLM (explT_dstar D o).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dstar D o).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 v.1) := by
  refine ⟨ContinuousLinearMap.ext fun φ => ?_, ContinuousLinearMap.ext fun φ => ?_⟩
  · refine dirac_pair_dense D.toSevenManifold
      (fun v => (formSCP D.toSevenManifold 1).toDistribution 0 (O.dirac s v).1 φ)
      (fun v => (localOperatorDualCLM (explT_diracVec D o s).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracVec D o s).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 v.1) +
      localOperatorDualCLM (explT_diracFun D o s).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_diracFun D o s).mem)
        ((formSCP D.toSevenManifold 0).toDistribution 1 v.2)) φ) ?_ ?_ ?_ v
    · exact ((formSCP D.toSevenManifold 1).continuous_toDistribution_apply 0 φ).comp
        (continuous_fst.comp (O.dirac s).continuous)
    · simp only [ContinuousLinearMap.add_apply, localOperatorDualCLM_apply]
      exact (((vecSCP D.toSevenManifold).continuous_toDistribution_apply 1 _).comp continuous_fst).add
        (((formSCP D.toSevenManifold 0).continuous_toDistribution_apply 1 _).comp continuous_snd)
    · intro V u hV hu
      have := (dirac_dist_smooth D o O s V u hV hu).1
      exact congrArg (fun T => T φ) this
  · refine dirac_pair_dense D.toSevenManifold
      (fun v => (formSCP D.toSevenManifold 0).toDistribution 0 (O.dirac s v).2 φ)
      (fun v => (localOperatorDualCLM (explT_dstar D o).P
        (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dstar D o).mem)
        ((vecSCP D.toSevenManifold).toDistribution 1 v.1)) φ) ?_ ?_ ?_ v
    · exact ((formSCP D.toSevenManifold 0).continuous_toDistribution_apply 0 φ).comp
        (continuous_snd.comp (O.dirac s).continuous)
    · simp only [localOperatorDualCLM_apply]
      exact ((vecSCP D.toSevenManifold).continuous_toDistribution_apply 1 _).comp continuous_fst
    · intro V u hV hu
      have := (dirac_dist_smooth D o O s V u hV hu).2
      exact congrArg (fun T => T φ) this

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
