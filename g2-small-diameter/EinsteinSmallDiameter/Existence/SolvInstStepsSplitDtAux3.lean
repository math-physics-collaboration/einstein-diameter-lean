import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDtAux2
import EinsteinSmallDiameter.Existence.SolvInstL2Forms
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN3
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN
import EinsteinSmallDiameter.Existence.CoreStep1AuxB5
import EinsteinSmallDiameter.Existence.BlowupKernel

/-!
# Helpers (3): the integration functional `exists_int0`
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace GrpC

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum} (O : SolvOps D)

/-- `⋆_w` of a top form at `0` is `topRatio`. -/
theorem starφ_top_eq (w : Alt 3) (c : Alt 7) :
    starφ w seven_add_zero c ![] = topRatio w c := by
  unfold starφ topRatio
  rw [pullAlt_apply]
  have h : (fun i : Fin 0 => ((frame w : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (![] i)) = ![] :=
    Subsingleton.elim _ _
  rw [h, CoreStep1AuxB.top_star, pullAlt_apply]
  have hvol : volφ w (fun i => (frame w).symm (E7.e i)) = -1 := CoreVectorVAux2.vol_aux (frame w)
  rw [hvol]
  have : (fun i => ((((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)) (E7.e i)) =
      fun i => (frame w).symm (E7.e i) := rfl
  simp only [this]
  ring

set_option maxRecDepth 200000 in
/-- `∫ d*V♭ dμ = 0` for smooth `V` (Stokes). -/
theorem intU_codiff_zero (V : (x : D.M) → TangentSpace 𝓘₇ x) (hV : SmoothVF D.toSevenManifold V) :
    D.intU (codiff1 D.φ (flatφ D.φ V)) = 0 := by
  have hβ := SolvOpsAux.starFlatL_smooth D V hV
  have h := SolvJetAux.integral_topRatio_mextDeriv D
    (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x)) hβ
  have e : ∀ z : TauCeti.WithMetric (Assembly.formMetric D),
      codiff1 D.φ (flatφ D.φ V) z.ofWithMetric =
        -topRatio (atPoint (k := 3) D.φ z.ofWithMetric)
          (atPoint (k := 7) (TauCeti.mextDeriv
            (show TauCeti.RoughForm 𝓘₇ D.M ℝ 6 from fun x => SolvOpsAux.starFlatL D x (V x)))
            z.ofWithMetric) := by
    intro z
    unfold codiff1
    rw [← starφ_top_eq]
    rfl
  unfold G2Datum.intU
  simp only [e, integral_neg, h, neg_zero]

/-- The pairing of two functions viewed as `0`-forms. -/
theorem pairK_zero (f g : D.M → ℝ) (z : TauCeti.WithMetric (Assembly.formMetric D)) :
    pairK D (TauCeti.RoughForm.ofFunction 𝓘₇ f) (TauCeti.RoughForm.ofFunction 𝓘₇ g) z =
      f z.ofWithMetric * g z.ofWithMetric := by
  unfold pairK innerKφ altInnerK
  simp [pullAlt, TauCeti.RoughForm.ofFunction]
  rfl

/-- `exists_int0`. -/
theorem exists_int0_aux : ∃ m : HF D.toSevenManifold 0 0 →L[ℝ] ℝ, m ≠ 0 ∧
    ∀ V : HVF D.toSevenManifold 1, m (O.dstar V) = 0 := by
  have hone : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.ofFunction 𝓘₇ (fun _ : D.M => (1 : ℝ))) := by
    rw [TauCeti.isSmoothForm_ofFunction_iff]; exact contMDiff_const
  let one := TauCeti.RoughForm.ofFunction 𝓘₇ (fun _ : D.M => (1 : ℝ))
  let m : HF D.toSevenManifold 0 0 →L[ℝ] ℝ :=
    (innerSL ℝ (smL D 0 one)).comp (toL2 D 0 : HF D.toSevenManifold 0 0 →L[ℝ] L2F D 0)
  have hm : ∀ h, m h = ⟪smL D 0 one, toL2 D 0 h⟫ := fun h => rfl
  refine ⟨m, ?_, ?_⟩
  · intro h0
    have h1 := hm (smH D.toSevenManifold 0 0 one)
    rw [h0] at h1
    have h2 : ⟪smL D 0 one, smL D 0 one⟫ = 1 := by
      rw [inner_smL D one one hone hone]
      haveI := normVol_isProbability D
      have e : ∀ z, pairK D one one z = 1 := fun z => by rw [pairK_zero]; norm_num
      simp only [e, integral_const]
      simp
    have : (0 : ℝ) = 1 := by
      rw [← h2]; exact h1
    exact zero_ne_one this
  · intro V
    have hcl : IsClosed {V : HVF D.toSevenManifold 1 | m (O.dstar V) = 0} :=
      isClosed_eq (m.continuous.comp O.dstar.continuous) continuous_const
    refine closure_minimal ?_ hcl (smV_dense D.toSevenManifold 1 V)
    rintro _ ⟨W, hW, rfl⟩
    show m (O.dstar (smV _ 1 W)) = 0
    rw [O.dstar_sm W hW, hm]
    have hc := dstar_smooth_aux W hW
    show ⟪smL D 0 one, smL D 0 _⟫ = 0
    rw [inner_smL D _ _ hone hc]
    have : ∀ z, pairK D one (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ W))) z =
        codiff1 D.φ (flatφ D.φ W) z.ofWithMetric := fun z => by
      rw [pairK_zero]; ring
    rw [show (∫ z, pairK D one (TauCeti.RoughForm.ofFunction 𝓘₇ (codiff1 D.φ (flatφ D.φ W))) z
        ∂Models.normVol D) = D.intU (codiff1 D.φ (flatφ D.φ W)) from
      integral_congr_ae (Filter.Eventually.of_forall this)]
    exact intU_codiff_zero W hW

end GrpC
end Existence
end EinsteinSmallDiameter
