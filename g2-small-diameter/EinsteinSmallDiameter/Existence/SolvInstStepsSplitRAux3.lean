import EinsteinSmallDiameter.Existence.SolvInstStepsSplitDt
import EinsteinSmallDiameter.Existence.SolvInstBackOpJ
import EinsteinSmallDiameter.Existence.SolvInstOpsAux6
import EinsteinSmallDiameter.Existence.SolvInstOpsAux4
import EinsteinSmallDiameter.Existence.SolvInstJet
import EinsteinSmallDiameter.Existence.SolvInstOpsAux8
import EinsteinSmallDiameter.Existence.PairChartDefs
import EinsteinSmallDiameter.Existence.BlowupPairCoreAux5
import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux2

/-!
# Helpers 3: smoothness facts and the identities `⟪⋆Pη, 𝔤Z⟫ = ⟪𝔞(η), Z♭⟫`, `⟪B(f, df), Z♭⟫ = τ₀⁻¹⟪⋆f, 𝔤Z⟫`

Proofs for `SolvInstStepsSplitR.lean`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum}

/-- Helper `grpD_smooth_gaugeMap` (statement and use: see the module docstring). -/
theorem grpD_smooth_gaugeMap (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (D.gaugeMap Z) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  obtain ⟨_, -, -, hmem⟩ := SolvOpsAux.isWeakOp_gaugeMap D o
  exact (SolvOpsAux.mem_SmF_iff _).1 (hmem _ ((SolvOpsAux.mem_SmVF_iff Z).2 hZ)).1

/-- Helper `grpD_smooth_noether` (statement and use: see the module docstring). -/
theorem grpD_smooth_noether (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f)) := by
  have hdf := SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) hf
  have : noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f) =
      fun x => SolvOpsAux.sdoB1 D x (f x) + SolvOpsAux.sdoB2 D x ((TauCeti.mextDeriv f) x) :=
    funext fun x => SolvOpsAux.sdo_noether_eq D f (TauCeti.mextDeriv f) x
  rw [this]
  exact (SolvOpsAux.sdoB1_smooth D f hf).add (SolvOpsAux.sdoB2_smooth D _ hdf)

/-- Helper `grpD_smooth_aForm` (statement and use: see the module docstring). -/
theorem grpD_smooth_aForm (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (aForm D η) := by
  have hdf := SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) hη
  have : aForm D η = fun x => SolvOpsAux.sdoA1 D x (η x) +
      SolvOpsAux.sdoA2 D x ((TauCeti.mextDeriv η) x) :=
    funext fun x => SolvOpsAux.sdo_aForm_eq D η x
  rw [this]
  exact (SolvOpsAux.sdoA1_smooth D η hη).add (SolvOpsAux.sdoA2_smooth D _ hdf)

/-- the pairing of `⋆f` and `𝔤Z` as the integral of `inner3φ`. -/
theorem grpD_inner_star_gauge (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪S (smL D 4 f), smL D 3 (D.gaugeMap Z)⟫ =
      ∫ z, inner3φ (D.φ z.ofWithMetric) (D.gaugeMap Z z.ofWithMetric)
        (starφ (D.φ z.ofWithMetric) Models.four_add_three (atPoint (k := 4) f z.ofWithMetric))
        ∂Models.normVol D := by
  have hs : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => starφ (D.φ x) Models.four_add_three (f x)) :=
    SolvOpsAux.isSmoothForm_starLg D (a := 4) (b := 3) (by norm_num) f hf
  rw [hS f hf, inner_smL D _ _ hs (grpD_smooth_gaugeMap Z hZ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact (L2FormsAux.innerKφ_comm _ _ _).trans (grpD_inner3_eq _ _ _).symm

/-- Helper `grpD_inner_one_flat` (statement and use: see the module docstring). -/
theorem grpD_inner_one_flat (α : TauCeti.RoughForm 𝓘₇ D.M ℝ 1) (hα : TauCeti.IsSmoothForm 𝓘₇ ∞ α)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪smL D 1 α, smL D 1 (flatφ D.φ Z)⟫ =
      ∫ z, (α z.ofWithMetric) ![Z z.ofWithMetric] ∂Models.normVol D := by
  rw [inner_smL D _ _ hα (SolvOpsAux.sdo_flat_smooth D Z hZ)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have := grpD_innerK_flat (frame (D.φ z.ofWithMetric)) (α z.ofWithMetric) (Z z.ofWithMetric)
  have hv : (![Z z.ofWithMetric] : Fin 1 → E7) = fun _ => Z z.ofWithMetric := by
    funext i; fin_cases i; rfl
  exact this.trans (congrArg (fun v => α z.ofWithMetric v) hv.symm)

/-- Helper `grpD_key_P` (statement and use: see the module docstring). -/
theorem grpD_key_P (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (η : HF D.toSevenManifold 3 1)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪S (toL2 D 4 (O.P η)), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪toL2 D 1 (O.a η), smL D 1 (flatφ D.φ Z)⟫ := by
  have hcl : IsClosed {η : HF D.toSevenManifold 3 1 | ⟪S (toL2 D 4 (O.P η)), smL D 3 (D.gaugeMap Z)⟫ =
      ⟪toL2 D 1 (O.a η), smL D 1 (flatφ D.φ Z)⟫} :=
    isClosed_eq ((S.continuous.comp ((toL2 D 4).continuous.comp O.P.continuous)).inner continuous_const)
      (((toL2 D 1).continuous.comp O.a.continuous).inner continuous_const)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 3 1 η)
  rintro _ ⟨w, hw, rfl⟩
  show ⟪S (toL2 D 4 (O.P (smH D.toSevenManifold 3 1 w))), _⟫ =
    ⟪toL2 D 1 (O.a (smH D.toSevenManifold 3 1 w)), _⟫
  rw [O.P_sm w hw, O.a_sm w hw]
  have hP := isSmoothForm_P w hw
  show ⟪S (smL D 4 (D.P w)), _⟫ = ⟪smL D 1 (aForm D w), _⟫
  rw [grpD_inner_star_gauge S hS _ hP Z hZ, grpD_inner_one_flat _ (grpD_smooth_aForm w hw) Z hZ]
  have h1 := integral_noether D (D.P w) hP Z hZ
  rw [noether_P D w hw] at h1
  have h2 : (∫ z, (((D.τ₀⁻¹ • aForm D w) z.ofWithMetric) ![Z z.ofWithMetric]) ∂Models.normVol D) =
      D.τ₀⁻¹ * ∫ z, (aForm D w z.ofWithMetric) ![Z z.ofWithMetric] ∂Models.normVol D := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    rfl
  rw [h2] at h1
  exact (mul_left_cancel₀ (inv_ne_zero D.τ₀_ne) h1).symm

/-- Helper `grpD_d41_sm` (statement and use: see the module docstring). -/
theorem grpD_d41_sm (O : SolvOps D) (d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0)
    (hd : ∀ f, O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (d41 f))
    (w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hw : TauCeti.IsSmoothForm 𝓘₇ ∞ w) :
    d41 (smH D.toSevenManifold 4 1 w) = smH D.toSevenManifold 5 0 (TauCeti.mextDeriv w) := by
  apply (formSCP D.toSevenManifold 5).inclusion_injective (show (-1 : ℝ) ≤ 0 by norm_num)
  have hdw := SolvOpsAux.isSmoothForm_mextDeriv' (D := D.toSevenManifold) hw
  show incl5 (d41 _) = incl5 (smH D.toSevenManifold 5 0 _)
  rw [← hd, smH_incl (by norm_num) w hw, O.d4_sm w hw]
  exact (smH_incl (by norm_num) _ hdw).symm

/-- Helper `grpD_key_B` (statement and use: see the module docstring). -/
theorem grpD_key_B (O : SolvOps D) (S : L2F D 4 →L[ℝ] L2F D 3)
    (hS : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      S (smL D 4 w) = smL D 3 (fun x => starφ (D.φ x) Models.four_add_three (w x)))
    (d41 : HF D.toSevenManifold 4 1 →L[ℝ] HF D.toSevenManifold 5 0)
    (hd : ∀ f, O.d4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f) = incl5 (d41 f))
    (f : HF D.toSevenManifold 4 1)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ⟪toL2 D 1 (O.B ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f, d41 f)),
        smL D 1 (flatφ D.φ Z)⟫ =
      D.τ₀⁻¹ * ⟪S (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f)),
        smL D 3 (D.gaugeMap Z)⟫ := by
  have hcl : IsClosed {f : HF D.toSevenManifold 4 1 |
      ⟪toL2 D 1 (O.B ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f, d41 f)),
        smL D 1 (flatφ D.φ Z)⟫ =
      D.τ₀⁻¹ * ⟪S (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion (by norm_num) f)),
        smL D 3 (D.gaugeMap Z)⟫} := by
    refine isClosed_eq ?_ ?_
    · exact ((toL2 D 1).continuous.comp (O.B.continuous.comp
        (((formSCP D.toSevenManifold 4).inclusion _).continuous.prodMk d41.continuous))).inner
        continuous_const
    · exact continuous_const.mul ((S.continuous.comp ((toL2 D 4).continuous.comp
        ((formSCP D.toSevenManifold 4).inclusion _).continuous)).inner continuous_const)
  refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 4 1 f)
  rintro _ ⟨w, hw, rfl⟩
  show ⟪toL2 D 1 (O.B ((formSCP D.toSevenManifold 4).inclusion _ (smH D.toSevenManifold 4 1 w),
      d41 (smH D.toSevenManifold 4 1 w))), _⟫ = D.τ₀⁻¹ *
    ⟪S (toL2 D 4 ((formSCP D.toSevenManifold 4).inclusion _ (smH D.toSevenManifold 4 1 w))), _⟫
  rw [smH_incl (by norm_num) w hw, grpD_d41_sm O d41 hd w hw, O.B_sm w hw]
  show ⟪smL D 1 _, _⟫ = D.τ₀⁻¹ * ⟪S (smL D 4 w), _⟫
  rw [grpD_inner_one_flat _ (grpD_smooth_noether w hw) Z hZ, grpD_inner_star_gauge S hS w hw Z hZ,
    integral_noether D w hw Z hZ]

end Existence
end EinsteinSmallDiameter
