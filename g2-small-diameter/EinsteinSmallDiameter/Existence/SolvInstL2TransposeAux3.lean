import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux2

/-!
# Helpers for `l2_transpose` (part 3): the Riemannian volume form of `g_φ` as a smooth top form,
and the integral of `g · vol_{g_φ}` against `normVol`
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace L2TAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- The Riemannian volume form of the metric `g_φ` (`Assembly.formMetric D`). -/
noncomputable def volG (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    TauCeti.RoughForm 𝓘₇ D.M ℝ 7 :=
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
    ⟨(Assembly.formMetric D).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
      ⟨(Assembly.formMetric D).toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle (Assembly.formMetric D).toContinuousRiemannianMetric
  TauCeti.riemannianVolumeForm o

set_option maxRecDepth 200000 in
theorem volG_smooth (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ (volG D o) := by
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
    ⟨(Assembly.formMetric D).toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) :=
      ⟨(Assembly.formMetric D).toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle (Assembly.formMetric D).toContinuousRiemannianMetric
  exact TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) o

set_option maxRecDepth 200000 in
/-- For smooth `g`: `∫ ν((c g) · vol_{g_φ}) = ∫ g d normVol`, `c = vol(M)⁻¹`. -/
theorem density_volG (D : G2Datum) (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7)) :
    ∃ c : ℝ, ∀ g : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ g →
      TauCeti.integralDensity (fun x => SolvOpsAux.nuC o x ((c * g x) • volG D o x)) = D.intU g := by
  let gm := Assembly.formMetric D
  letI : MeasurableSpace D.M := borel D.M
  haveI : BorelSpace D.M := ⟨rfl⟩
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨gm.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨gm.toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle gm.toContinuousRiemannianMetric
  have hγ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.riemannianVolumeForm o) :=
    TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) o
  set c : ℝ := ((TauCeti.riemannianVolume 𝓘₇ (TauCeti.WithMetric gm) Set.univ)⁻¹).toReal with hc
  refine ⟨c, fun u hu => ?_⟩
  have hcu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun x => c * u x) := contMDiff_const.mul hu
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => (c * u x) • TauCeti.riemannianVolumeForm o x) :=
    hγ.fun_smul hcu
  have h1 : (fun x => SolvOpsAux.nuC o x ((c * u x) • volG D o x)) =
      fun x => SolvOpsAux.nuC o x ((c * u x) • TauCeti.riemannianVolumeForm o x) := rfl
  rw [h1, SolvOpsAux.nuC_int o _ hu',
    TauCeti.integralTopForm_smul_riemannianVolumeForm o hcu.continuous (HasCompactSupport.of_compactSpace _)]
  have h2 := TauCeti.WithMetric.integral_comp_ofWithMetric gm (fun x => u x)
  unfold G2Datum.intU Models.normVol
  rw [integral_smul_measure, h2, integral_const_mul]
  rfl

end L2TAux
end Existence
end EinsteinSmallDiameter
