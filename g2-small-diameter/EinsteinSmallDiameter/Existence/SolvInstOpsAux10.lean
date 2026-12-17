import EinsteinSmallDiameter.Existence.SolvInstOpsAux9
import EinsteinSmallDiameter.Assembly.EinsteinAux
import TauCeti.Geometry.Manifold.Riemannian.VolumeForm.Measure
import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.WithMetric
import EinsteinSmallDiameter.Existence.SpacesIntegrals

/-!
# WP-S6: derivation of `solvOps_intU`

`∫ u dμ = c ∫ ν(u · vol_{g_φ})` is the evaluation of the distribution `[u]` at a smooth test section
(`sdo_normVol_density`); evaluation at a fixed test is continuous on every `Hˢ`
(`continuous_toDistribution_apply`).
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace SolvOpsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem castDeg_wpair_zero {l : ℕ} (om : Alt 0) (β : Alt l) (h : 0 + l = l) :
    castDeg h (wpair om β) = (om ![]) • β := by
  ext v
  rw [castDeg_apply]
  simp only [wpair, ContinuousAlternatingMap.pairedWedge_apply_zero_left]
  have e1 : om 0 = om ![] := congrArg om (Subsingleton.elim _ _)
  have e2 : (v ∘ Fin.cast h) ∘ Fin.cast (Nat.zero_add l).symm = v := by
    funext j; simp
  simp [e1, e2]

theorem thetaMap_zero_apply {D : SevenManifold} (o : TauCeti.Manifold.Orientation 𝓘₇ D.M (Fin 7))
    (x : D.M) (β : FormBundle D 7 x) (om : FormBundle D 0 x) :
    thetaMap o 7 0 (by norm_num) x β om = (om ![]) • nuC o x β :=
  (thetaMap_apply o 7 0 _ x β om).trans
    ((congrArg (nuC o x) (castDeg_wpair_zero om β _)).trans (map_smul _ _ _))

set_option maxRecDepth 200000 in
/-- **The density of `normVol` as a smooth test section.** There are a smooth test `t` of
`TestBundle D 0` (a `0`-form `u` pairs to the density `t · u`) and a constant `c` with
`c · ∫ t(u) = ∫ u d normVol` for every smooth `u`: `t = ν(vol_{g_φ})` for the density isomorphism `ν` of
`exists_nu`, `c = vol(M)⁻¹`, and `∫ u dV_g = ∫ u dvol_g` (Tau Ceti
`integralTopForm_smul_riemannianVolumeForm`, `WithMetric.integral_comp_ofWithMetric`). -/
theorem sdo_normVol_density (D : G2Datum) :
    ∃ (t : TauCeti.BundleTest 𝓘(ℝ, CoordinateSpace 7) (FormFibre 0 →L[ℝ] ℝ)
        (TestBundle D.toSevenManifold 0)) (c : ℝ),
      ∀ u : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
        c * TauCeti.integralDensity
          (fun x => t x ((TauCeti.RoughForm.ofFunction 𝓘₇ u x : FormBundle D.toSevenManifold 0 x))) =
        D.intU u := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  let g := Assembly.formMetric D
  letI : MeasurableSpace D.M := borel D.M
  haveI : BorelSpace D.M := ⟨rfl⟩
  letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨g.toRiemannianMetric⟩
  letI : IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    inferInstanceAs (letI : RiemannianBundle (fun x : D.M => TangentSpace 𝓘₇ x) := ⟨g.toRiemannianMetric⟩
      IsContMDiffRiemannianBundle 𝓘₇ ∞ E7 (fun x : D.M => TangentSpace 𝓘₇ x))
  letI : IsContinuousRiemannianBundle E7 (fun x : D.M => TangentSpace 𝓘₇ x) :=
    Bundle.instIsContinuousRiemannianBundle g.toContinuousRiemannianMetric
  have hγ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.riemannianVolumeForm o) :=
    TauCeti.isSmoothForm_riemannianVolumeForm (n := ∞) o
  have hγ' : (fun x => TauCeti.riemannianVolumeForm o x : (x : D.M) → FormBundle D.toSevenManifold 7 x) ∈
      SmF D.toSevenManifold 7 := (mem_SmF_iff _).2 hγ
  have hs : (fun x => thetaMap o 7 0 (by norm_num) x (TauCeti.riemannianVolumeForm o x) :
      (x : D.M) → TestBundle D.toSevenManifold 0 x) ∈
      SmoothSec 7 (FormFibre 0 →L[ℝ] ℝ) (TestBundle D.toSevenManifold 0) :=
    (thetaMap_smooth o 7 0 (by norm_num)).apply_mem hγ'
  let sec : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace 7); FormFibre 0 →L[ℝ] ℝ, TestBundle D.toSevenManifold 0⟯ :=
    ⟨fun x => thetaMap o 7 0 (by norm_num) x (TauCeti.riemannianVolumeForm o x), hs⟩
  have hcomp : sec ∈ ContMDiffSection.compactlySupported 𝓘(ℝ, CoordinateSpace 7)
      (FormFibre 0 →L[ℝ] ℝ) ∞ (TestBundle D.toSevenManifold 0) :=
    isCompact_univ.of_isClosed_subset sec.isClosed_tsupport (Set.subset_univ _)
  refine ⟨TauCeti.BundleTest.ofCompactlySupported _ _ _ ⟨sec, hcomp⟩,
    ((TauCeti.riemannianVolume 𝓘₇ (TauCeti.WithMetric g) Set.univ)⁻¹).toReal, fun u hu => ?_⟩
  have hu' : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => u x • TauCeti.riemannianVolumeForm o x) :=
    hγ.fun_smul hu
  have h1 : (fun x => (TauCeti.BundleTest.ofCompactlySupported _ _ _ ⟨sec, hcomp⟩) x
      ((TauCeti.RoughForm.ofFunction 𝓘₇ u x : FormBundle D.toSevenManifold 0 x))) =
      fun x => nuC o x (u x • TauCeti.riemannianVolumeForm o x) := by
    funext x
    exact (thetaMap_zero_apply o x (TauCeti.riemannianVolumeForm o x)
      (TauCeti.RoughForm.ofFunction 𝓘₇ u x)).trans (map_smul (nuC o x) (u x) _).symm
  rw [h1, nuC_int o _ hu',
    TauCeti.integralTopForm_smul_riemannianVolumeForm o hu.continuous (HasCompactSupport.of_compactSpace u)]
  have h2 := TauCeti.WithMetric.integral_comp_ofWithMetric g (fun x => u x)
  unfold G2Datum.intU Models.normVol
  rw [integral_smul_measure, h2]
  rfl


variable (D : G2Datum)

/-- The statement of `solvOps_intU`: `u ↦ ∫ u dμ` is evaluation of
the distribution at the smooth test `c · t` (continuous on every `Hˢ`). -/
theorem solvOps_intU_derived : ∃ I : HF D.toSevenManifold 0 1 →L[ℝ] ℝ,
    ∀ u, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u →
      I (smH _ 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) = D.intU u := by
  obtain ⟨t, c, ht⟩ := sdo_normVol_density D
  let ev : HF D.toSevenManifold 0 1 →L[ℝ] ℝ :=
    { toFun := fun w => (formSCP D.toSevenManifold 0).toDistribution 1 w t
      map_add' := fun a b => by simp
      map_smul' := fun r a => by simp
      cont := (formSCP D.toSevenManifold 0).continuous_toDistribution_apply 1 t }
  refine ⟨c • ev, fun u hu => ?_⟩
  have hw : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.ofFunction 𝓘₇ u) :=
    TauCeti.isSmoothForm_ofFunction_iff.2 hu
  have hm := memSobolev_ofSection D.toSevenManifold (TauCeti.RoughForm.ofFunction 𝓘₇ u) hw 1
  have hloc := smF_locInt (D := D.toSevenManifold) (k := 0) _
    ((mem_SmF_iff (TauCeti.RoughForm.ofFunction 𝓘₇ u)).2 hw)
  rw [← ht u hu]
  show c * (formSCP D.toSevenManifold 0).toDistribution 1
    (smH D.toSevenManifold 0 1 (TauCeti.RoughForm.ofFunction 𝓘₇ u)) t = _
  unfold smH
  rw [dif_pos hm, (formSCP D.toSevenManifold 0).toDistribution_ofMemSobolev 1 hm]
  exact congrArg (c * ·) (BundleDistribution.ofSection_apply hloc t)

end SolvOpsAux
end Existence
end EinsteinSmallDiameter
