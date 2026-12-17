import EinsteinSmallDiameter.Existence.SolvInstRegWAux3
import EinsteinSmallDiameter.Existence.SolvInstBackOpDFin
import EinsteinSmallDiameter.Existence.SolvInstBackOpGJ
import EinsteinSmallDiameter.Existence.SpacesFlat
import EinsteinSmallDiameter.Existence.SolvInstRegWAux5

/-!
# `dRegW`, auxiliary file 4: smooth vector fields with prescribed `♭`, and the assembly

`exists_smooth_flat`: every smooth 1-form is `Z♭` for a smooth vector field `Z`.
`dRegW_aux`: the weak `𝒟`-regularity from `L²`, with `IsCodiffK` replaced by the identical body
`CodK` and with `exists_codiffK` as a hypothesis (`SolvInstStepsSplitRegW` imports this file); the adjointness of
`𝔤*` and `𝔤` on smooth data is `gauge_adj_sm` of `SolvInstRegWAux5.lean`.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti TauCeti.BundleTest MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence
namespace RegWA

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

open L2TAux SolvOpsAux

variable (D : G2Datum)

/-- `flatL` is bijective on every fibre. -/
theorem flatL_bijective (x : D.M) : Function.Bijective (flatL D x) := by
  refine ⟨flatL_injective D x, fun a => ?_⟩
  obtain ⟨V, hV⟩ := exists_flatφ_eq D.φ (fun _ => (a : Alt 1))
  exact ⟨V x, (flatL_apply D V x).trans (congrFun hV x)⟩

/-- Every smooth 1-form is `Z♭` for a smooth vector field `Z`. -/
theorem exists_smooth_flat (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ 1) (hχ : TauCeti.IsSmoothForm 𝓘₇ ∞ χ) :
    ∃ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z ∧ flatφ D.φ Z = χ := by
  obtain ⟨B, hBs, hB⟩ := smoothHom_inverse (smoothHom_flatL D) (flatL_bijective D)
  have hχs : (fun x => χ x : (x : D.M) → FormBundle D.toSevenManifold 1 x) ∈
      SmoothSec 7 (FormFibre 1) (FormBundle D.toSevenManifold 1) := hχ
  have hZ := hBs.apply_mem hχs
  refine ⟨fun x => B x (χ x), (mem_SmVF_iff _).1 hZ, ?_⟩
  funext x
  exact (flatL_apply D (fun x => B x (χ x)) x).symm.trans (hB x (χ x))

/-- The body of `IsCodiffK` (`SolvInstStepsSplitRegW.lean`), repeated here to avoid an import cycle. -/
def CodK (D : G2Datum) (k : ℕ) (χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (χ' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) : Prop :=
  TauCeti.IsSmoothForm 𝓘₇ ∞ χ ∧ TauCeti.IsSmoothForm 𝓘₇ ∞ χ' ∧
    ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ k, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      ⟪smL D (k + 1) (TauCeti.mextDeriv w), smL D (k + 1) χ⟫ = ⟪smL D k w, smL D k χ'⟫

set_option maxHeartbeats 1600000 in
/-- **`dRegW`, modulo `exists_codiffK` (hypothesis `hcd`).** -/
theorem dRegW_aux (T : L2F D 3 →L[ℝ] L2F D 4)
    (hT : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      T (smL D 3 w) = smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)))
    (ζ : L2F D 3) (g : L2F D 4) (e : L2F D 5)
    (hcd : ∀ (k : ℕ), k ≤ 6 → ∀ χ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1),
      TauCeti.IsSmoothForm 𝓘₇ ∞ χ → ∃ χ', CodK D k χ χ')
    (hg : ∀ χ χ', CodK D 3 χ χ' → ⟪g, smL D 4 χ⟫ = ⟪ζ, smL D 3 χ'⟫)
    (he : ∀ χ χ', CodK D 4 χ χ' → ⟪e, smL D 5 χ⟫ = ⟪g - D.τ₀ • T ζ, smL D 4 χ'⟫)
    (hs : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪ζ, smL D 3 (D.gaugeMap Z)⟫ = 0) :
    RegF 1 ((toL2 D 3).symm ζ) := by
  obtain ⟨o, -⟩ := Assembly.exists_orientation D.φ D.smooth D.positive
  set ζ0 : HF D.toSevenManifold 3 0 := (toL2 D 3).symm ζ with hζ0
  have hζ : toL2 D 3 ζ0 = ζ := (toL2 D 3).apply_symm_apply ζ
  have hΘ : ∀ w : TauCeti.RoughForm 𝓘₇ D.M ℝ 3, TauCeti.IsSmoothForm 𝓘₇ ∞ w →
      smL D 4 (fun x => (fderiv ℝ Theta (D.φ x) (w x) : Alt 4)) = T (smL D 3 w) :=
    fun w hw => (hT w hw).symm
  -- the three weak identities
  have eP : localOperatorDualCLM (explT_P D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_P D o).mem)
      ((formSCP D.toSevenManifold 3).toDistribution 0 ζ0) =
      (formSCP D.toSevenManifold 4).toDistribution 0 ((toL2 D 4).symm (g - D.τ₀ • T ζ)) := by
    refine comp_eq D (explT_P D o) ζ0 _ (fun χ hχ => ?_)
    obtain ⟨χ', hχ'⟩ := hcd 3 (by norm_num) χ hχ
    refine ⟨fun v => ⟪v, smL D 3 χ'⟫ - D.τ₀ * ⟪T v, smL D 4 χ⟫, ?_, ?_, ?_⟩
    · exact (continuous_id.inner continuous_const).sub
        (continuous_const.mul (T.continuous.inner continuous_const))
    · intro w hw
      show ⟪smL D 4 (D.P w), smL D 4 χ⟫ = _
      obtain ⟨-, hPw⟩ := smL_P D w hw
      rw [hPw, inner_sub_left, real_inner_smul_left, hχ'.2.2 w hw, hΘ w hw]
    · beta_reduce
      rw [hζ, (toL2 D 4).apply_symm_apply, inner_sub_left, real_inner_smul_left,
        hg χ χ' hχ']
  have eD : localOperatorDualCLM (explT_dP D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_dP D o).mem)
      ((formSCP D.toSevenManifold 3).toDistribution 0 ζ0) =
      (formSCP D.toSevenManifold 5).toDistribution 0 ((toL2 D 5).symm e) := by
    refine comp_eq D (explT_dP D o) ζ0 _ (fun χ hχ => ?_)
    obtain ⟨χ2, hχ2⟩ := hcd 4 (by norm_num) χ hχ
    obtain ⟨χ3, hχ3⟩ := hcd 3 (by norm_num) χ2 hχ2.2.1
    refine ⟨fun v => ⟪v, smL D 3 χ3⟫ - D.τ₀ * ⟪T v, smL D 4 χ2⟫, ?_, ?_, ?_⟩
    · exact (continuous_id.inner continuous_const).sub
        (continuous_const.mul (T.continuous.inner continuous_const))
    · intro w hw
      show ⟪smL D 5 (TauCeti.mextDeriv (D.P w)), smL D 5 χ⟫ = _
      obtain ⟨hPs, hPw⟩ := smL_P D w hw
      rw [hχ2.2.2 (D.P w) hPs, hPw, inner_sub_left, real_inner_smul_left, hχ3.2.2 w hw, hΘ w hw]
    · beta_reduce
      rw [hζ, (toL2 D 5).apply_symm_apply, he χ χ2 hχ2, inner_sub_left, real_inner_smul_left,
        hg χ2 χ3 hχ3]
  have eG : localOperatorDualCLM (explT_gauge D o).P
      (fun _ _ ↦ differentialOperators_section_apply_eq_zero_of_eventuallyEq (explT_gauge D o).mem)
      ((formSCP D.toSevenManifold 3).toDistribution 0 ζ0) =
      (formSCP D.toSevenManifold 1).toDistribution 0 0 := by
    refine comp_eq D (explT_gauge D o) ζ0 _ (fun χ hχ => ?_)
    obtain ⟨Z, hZ, hZχ⟩ := exists_smooth_flat D χ hχ
    refine ⟨fun v => ⟪v, smL D 3 (D.gaugeMap Z)⟫, continuous_id.inner continuous_const, ?_, ?_⟩
    · intro w hw
      show ⟪smL D 1 (gaugeForm1 D.φ w), smL D 1 χ⟫ = _
      rw [← hZχ]
      exact gauge_adj_sm D Z hZ w hw
    · beta_reduce
      rw [hζ, hs Z hZ, map_zero, inner_zero_left]
  -- local regularity
  set T0 := (formSCP D.toSevenManifold 3).toDistribution 0 ζ0 with hT0
  have hm : (formSCP D.toSevenManifold 3).MemSobolev 1 T0 := by
    rw [show (1 : ℝ) = 0 + 1 by norm_num, SquareChartPartition.memSobolev_iff_forall_isLocallySobolevAt]
    intro x
    refine dLocalReg D o (d_hinj D) (t := 0) ?_ ?_ ?_
    · rw [eP]
      exact ((formSCP D.toSevenManifold 4).memSobolev_iff_forall_isLocallySobolevAt.1
        ((formSCP D.toSevenManifold 4).memSobolev_toDistribution 0 _)) x
    · rw [eD]
      exact ((formSCP D.toSevenManifold 5).memSobolev_iff_forall_isLocallySobolevAt.1
        ((formSCP D.toSevenManifold 5).memSobolev_toDistribution 0 _)) x
    · rw [eG]
      exact ((formSCP D.toSevenManifold 1).memSobolev_iff_forall_isLocallySobolevAt.1
        ((formSCP D.toSevenManifold 1).memSobolev_toDistribution 0 _)) x
  refine ⟨by norm_num, (formSCP D.toSevenManifold 3).ofMemSobolev 1 hm, ?_⟩
  apply (formSCP D.toSevenManifold 3).toDistribution_injective 0
  rw [(formSCP D.toSevenManifold 3).toDistribution_inclusion,
    (formSCP D.toSevenManifold 3).toDistribution_ofMemSobolev _ hm]

end RegWA
end Existence
end EinsteinSmallDiameter
