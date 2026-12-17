import EinsteinSmallDiameter.AHL2.CutoffLeaves
import TauCeti.Geometry.Manifold.Riemannian.FormMetric

/-!
# Lemma AN6 (Green's formula with a cut-off), proof

`∫ ⟨dη, f γ⟩ dvol = −∫ ⟨η, ι_{grad f} γ⟩ dvol` for `f` smooth with compact support, `η` a smooth one-form
and `γ` a smooth coclosed two-form on `G.Y`. Tau Ceti's Green formula
`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential` (the codifferential is the
formal adjoint of `d`) applied to `η` and `f γ`, the Leibniz rule
`TauCeti.SmoothForm.coe_codifferential_funSMulₗ` (`d*(f γ) = f d*γ − ι_{grad f} γ`), and the conversion of
integrals of top forms `h • vol` into integrals against the Riemannian measure
(`TauCeti.integralTopForm_smul_riemannianVolumeForm`). The sign is Tau Ceti's: no convention enters
beyond `d*` being the adjoint of `d`.
-/

open scoped ContDiff Manifold Topology
open Bundle MeasureTheory

namespace EinsteinSmallDiameter.AHL2.AnalysisAN6Aux1

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- The pairing of two smooth forms is continuous. -/
theorem an6_continuous_inner {k : ℕ} (α α' : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) :
    Continuous (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) k (α.val y) (α'.val y)) := by
  have : IsManifold 𝓘₄ (∞ + 1) G.Y := by simpa using (inferInstance : IsManifold 𝓘₄ ∞ G.Y)
  exact (TauCeti.IsSmoothForm.contMDiff_alternatingFormInner α.isSmoothForm α'.isSmoothForm).continuous

/-- Green's formula with a cut-off (lemma AN6). -/
theorem green_cutoff_aux (f : C^∞⟮𝓘₄, G.Y; ℝ⟯) (hf : HasCompactSupport f)
    (η : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 1) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hγ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) γ = 0) :
    ∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y)
        (f y • γ.val y) ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) =
      -∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (η.val y)
        (TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ f) γ.val y)
          ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by
  have hkl : 1 + 1 + 2 = 4 := by norm_num
  have : LocallyCompactSpace G.Y := ChartedSpace.locallyCompactSpace E4 G.Y
  have : SigmaCompactSpace G.Y := sigmaCompactSpace_of_locallyCompact_secondCountable
  set β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ (1 + 1) := TauCeti.SmoothForm.funSMulₗ f γ with hβdef
  have hβval : β.val = fun y ↦ f y • γ.val y := rfl
  -- `f γ` is supported in the support of `f`.
  have hsupp : Function.support (M := E4 [⋀^Fin (1 + 1)]→L[ℝ] ℝ) (ι := G.Y) β.val ⊆ Function.support f := by
    intro y hy
    rw [Function.mem_support]
    intro h0
    exact hy (show f y • γ.val y = 0 by rw [h0, zero_smul])
  have hβc : β ∈ TauCeti.compactlySupportedForms 𝓘₄ G.Y (1 + 1) := by
    rw [TauCeti.mem_compactlySupportedForms]
    exact hf.of_isClosed_subset (isClosed_tsupport _) (closure_mono hsupp)
  have hgreen := TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential
    G.orientation hkl η β (Or.inr hβc)
  -- The left side.
  have hLc : Continuous fun y : G.Y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) (1 + 1)
      ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y) (β.val y) :=
    an6_continuous_inner G (TauCeti.mextDerivₗ 𝓘₄ 1 η) β
  have hLs : HasCompactSupport fun y : G.Y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y)
      (1 + 1) ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y) (β.val y) := by
    refine hf.mono' (fun y hy ↦ subset_tsupport _ ?_)
    rw [Function.mem_support] at hy ⊢
    intro h0
    apply hy
    have hb : β.val y = 0 := show f y • γ.val y = 0 by rw [h0, zero_smul]
    exact (congrArg (TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) (1 + 1)
      ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y)) hb).trans (map_zero _)
  -- The right side.
  have hRc : Continuous fun y : G.Y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
      (η.val y) ((TauCeti.SmoothForm.codifferential G.orientation hkl β).val y) :=
    an6_continuous_inner G η (TauCeti.SmoothForm.codifferential G.orientation hkl β)
  have hRs : HasCompactSupport fun y : G.Y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1
      (η.val y) ((TauCeti.SmoothForm.codifferential G.orientation hkl β).val y) := by
    have hδc : IsCompact (tsupport (α := E4 [⋀^Fin 1]→L[ℝ] ℝ)
        (TauCeti.SmoothForm.codifferential G.orientation hkl β).val) :=
      (hf.of_isClosed_subset (isClosed_tsupport _) (closure_mono hsupp)).of_isClosed_subset
        (isClosed_tsupport _) (TauCeti.SmoothForm.tsupport_codifferential_subset G.orientation hkl β)
    refine hδc.of_isClosed_subset (isClosed_tsupport _) (closure_mono fun y hy ↦ ?_)
    rw [Function.mem_support] at hy
    intro h0
    apply hy
    exact (congrArg (TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (η.val y)) h0).trans
      (map_zero _)
  rw [TauCeti.integralTopForm_smul_riemannianVolumeForm G.orientation hLc hLs,
    TauCeti.integralTopForm_smul_riemannianVolumeForm G.orientation hRc hRs] at hgreen
  -- The Leibniz rule for `d*` and `d*γ = 0`.
  have hδval : ∀ y, (TauCeti.SmoothForm.codifferential G.orientation hkl β).val y =
      -TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ f) γ.val y := by
    intro y
    have h0 : (TauCeti.SmoothForm.codifferential G.orientation hkl γ).val y = 0 := by
      rw [hγ]; rfl
    rw [hβdef, TauCeti.SmoothForm.coe_codifferential_funSMulₗ G.orientation hkl f γ, Pi.sub_apply]
    show f y • (TauCeti.SmoothForm.codifferential G.orientation hkl γ).val y -
      TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ f) γ.val y = _
    rw [h0, smul_zero, zero_sub]
  simp only [hδval, map_neg, integral_neg] at hgreen
  exact hgreen

end EinsteinSmallDiameter.AHL2.AnalysisAN6Aux1
