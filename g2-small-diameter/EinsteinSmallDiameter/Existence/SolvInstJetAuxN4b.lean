import EinsteinSmallDiameter.Existence.SolvInstJetAuxN
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN4a
import EinsteinSmallDiameter.Existence.SpacesIntegrals
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN3

/-!
# `SolvInstJet.integral_noether` (Noether duality)

`nj_noether_pt`: pointwise `noetherForm(f)(Z) = τ₀⁻¹ (⟨L_Zφ, ⋆f⟩ - topRatio(d(ι_Zφ ∧ f)))`
(`noether_leibniz`, `topRatio_wedge_eq_inner3φ`, `nj_nf_eval`); `nj_integral_noether`: integrate, the exact
part has integral zero (`nj_integral_mextDeriv`); integrability by continuity (`siaI_continuous`,
`sia_continuous_natural`).
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory
namespace EinsteinSmallDiameter
namespace Existence
local notation "𝓘₇" => 𝓘(ℝ, E7)
namespace SolvJetAux
open G2 E7

theorem nj_gauge_smooth (D : G2Datum) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) : TauCeti.IsSmoothForm 𝓘₇ ∞ (D.gaugeMap Z) := by
  have hint : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior Z D.φ) := D.smooth.interior hZ
  have hd1 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.φ)) :=
    TauCeti.isSmoothForm_mextDeriv hint (by simp)
  have hdφ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv D.φ) :=
    TauCeti.isSmoothForm_mextDeriv D.smooth (by simp)
  have hd2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.φ)) :=
    hdφ.interior hZ
  exact hd1.add hd2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem nj_noether_pt (D : G2Datum) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) (x : D.M) :
    (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f) x) ![Z x] =
      D.τ₀⁻¹ * (inner3φ (D.φ x) (D.gaugeMap Z x)
          (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) f x)) -
        topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
          (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f)) x)) := by
  have e := nj_nf_eval D.φ D.τ₀ f (TauCeti.mextDeriv f) x (Z x)
  have hl := noether_leibniz D f hf Z hZ x
  have hw := topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three)
    (atPoint (k := 3) D.φ x) (atPoint (k := 3) (D.gaugeMap Z) x) (atPoint (k := 4) f x)
  have h3 := hl.trans (congrArg (fun r => r - topRatio (atPoint (k := 3) D.φ x)
    (atPoint (k := 7) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f)) x)) hw)
  refine e.trans ?_
  exact congrArg (fun r => D.τ₀⁻¹ * r) h3

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
theorem nj_integral_noether (D : G2Datum) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f) (Z : (x : D.M) → TangentSpace 𝓘₇ x)
    (hZ : SmoothVF D.toSevenManifold Z) :
    ∫ z, (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f) z.ofWithMetric) ![Z z.ofWithMetric]
        ∂Models.normVol D =
      D.τ₀⁻¹ * ∫ z, inner3φ (D.φ z.ofWithMetric) (D.gaugeMap Z z.ofWithMetric)
        (starφ (D.φ z.ofWithMetric) Models.four_add_three (atPoint (k := 4) f z.ofWithMetric))
        ∂Models.normVol D := by
  have hint : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.RoughForm.interior Z D.φ) := D.smooth.interior hZ
  have hβ : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f :
        TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4)) := TauCeti.IsSmoothForm.wedge hint hf
  have hdβ : TauCeti.IsSmoothForm 𝓘₇ ∞ (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f :
        TauCeti.RoughForm 𝓘₇ D.M ℝ (2 + 4))) := TauCeti.isSmoothForm_mextDeriv hβ (by simp)
  let A : D.M → ℝ := fun x => inner3φ (D.φ x) (D.gaugeMap Z x)
    (starφ (D.φ x) Models.four_add_three (atPoint (k := 4) f x))
  let B : D.M → ℝ := fun x => topRatio (atPoint (k := 3) D.φ x) (atPoint (k := 7) (TauCeti.mextDeriv
      (TauCeti.RoughForm.wedge (TauCeti.RoughForm.interior Z D.φ) f)) x)
  have hB : Continuous B := by
    have hG : ContinuousOn (fun p : Alt 3 × Alt 3 × Alt 7 => topRatio p.1 p.2.2) {p | IsPositive p.1} :=
      (sdo_contDiffOn_topRatioG (f := fun p : Alt 3 × Alt 3 × Alt 7 => p.1)
        (g := fun p : Alt 3 × Alt 3 × Alt 7 => p.2.2) contDiff_fst.contDiffOn
        (contDiff_snd.comp contDiff_snd).contDiffOn (fun p hp => hp)).continuousOn
    exact sia_continuous_natural (M := D.M) (k₁ := 3) (k₂ := 7) (fun w _ b => topRatio w b) hG
      (fun w hw B a b => sia_topRatio_natural hw B b) D.φ (D.smooth.of_le (by simp)) D.positive
      D.φ (D.smooth.of_le (by simp)) _ (hdβ.of_le (by simp))
  have hA : Continuous A := by
    have h := siaI_continuous D (D.gaugeMap Z) ((nj_gauge_smooth D Z hZ).of_le (by simp)) f
      (hf.of_le (by simp))
    have hAeq : ∀ x, siaI D (D.gaugeMap Z) f x = A x := fun x =>
      (topRatio_wedge_eq_inner3φ (four_add_three := Models.four_add_three)
        (atPoint (k := 3) D.φ x) (atPoint (k := 3) (D.gaugeMap Z) x) (atPoint (k := 4) f x))
    exact h.congr hAeq
  have hB0 : ∫ z, B z.ofWithMetric ∂Models.normVol D = 0 :=
    nj_integral_mextDeriv D _ hβ
  have hAi := D.intU_integrable A hA
  have hBi := D.intU_integrable B hB
  have hcongr : ∫ z, (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f) z.ofWithMetric)
        ![Z z.ofWithMetric] ∂Models.normVol D =
      ∫ z, D.τ₀⁻¹ * (A z.ofWithMetric - B z.ofWithMetric) ∂Models.normVol D := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact nj_noether_pt D f hf Z hZ z.ofWithMetric
  rw [hcongr, integral_const_mul, integral_sub hAi hBi, hB0, sub_zero]

end SolvJetAux
end Existence
end EinsteinSmallDiameter
