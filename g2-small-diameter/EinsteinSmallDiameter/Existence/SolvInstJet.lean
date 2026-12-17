import EinsteinSmallDiameter.Existence.SolvInstOps
import EinsteinSmallDiameter.Existence.PackageFieldsAux
import EinsteinSmallDiameter.Existence.SolvInstJetAuxG
import EinsteinSmallDiameter.Existence.SolvInstJetAuxM
import EinsteinSmallDiameter.Existence.SolvInstJetAuxN4b
import EinsteinSmallDiameter.Existence.JetIdentityNoether

/-!
# Layer 3: the first-jet and integral identities used at fixed index

All are identities between smooth forms on a datum; the weak versions on Sobolev spaces follow by
density/continuity (inside the step lemmas, `SolvInstSteps.lean`). Overlap with the L2 package
(`PackageFields.lean`): `exists_noether` uses the lemma on B and P and the Dirac lemma, (iv), only through estimates
(`‖B(Pη)‖ ≤ ε‖η‖`, `‖B(μv) - 𝔻v‖ ≤ ε‖v‖`); the identities below are the exact statements behind
them, so they can be reused in `exists_noether`.

* `noether_P` — the lemma on B and P: `τ₀⁻¹B_φ(Pη)/vol = τ₀⁻¹𝔞(η)`.
* `P_gaugeMap` — the gauge lemma, (i): `P_φ(L_Zφ) = L_Z T₁(φ)` (Cartan form).
* `mextDeriv_muGen` — `dμ = 0`.
* `noether_mu` — the Dirac lemma, (iv): `τ₀⁻¹B_φ(μ)/vol = 𝔻(V,u) + τ₀⁻¹(ι T₁)∧μ/vol`.
* `integral_noether` — `∫ τ₀⁻¹B_φ(f)(Z)/vol dμ = τ₀⁻¹∫⟨L_Zφ, ⋆f⟩ dμ` (Stokes).
-/

open scoped Manifold ContDiff
open MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable (D : G2Datum)

/-- **Lemma on B and P.** For smooth `η`, `τ₀⁻¹B_φ(P_φη)/vol = τ₀⁻¹ 𝔞(η)`, i.e.
`noetherForm φ τ₀ (Pη) (d(Pη)) = τ₀⁻¹ • aForm D η`. Proof plan: the
Noether identity `B_{φ'}(T₁(φ')) = 0` for every smooth positive `φ'` (from
the identity lemma for positive three-forms as a first-jet identity) applied to `φ + tη`, differentiated at `t = 0`
(`HasDerivAt` of `t ↦ T₁(φ + tη)` is `Pη`, by `T₁_add` and `thetaRem` being quadratic);
`dT₁ = -τ₀T₂`. Alternatively: a direct derivation from the linearisation of
the identity lemma for positive three-forms plus `ι_Z(dφ∧dη) = 0`. -/
theorem noether_P (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ ∞ η) :
    noetherForm D.φ D.τ₀ (D.P η) (TauCeti.mextDeriv (D.P η)) = D.τ₀⁻¹ • aForm D η := by
  exact JetNoether.np_main D η hη

/-- **Gauge lemma, (i).** For a smooth vector field `Z`,
`P_φ(L_Zφ) = L_Z T₁(φ) = d(ι_Z T₁) + ι_Z dT₁`. Proof plan: `P(L_Zφ) = dL_Zφ - τ₀Θ'(L_Zφ)`,
`dL_Zφ = L_Z dφ` (Cartan, `d∘d = 0`), and `Θ'_φ(L_Zφ) = L_Z(Θ(φ))` (chain rule in a chart:
`L_Z = Z^i∂_i + (∂Z)·` on forms, plus infinitesimal `GL(7)`-equivariance of `Θ`,
`fderiv_Theta_derivAct`). -/
theorem P_gaugeMap (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    D.P (D.gaugeMap Z) = fun x => atPoint (k := 4)
      (TauCeti.mextDeriv (TauCeti.RoughForm.interior Z D.T₁)) x +
      atPoint (k := 4) (TauCeti.RoughForm.interior Z (TauCeti.mextDeriv D.T₁)) x :=
  SolvJetAux.P_gaugeMap' D Z hZ

/-- **Lemma. `dμ = 0`.** `μ(V,u)` is exact: `d(muGen φ V u) = 0` for smooth `V, u`
(`TauCeti.mextDeriv_mextDeriv`-type `d∘d = 0` for `C²` forms). -/
theorem mextDeriv_muGen (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    TauCeti.mextDeriv (muGen D.φ V u) = 0 := by
  have hΘ := isSmoothForm_Theta D.φ D.smooth D.positive
  have h1 : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.interior V (fun y => (Theta (D.φ y) : Alt 4))) := hΘ.interior hV
  have h2 : TauCeti.IsSmoothForm 𝓘₇ ∞ (fun x => u x • D.φ x) := D.smooth.fun_smul hu
  have h3 := h1.add h2
  unfold muGen
  exact TauCeti.SmoothForm.mextDeriv_mextDeriv
    (⟨_, h3.mem_smoothBundleForms⟩ : TauCeti.SmoothForm 𝓘₇ D.M ℝ 3)

/-- **Dirac lemma, (iv).** For smooth `(V,u)`:
`τ₀⁻¹B_φ(μ)/vol = 𝔻(V,u) + τ₀⁻¹(ι_Z T₁)∧μ/vol`, `μ = μ_φ(V,u)`. Proof plan: `dμ = 0`
(`mextDeriv_muGen`), so `B_φ(μ)(Z) = (ι_Z dφ)∧μ`, and `dφ = τ₀ψ + T₁`; unfold `noetherForm`,
`diracForm`, `basisForm` (linear in the values). -/
theorem noether_mu (V : (x : D.M) → TangentSpace 𝓘₇ x) (u : D.M → ℝ)
    (hV : SmoothVF D.toSevenManifold V) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ u) :
    noetherForm D.φ D.τ₀ (muGen D.φ V u) 0 = fun x => atPoint (k := 1) (diracForm D.φ V u) x +
      D.τ₀⁻¹ • basisForm fun Z => topRatio (D.φ x)
        (ContinuousAlternatingMap.wedge ((D.T₁ x).curryLeft Z) (atPoint (k := 4) (muGen D.φ V u) x)) :=
  SolvJetAux.noether_mu' D V u

/-- **Lemma. Noether duality.** For a smooth 4-form `f` and a smooth vector
field `Z`: `∫ (τ₀⁻¹B_φ(f)/vol)(Z) dμ = τ₀⁻¹ ∫ ⟨L_Zφ, ⋆_φ f⟩_φ dμ`, i.e. `B_φ(f)/vol = 𝔤*_φ(⋆f)`
weakly. Proof plan: `B_φ(f)(Z) = (L_Zφ)∧f - d((ι_Zφ)∧f)` (Leibniz, Cartan), Stokes on the closed
`M` (`TauCeti.integralTopForm_mextDeriv_eq_zero`), and `α∧f = ⟨α, ⋆f⟩ vol` for a 3-form `α`
(`Orientation.wedge_formHodgeStar_apply` transported by `frame`); `normVol` is a constant multiple
of the volume of `g_φ`. (Sign conventions: `⋆⋆ = 1` on `Λ³, Λ⁴` in dimension 7; to be confirmed
against `starφ` when proving.) -/
theorem integral_noether (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hf : TauCeti.IsSmoothForm 𝓘₇ ∞ f)
    (Z : (x : D.M) → TangentSpace 𝓘₇ x) (hZ : SmoothVF D.toSevenManifold Z) :
    ∫ z, (noetherForm D.φ D.τ₀ f (TauCeti.mextDeriv f) z.ofWithMetric) ![Z z.ofWithMetric]
        ∂Models.normVol D =
      D.τ₀⁻¹ * ∫ z, inner3φ (D.φ z.ofWithMetric) (D.gaugeMap Z z.ofWithMetric)
        (starφ (D.φ z.ofWithMetric) Models.four_add_three (atPoint (k := 4) f z.ofWithMetric))
        ∂Models.normVol D :=
  SolvJetAux.nj_integral_noether D f hf Z hZ

end Existence
end EinsteinSmallDiameter
