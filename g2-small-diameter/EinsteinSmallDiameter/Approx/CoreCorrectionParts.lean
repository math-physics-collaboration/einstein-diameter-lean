import EinsteinSmallDiameter.Approx.Core
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY
import EinsteinSmallDiameter.Approx.CoreCorrectionAux
import EinsteinSmallDiameter.Approx.CoreCorrectionPsi
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB2
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB3
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxB5
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxC
import EinsteinSmallDiameter.Approx.CoreCorrectionAuxC2

/-!
# Decomposition of `exists_coreCorrection` (the core-structure lemma, (Y3))

Here `φ₁ = −2λ³¹∧μ₂ − 2λ¹²∧μ₃ + Ψ` with `μᵢ = ½ε_{ijk} ι_{ξ_j}W_k` (so `dμᵢ = Wᵢ` by Cartan and
`L_{ξ_j}W_k = ε_{jkl}W_l`) and `dΨ = −W₁∧W₁ = −2vol_Y` (`Ψ = ⋆_Y(9ι_{ξ₁}W₁ − 4ι_{ξ₂}W₂ − 4ι_{ξ₃}W₃)`, (Y3)).
Since `dλ³¹ = dλ¹² = 0` and `dλ¹ = −2m̃λ²³`, `d(φ_prod + m̃φ₁) = τ₀ψ_prod`.

Lemmas (at unit scale on `Y`; the family uses `g_s²μ`, `g_s⁴Ψ`, whose `g_prod`-norms are `g_s|μ|`, `g_s|Ψ|`):
* `exists_mu` — `μᵢ` with `dμᵢ = Wᵢ` and `|μᵢ|_{g_Y} ≤ C(1 + r)`;
* `exists_Psi` — `Ψ` with `dΨ = −W₁∧W₁` and `|Ψ|_{g_Y} ≤ C(1 + r)`;
* `coreCorrection_of_muPsi` — the formula and the computation (generic exterior algebra on the product).
`exists_coreCorrection'` (same statement as `exists_coreCorrection`) is proved from them.

`exists_Psi` is wired to `CoreCorrectionPsi.exists_Psi'` (`Ψ = −ξ₀^♭∧W₀`);
`coreCorrection_of_muPsi` is proved from the explicit `phi1Of` and the lemmas `phi1Of_smooth`, `phi1Of_d` (A),
`phi1Of_norm` (B); `exists_coreCorrection_inv` (from lemmas) gives the concrete `phi1` with
`coreGroup`-invariance (`phi1_inv`, from `xiFlat_rot_diag`, `lam_coreGroup`): `coreGroup` acts on `Y` through
`D₂`, under which `−ξ₀^♭∧W₀` is invariant, so `ShellData.φ₁_inv` is satisfiable.
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

variable (AH : AtiyahHitchinData)

/-- The pointwise norm `|ω|_{g_Y}` of a `k`-form on `Y` (`alternatingFormInner` of the tangent space). -/
noncomputable def formNormY {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k) (y : AH.Y) : ℝ :=
  Real.sqrt (TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) k (om y) (om y))

/-- **Lemma ((Y3), Cartan).** `μᵢ = ½ε_{ijk} ι_{ξ_j}W_k` (`ξ_j = AHEndFacts.xi AH j`) is smooth, `dμᵢ = Wᵢ`
(Cartan: `d ι_ξ W = L_ξ W` since `dW = 0`; `L_{ξ_j}W_k = ε_{jkl}W_l` from `AH.W_rot` differentiated along
`rotSO3 j`), and `|μᵢ| ≤ C(1 + r)` (`|W| = √2`; `|ξ_j| ≤ C(1 + r)`: on the end `ξ_j` is the rotation field of
the Taub–NUT model up to `e^{−c r}` by `AH.endMap_rot` and `metric_close`, on `{r ≤ R₁}` compactness). -/
theorem exists_mu :
    ∃ (C : ℝ) (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1),
      (∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (μ i)) ∧
      (∀ i y, TauCeti.mextDeriv (μ i) y = (AH.W i).val y) ∧
      ∀ i y, formNormY AH (μ i) y ≤ C * (1 + AH.r y) := by
  exact CoreCorrectionAux.exists_mu_aux AH

/-- **Lemma ((Y3)).** A smooth 3-form `Ψ` on `Y` with `dΨ = −W₁∧W₁` (`= −2vol_Y`) and `|Ψ| ≤ C(1 + r)`.
Proof plan: `Ψ = ⋆_Y(9ι_{ξ₁}W₁ − 4ι_{ξ₂}W₂ − 4ι_{ξ₃}W₃)` and `dξ_j^♭∧W_j = 2vol_Y` ((Y3); proved on the
Taub–NUT end exactly and in general from `∇ξ` skew and `∇W = 0`, `AHEndFacts.xi_killing`); growth from
`|ξ| ≤ C(1 + r)`. -/
theorem exists_Psi :
    ∃ (C : ℝ) (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3), TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ Ψ ∧
      (∀ y, TauCeti.mextDeriv Ψ y = -(TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y) ∧
      ∀ y, formNormY AH Ψ y ≤ C * (1 + AH.r y) := by
  simpa [formNormY] using exists_Psi' AH

/-! ### The explicit `φ₁`

`φ₁ = −2λ³¹∧g_s²μ₂ − 2λ¹²∧g_s²μ₃ + g_s⁴Ψ` (Lean indices: `μ 1`, `μ 2`, `λ³¹ = lam 2 ∧ lam 0`,
`λ¹² = lam 0 ∧ lam 1`; a 2-form commutes with a 1-form, so `λ³¹∧μ = μ∧λ³¹ = w12 μ λ³¹`).
Computation: `dλ¹ = −2m̃λ²³`, `dλ² = dλ³ = 0`, hence `dλ³¹ = dλ¹² = d(λ¹²³) = 0`;
`d(g_s²μᵢ) = Wcᵢ`, `d(μ∧λ³¹) = dμ∧λ³¹`; `d(g_s⁴Ψ) = −Wc₀∧Wc₀`; so
`m̃dφ₁ = τ₀(λ³¹∧Wc₁ + λ¹²∧Wc₂ + ½Wc₀∧Wc₀)` and `dφ_prod = τ₀λ²³∧Wc₀`; the sum is `τ₀ψ_prod` (`τ₀ = −2m̃`).
Norms: the metric of `φ_prod` is `Σ(λⁱ)² + g_s²g_Y`, so `|g_s²μ|_{g_prod} = g_s|μ|_{g_Y}`, `|g_s⁴Ψ| = g_s|Ψ|`.

**Invariance.** `coreGroup` acts on `Y` through `rho g = diag(s₆, s₄, s₅) ∈ D₂ ⊂ SO(3)` only
(`Construction.Stabiliser.rho`). For a diagonal `h ∈ SO(3)`: `h R_j(s) h⁻¹ = R_j(h_jj s)`, so
`(rot h)^*ξ_j^♭ = h_jj ξ_j^♭`; `W_rot` gives `(rot h)^*W_k = h_kk W_k`; hence `Ψ = −ξ₀^♭∧W₀` is invariant
(`h₀₀² = 1`) and `μᵢ ↦ h_iiμᵢ` (`h_jj h_kk = h_ii`). On `N`, `λⁱ ↦ (rhoMat g)ᵢᵢ λⁱ` (the signs of `g` on
`e¹, e², e³` are forced by the invariance of `φ₀`: `(s₆, s₄, s₅)`), so every term of `φ₁` (and of `φ_prod`)
is invariant. -/

/-- A `k`-form of `Y` pulled back to the core cover by the projection to `Y`, at a point. -/
noncomputable def yForm (P : Params) {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k)
    (q : CoreCover P AH) : Alt k :=
  atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) om) q

/-- The core correction `φ₁ = −2λ³¹∧g_s²μ₂ − 2λ¹²∧g_s²μ₃ + g_s⁴Ψ` of the core-structure lemma. -/
noncomputable def phi1Of (P : Params) (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1)
    (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3 :=
  fun q ↦ ((-2 * P.gs ^ 2) • w12 (yForm AH P (μ 1) q) (w11 (lam P AH 2 q) (lam P AH 0 q)) +
    (-2 * P.gs ^ 2) • w12 (yForm AH P (μ 2) q) (w11 (lam P AH 0 q) (lam P AH 1 q)) +
    P.gs ^ 4 • yForm AH P Ψ q : Alt 3)

/-- The concrete `Ψ = −ξ₀^♭∧W₀` (`CoreCorrectionPsi.exists_Psi'`). -/
noncomputable def psiY : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3 :=
  -(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val)

/-- The concrete `φ₁` (from `CoreCorrectionAux.muForm` and `psiY`). -/
noncomputable def phi1 (P : Params) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3 :=
  phi1Of AH P (fun i ↦ (CoreCorrectionAux.muForm AH i).val) (psiY AH)

/-- `phi1Of` as a combination of wedges of rough forms (definitional unfolding). -/
theorem phi1Of_eq_rough (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1)
    (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3) :
    phi1Of AH P μ Ψ =
      ((-2 * P.gs ^ 2) • (TauCeti.RoughForm.wedge (YFC P AH (μ 1))
          (TauCeti.RoughForm.wedge (LamC P AH 2) (LamC P AH 0)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) +
        (-2 * P.gs ^ 2) • (TauCeti.RoughForm.wedge (YFC P AH (μ 2))
          (TauCeti.RoughForm.wedge (LamC P AH 0) (LamC P AH 1)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) +
        P.gs ^ 4 • YFC P AH Ψ) := by
  funext q
  simp only [phi1Of, Pi.add_apply, Pi.smul_apply]
  rfl


/-- **Lemma.** `φ₁` is smooth: `lam` (pull-back of the smooth `lamN` by the smooth projection),
`yForm` of smooth forms (`TauCeti` pull-back of smooth forms), wedges and sums of smooth forms. -/
theorem phi1Of_smooth (P : Params) (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1)
    (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3)
    (hμs : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (μ i)) (hΨs : TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ Ψ) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phi1Of AH P μ Ψ) := by
  rw [phi1Of_eq_rough]
  exact ((((cc_yfc_smooth P AH (hμs 1)).wedge ((cc_lamC_smooth P AH 2).wedge (cc_lamC_smooth P AH 0))).smul _).add
    (((cc_yfc_smooth P AH (hμs 2)).wedge ((cc_lamC_smooth P AH 0).wedge (cc_lamC_smooth P AH 1))).smul _)).add
    ((cc_yfc_smooth P AH hΨs).smul _)

/-- **Lemma ((A) the `d`-identity of the core-structure lemma).** `d(φ_prod + m̃φ₁) = τ₀ψ_prod` pointwise.
Proof plan (model: `Existence/CoreStep1Aux.lean`, `phiN_closed'`): write `phiProd`, `phi1Of`, `psiProd` as
`TauCeti.RoughForm.wedge` combinations of the smooth forms `lam i` (= pull-backs of `lamN`) and `yForm`'s;
`TauCeti.mextDeriv_wedge` (Leibniz), `mextDeriv` commutes with pull-back (`mextDeriv_mpullback`), `d lamN 0 =
−(L_T/(L₂L₃)) lamN 1 ∧ lamN 2`, `d lamN 1 = d lamN 2 = 0` (flat computation on `E3`), `d(yForm μᵢ) = yForm Wᵢ`
(`hμd`), `d(yForm Ψ) = −yForm (W₀∧W₀)` (`hΨd`), `d(yForm Wᵢ) = 0` (`AH.W_closed`); then the pointwise graded
algebra of the module docstring (`τ₀ = −2m̃`, `m̃ = L_T/(2L₂L₃)`). -/
theorem phi1Of_d (P : Params) (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1)
    (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3)
    (hμs : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (μ i)) (hμd : ∀ i y, TauCeti.mextDeriv (μ i) y = (AH.W i).val y)
    (hΨs : TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ Ψ)
    (hΨd : ∀ y, TauCeti.mextDeriv Ψ y = -(TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y) (q : CoreCover P AH) :
    atPoint (k := 4) (TauCeti.mextDeriv (fun q ↦ phiProd P AH q + Scales.mt P • phi1Of AH P μ Ψ q)) q =
      Scales.τ₀ P • atPoint (k := 4) (psiProd P AH) q := by
  have sL : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (LamC P AH i) := cc_lamC_smooth P AH
  have sW : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (YFC P AH (AH.W i).val) :=
    fun i => cc_yfc_smooth P AH (AH.W i).isSmoothForm
  have sWc : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (WcR P AH i) := fun i => ccC_sWc i
  have sM : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (YFC P AH (μ i)) := fun i => cc_yfc_smooth P AH (hμs i)
  have sD : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (YFC P AH Ψ) := cc_yfc_smooth P AH hΨs
  have dM : ∀ i, TauCeti.mextDeriv (YFC P AH (μ i)) = YFC P AH (AH.W i).val := fun i => by
    rw [ccC_dYFC P AH (hμs i)]
    congr 1
    funext y
    exact hμd i y
  have dD : TauCeti.mextDeriv (YFC P AH Ψ) = (-1 : ℝ) • (TauCeti.RoughForm.wedge (YFC P AH (AH.W 0).val)
      (YFC P AH (AH.W 0).val) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 4) := by
    rw [ccC_dYFC P AH hΨs]
    have h : TauCeti.mextDeriv Ψ = (-1 : ℝ) • (TauCeti.RoughForm.wedge (AH.W 0).val (AH.W 0).val :
        TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 4) := by
      funext y
      rw [hΨd y]
      exact (neg_one_smul ℝ _).symm
    rw [h]
    unfold YFC
    rw [TauCeti.mpullback_smul, TauCeti.mpullback_wedge]
  have e : (fun q ↦ phiProd P AH q + Scales.mt P • phi1Of AH P μ Ψ q) =
      phiProd P AH + Scales.mt P • phi1Of AH P μ Ψ := rfl
  have sA0 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.RoughForm.wedge (LamC P AH 0)
      (TauCeti.RoughForm.wedge (LamC P AH 1) (LamC P AH 2)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) :=
    (sL 0).wedge ((sL 1).wedge (sL 2))
  have sB : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.RoughForm.wedge (LamC P AH i) (WcR P AH i) :
      TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) := fun i => (sL i).wedge (sWc i)
  have sC1 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.RoughForm.wedge (YFC P AH (μ 1))
      (TauCeti.RoughForm.wedge (LamC P AH 2) (LamC P AH 0)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) :=
    (sM 1).wedge ((sL 2).wedge (sL 0))
  have sC2 : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.RoughForm.wedge (YFC P AH (μ 2))
      (TauCeti.RoughForm.wedge (LamC P AH 0) (LamC P AH 1)) : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3) :=
    (sM 2).wedge ((sL 0).wedge (sL 1))
  rw [e, ccC_phiProd_eq, phi1Of_eq_rough]
  rw [ccC_d_add4 P AH (sA0.add (((sB 0).add (sB 1)).add (sB 2)))
    ((((sC1.smul (-2 * P.gs ^ 2)).add (sC2.smul (-2 * P.gs ^ 2))).add (sD.smul (P.gs ^ 4))).smul (Scales.mt P)) q]
  rw [ccC_d_add4 P AH sA0 (((sB 0).add (sB 1)).add (sB 2)) q, ccC_d_add4 P AH ((sB 0).add (sB 1)) (sB 2) q,
    ccC_d_add4 P AH (sB 0) (sB 1) q]
  rw [ccC_d_smul4 P AH, ccC_d_add4 P AH ((sC1.smul (-2 * P.gs ^ 2)).add (sC2.smul (-2 * P.gs ^ 2))) (sD.smul (P.gs ^ 4)) q,
    ccC_d_add4 P AH (sC1.smul (-2 * P.gs ^ 2)) (sC2.smul (-2 * P.gs ^ 2)) q, ccC_d_smul4 P AH, ccC_d_smul4 P AH,
    ccC_d_smul4 P AH]
  rw [ccC_hA0, ccC_hB0, ccC_hB1, ccC_hB2, ccC_hC1 (sM 1) (dM 1), ccC_hC2 (sM 2) (dM 2), ccC_hD dD, ccC_hpsi]
  unfold Scales.τ₀
  simp only [ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right]
  module

/-- **Lemma ((B) the norm bound of the core-structure lemma).** `|φ₁|_{g_prod} ≤ C(g_s + g_s r_Y)`, `C` independent of
`P`. Proof plan: with `D_q` of `CoreTheta.theta_phiProd` (`phiProd q = pullAlt D_q (phiN Y p)`, `Y = coreYOfEnd AH`),
`formNorm (phiProd q) η = formNorm (phiN Y p) (pullAlt D_q⁻¹ η)` and `formNorm_phiN` (adapted frame
`CoreFrame.adaptedMap`): in it `λⁱ` are orthonormal and `Y`-covectors of `g_Y`-norm `a` have norm `a/g_s`;
`formNormY (μ i) = ‖μ i‖` in degree 1 (`sqrt_alternatingFormInner_self_one`), `‖Ψ‖ ≤ formNormY Ψ`
(`norm_le_sqrt_alternatingFormInner_self`); `|α∧β| ≤ C|α||β|`. E.g. `C = 4C₁' + C₂'` up to the wedge
constants, `Cᵢ' = max Cᵢ 0`. -/
theorem phi1Of_norm {C₁ C₂ : ℝ} (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1)
    (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3)
    (hμn : ∀ i y, formNormY AH (μ i) y ≤ C₁ * (1 + AH.r y)) (hΨn : ∀ y, formNormY AH Ψ y ≤ C₂ * (1 + AH.r y)) :
    ∃ C : ℝ, ∀ (P : Params) (q : CoreCover P AH),
      formNorm (atPoint (phiProd P AH) q) (atPoint (phi1Of AH P μ Ψ) q) ≤ C * (P.gs + P.gs * AH.r q.1.2) := by
  refine ⟨4 * max C₁ 0 + max C₂ 0, fun P q => ?_⟩
  have hg := P.gs_pos
  have hr := AH.r_nonneg q.1.2
  have hF := cc_formNorm_phiProd P (AHEndFacts.coreYOfEnd AH) q (atPoint (phi1Of AH P μ Ψ) q)
  have hq : atPoint (phi1Of AH P μ Ψ) q = cc_phi1Alt P.gs (yForm AH P (μ 1) q) (yForm AH P (μ 2) q)
      (yForm AH P Ψ q) (lam P AH 0 q) (lam P AH 1 q) (lam P AH 2 q) := rfl
  rw [hq, cc_phi1Alt_comp] at hF
  refine hF.trans_le ?_
  set Y := AHEndFacts.coreYOfEnd AH with hY
  set g := P.gs with hgdef
  set r := AH.r q.1.2 with hrdef
  have hA1 : ‖(yForm AH P (μ 1) q).compContinuousLinearMap (ccF P Y q)‖ ≤ ‖μ 1 q.1.2‖ * (1 / g) ^ 1 :=
    cc_yForm_opNorm_le P Y (μ 1) q
  have hA2 : ‖(yForm AH P (μ 2) q).compContinuousLinearMap (ccF P Y q)‖ ≤ ‖μ 2 q.1.2‖ * (1 / g) ^ 1 :=
    cc_yForm_opNorm_le P Y (μ 2) q
  have hΨ : ‖(yForm AH P Ψ q).compContinuousLinearMap (ccF P Y q)‖ ≤ ‖Ψ q.1.2‖ * (1 / g) ^ 3 :=
    cc_yForm_opNorm_le P Y Ψ q
  have hL : ∀ i, ‖(lam P AH i q).compContinuousLinearMap (ccF P Y q)‖ ≤ 1 := fun i => cc_lam_opNorm_le P Y i q
  have hμ1 : ‖μ 1 q.1.2‖ ≤ C₁ * (1 + r) := by
    have := hμn 1 q.1.2
    unfold formNormY at this
    rwa [ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one] at this
  have hμ2 : ‖μ 2 q.1.2‖ ≤ C₁ * (1 + r) := by
    have := hμn 2 q.1.2
    unfold formNormY at this
    rwa [ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one] at this
  have hψ : ‖Ψ q.1.2‖ ≤ C₂ * (1 + r) := by
    have := hΨn q.1.2
    unfold formNormY at this
    exact (ContinuousAlternatingMap.norm_le_sqrt_alternatingFormInner_self _).trans this
  have key := cc_phi1Alt_norm g hg.le ((yForm AH P (μ 1) q).compContinuousLinearMap (ccF P Y q))
    ((yForm AH P (μ 2) q).compContinuousLinearMap (ccF P Y q))
    ((yForm AH P Ψ q).compContinuousLinearMap (ccF P Y q))
    ((lam P AH 0 q).compContinuousLinearMap (ccF P Y q)) ((lam P AH 1 q).compContinuousLinearMap (ccF P Y q))
    ((lam P AH 2 q).compContinuousLinearMap (ccF P Y q))
  refine key.trans ?_
  have n0 := norm_nonneg ((lam P AH 0 q).compContinuousLinearMap (ccF P Y q))
  have n1 := norm_nonneg ((lam P AH 1 q).compContinuousLinearMap (ccF P Y q))
  have n2 := norm_nonneg ((lam P AH 2 q).compContinuousLinearMap (ccF P Y q))
  have m1 : ‖(yForm AH P (μ 1) q).compContinuousLinearMap (ccF P Y q)‖ *
      (‖(lam P AH 2 q).compContinuousLinearMap (ccF P Y q)‖ * ‖(lam P AH 0 q).compContinuousLinearMap (ccF P Y q)‖) ≤
      ‖μ 1 q.1.2‖ * (1 / g) := by
    have h1 : ‖(lam P AH 2 q).compContinuousLinearMap (ccF P Y q)‖ * ‖(lam P AH 0 q).compContinuousLinearMap (ccF P Y q)‖ ≤ 1 :=
      mul_le_one₀ (hL 2) n0 (hL 0)
    calc _ ≤ ‖(yForm AH P (μ 1) q).compContinuousLinearMap (ccF P Y q)‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by simpa using hA1
  have m2 : ‖(yForm AH P (μ 2) q).compContinuousLinearMap (ccF P Y q)‖ *
      (‖(lam P AH 0 q).compContinuousLinearMap (ccF P Y q)‖ * ‖(lam P AH 1 q).compContinuousLinearMap (ccF P Y q)‖) ≤
      ‖μ 2 q.1.2‖ * (1 / g) := by
    have h1 : ‖(lam P AH 0 q).compContinuousLinearMap (ccF P Y q)‖ * ‖(lam P AH 1 q).compContinuousLinearMap (ccF P Y q)‖ ≤ 1 :=
      mul_le_one₀ (hL 0) n1 (hL 1)
    calc _ ≤ ‖(yForm AH P (μ 2) q).compContinuousLinearMap (ccF P Y q)‖ * 1 :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ _ := by simpa using hA2
  have T1 : 2 * g ^ 2 * (‖(yForm AH P (μ 1) q).compContinuousLinearMap (ccF P Y q)‖ *
      (‖(lam P AH 2 q).compContinuousLinearMap (ccF P Y q)‖ * ‖(lam P AH 0 q).compContinuousLinearMap (ccF P Y q)‖)) ≤
      2 * g * ‖μ 1 q.1.2‖ := by
    calc _ ≤ 2 * g ^ 2 * (‖μ 1 q.1.2‖ * (1 / g)) := mul_le_mul_of_nonneg_left m1 (by positivity)
      _ = 2 * g * ‖μ 1 q.1.2‖ := by field_simp
  have T2 : 2 * g ^ 2 * (‖(yForm AH P (μ 2) q).compContinuousLinearMap (ccF P Y q)‖ *
      (‖(lam P AH 0 q).compContinuousLinearMap (ccF P Y q)‖ * ‖(lam P AH 1 q).compContinuousLinearMap (ccF P Y q)‖)) ≤
      2 * g * ‖μ 2 q.1.2‖ := by
    calc _ ≤ 2 * g ^ 2 * (‖μ 2 q.1.2‖ * (1 / g)) := mul_le_mul_of_nonneg_left m2 (by positivity)
      _ = 2 * g * ‖μ 2 q.1.2‖ := by field_simp
  have T3 : g ^ 4 * ‖(yForm AH P Ψ q).compContinuousLinearMap (ccF P Y q)‖ ≤ g * ‖Ψ q.1.2‖ := by
    calc _ ≤ g ^ 4 * (‖Ψ q.1.2‖ * (1 / g) ^ 3) := mul_le_mul_of_nonneg_left hΨ (by positivity)
      _ = g * ‖Ψ q.1.2‖ := by field_simp
  have hr1 : 0 ≤ 1 + r := by linarith
  have c1 : C₁ * (1 + r) ≤ max C₁ 0 * (1 + r) := mul_le_mul_of_nonneg_right (le_max_left _ _) hr1
  have c2 : C₂ * (1 + r) ≤ max C₂ 0 * (1 + r) := mul_le_mul_of_nonneg_right (le_max_left _ _) hr1
  nlinarith [mul_le_mul_of_nonneg_left (hμ1.trans c1) hg.le, mul_le_mul_of_nonneg_left (hμ2.trans c1) hg.le,
    mul_le_mul_of_nonneg_left (hψ.trans c2) hg.le]

/-- **Lemma.** The generators transform under diagonal rotations by the diagonal entry:
`(rot h)^*ξ_j^♭ = h_jj ξ_j^♭` for `h ∈ SO(3)` diagonal. Proof: `h · rotSO3 j s · h⁻¹ = rotSO3 j (h_jj s)`
(diagonal `±1` entries with product `1`; `rotAxis`), so `rot h ∘ rot (rotSO3 j s) = rot (rotSO3 j (h_jj s)) ∘ rot h`
(`rot_mul`); differentiate at `s = 0`: `d(rot h)(ξ_j y) = h_jj ξ_j (rot h y)`; `rot h` is an isometry
(`rot_isometry`, its differential preserves the inner product). Only `j = 0` is needed for `psiY`; all `j` for
`muForm`. -/
theorem xiFlat_rot_diag (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (j : Fin 3) (y : AH.Y) (v : TangentSpace 𝓘(ℝ, E4) y) :
    inner ℝ (AHEndFacts.xi AH j (AH.rot h y)) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y v) =
      d j * inner ℝ (AHEndFacts.xi AH j y) v :=
  xiFlat_rot_diag' AH h d hd j y v

/-- **Lemma.** The coframe of `N` transforms under `coreGroup` by the signs of `rho`:
`g^*λⁱ = (rhoMat g)ᵢᵢ λⁱ` on the core cover. Proof: `coreN g` is `n ↦ δ·(t₁n¹, t₂n², t₃n³)` (left translation
in `N` after a sign automorphism, `stab_prodChart`, `nPoint_apply`); `λⁱ` are left-invariant and `λⁱ ↦ tᵢλⁱ` under
the sign automorphism (needs `t₂t₃ = t₁`); the signs `(t₁, t₂, t₃)` on `e¹, e², e³` equal `(s₆, s₄, s₅)` (forced by the
invariance of the monomials `e¹⁴⁵, e³⁴⁶, e²⁵⁶` of `φ₀` under the four sign automorphisms `id, g₁, g₂, g₃`,
`Pi_signs`; table: `g₁: (−,−,+)`, `g₂: (−,+,−)`, `g₃: (+,−,−)`). -/
theorem lam_coreGroup (P : Params) (g : coreGroup) (i : Fin 3) (q : CoreCover P AH) :
    (lam P AH i (g • q)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q) =
      rhoMat g.1 i i • lam P AH i q :=
  cc_lam_coreGroup P AH g i q

section InvHelpers

theorem cc_psiY_apply (z : AH.Y) :
    psiY AH z = -ContinuousAlternatingMap.wedge (PsiParts.xiFlat AH z) ((AH.W 0).val z) := by
  unfold psiY
  show -((TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val) z) = _
  rw [TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply', ← ContinuousAlternatingMap.wedge_def]

theorem cc_psiY_rot (h : SO3) (d : Fin 3 → ℝ) (hd : (h : Matrix (Fin 3) (Fin 3) ℝ) = Matrix.diagonal d)
    (y : AH.Y) :
    (psiY AH (AH.rot h y)).compContinuousLinearMap (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y) = psiY AH y := by
  obtain ⟨p0, p1, p2, pd⟩ := cc_diag_signs h d hd
  have h00 : d 0 * d 0 = 1 := by rcases p0 with a | a <;> rw [a] <;> norm_num
  have hX : (PsiParts.xiFlat AH (AH.rot h y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y) = d 0 • PsiParts.xiFlat AH y := by
    ext v
    have hv : v = ![v 0] := by funext j; fin_cases j; rfl
    rw [hv]
    have := xiFlat_rot_diag' AH h d hd 0 y (v 0)
    exact this
  have hW : ((AH.W 0).val (AH.rot h y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y) = d 0 • (AH.W 0).val y := by
    ext v
    have hv : v = ![v 0, v 1] := by funext j; fin_cases j <;> rfl
    rw [hv]
    have := cc_W_rot_apply AH h d hd 0 y (v 0) (v 1)
    have e : (fun i : Fin 2 => mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y (![v 0, v 1] i)) =
        ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y (v 0), mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y (v 1)] := by
      funext i; fin_cases i <;> rfl
    refine (congrArg ((AH.W 0).val (AH.rot h y)) e).trans (this.trans ?_)
    rfl
  rw [cc_psiY_apply, cc_psiY_apply]
  have hneg : ∀ {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
      {n : ℕ} (a : E' [⋀^Fin n]→L[ℝ] ℝ) (L : E →L[ℝ] E'), (-a).compContinuousLinearMap L = -(a.compContinuousLinearMap L) :=
    fun a L => by ext v; rfl
  refine (hneg (E := TangentSpace 𝓘(ℝ, E4) y) (E' := TangentSpace 𝓘(ℝ, E4) (AH.rot h y)) _ (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y)).trans (congrArg Neg.neg ?_)
  refine (ContinuousAlternatingMap.wedge_compContinuousLinearMap (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot h) y) (PsiParts.xiFlat AH (AH.rot h y)) ((AH.W 0).val (AH.rot h y))).symm.trans ?_
  rw [hX, hW, ContinuousAlternatingMap.wedge_smul_left, ContinuousAlternatingMap.wedge_smul_right, smul_smul, h00, one_smul]

theorem cc_psiY_hom (g : coreGroup) (y : AH.Y) :
    ((psiY AH) (AH.rot (rho g) y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) y) = (1 : ℝ) • psiY AH y := by
  rw [one_smul]; exact cc_psiY_rot AH (rho g) _ (cc_rhoMat_diag g) y

variable (P : Params)

theorem cc_yForm_apply {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k) (q : CoreCover P AH)
    (v : Fin k → E7) :
    yForm AH P om q v = om q.1.2 (fun j => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) q (v j)) :=
  TauCeti.mpullback_apply (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E4)) (fun q : CoreCover P AH ↦ q.1.2) om q v

theorem cc_yForm_equiv {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ k) (g : coreGroup) (c : ℝ)
    (hom : ∀ y, (om (AH.rot (rho g) y)).compContinuousLinearMap
      (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) y) = c • om y) (q : CoreCover P AH) :
    (yForm AH P om (g • q)).compContinuousLinearMap
        (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q) = c • yForm AH P om q := by
  ext v
  show yForm AH P om (g • q) (fun j => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q (v j)) =
    c * yForm AH P om q v
  refine (cc_yForm_apply AH P om (g • q) _).trans (Eq.trans ?_ (congrArg (fun x => c * x) (cc_yForm_apply AH P om q v)).symm)
  have h1 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q' : CoreCover P AH ↦ q'.1.2) q :=
    ((cc_contMDiff_pi2 P AH).mdifferentiable (by simp)) q
  have h1' : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q' : CoreCover P AH ↦ q'.1.2) (g • q) :=
    ((cc_contMDiff_pi2 P AH).mdifferentiable (by simp)) _
  have h2 : MDifferentiableAt 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) q.1.2 :=
    ((AH.rot_smooth _).mdifferentiable (by simp)) _
  have h3 : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q :=
    (((core_contMDiffConstSMul P AH).contMDiff_const_smul g).mdifferentiable (by simp)) q
  have e1 := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E4)) q
    (g := fun q : CoreCover P AH ↦ q.1.2) (f := fun q' : CoreCover P AH ↦ g • q') h1' h3
  have e2 := mfderiv_comp (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E4)) (I'' := 𝓘(ℝ, E4)) q
    (g := AH.rot (rho g)) (f := fun q : CoreCover P AH ↦ q.1.2) h2 h1
  have e3 : mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E4) ((fun q : CoreCover P AH ↦ q.1.2) ∘ (fun q' : CoreCover P AH ↦ g • q')) q =
      mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E4) ((AH.rot (rho g)) ∘ (fun q : CoreCover P AH ↦ q.1.2)) q := rfl
  have chain : ∀ w, mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) (g • q)
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q w) =
      mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (AH.rot (rho g)) q.1.2 (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) q w) := by
    intro w
    have := congrArg (fun L => L w) (e1.symm.trans (e3.trans e2))
    exact this
  have key := hom q.1.2
  have := congrArg (fun L => L (fun j => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E4) (fun q : CoreCover P AH ↦ q.1.2) q (v j))) key
  simp only [chain]
  exact this

theorem phi1_inv' (g : coreGroup) (q : CoreCover P AH) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (phi1 AH P)) q =
      atPoint (phi1 AH P) q := by
  have hdet : rhoMat g.1 0 0 * rhoMat g.1 1 1 * rhoMat g.1 2 2 = 1 :=
    (cc_diag_signs (rho g) _ (cc_rhoMat_diag g)).2.2.2
  ext w
  refine (TauCeti.mpullback_apply (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (fun q' : CoreCover P AH ↦ g • q') (phi1 AH P) q w).trans ?_
  have l0 := cc_lam_coreGroup P AH g 0 q
  have l1 := cc_lam_coreGroup P AH g 1 q
  have l2 := cc_lam_coreGroup P AH g 2 q
  have y1 := cc_yForm_equiv AH P (CoreCorrectionAux.muForm AH 1).val g _ (cc_muForm_hom AH g 1) q
  have y2 := cc_yForm_equiv AH P (CoreCorrectionAux.muForm AH 2).val g _ (cc_muForm_hom AH g 2) q
  have y3 := cc_yForm_equiv AH P (psiY AH) g _ (cc_psiY_hom AH g) q
  obtain ⟨L, hL⟩ : ∃ L : E7 →L[ℝ] E7, L = mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') q := ⟨_, rfl⟩
  rw [← hL] at l0 l1 l2 y1 y2 y3
  have l0' : (lam P AH 0 (g • q)).compContinuousLinearMap L = rhoMat g.1 0 0 • lam P AH 0 q := l0
  have l1' : (lam P AH 1 (g • q)).compContinuousLinearMap L = rhoMat g.1 1 1 • lam P AH 1 q := l1
  have l2' : (lam P AH 2 (g • q)).compContinuousLinearMap L = rhoMat g.1 2 2 • lam P AH 2 q := l2
  have y1' : (yForm AH P (CoreCorrectionAux.muForm AH 1).val (g • q)).compContinuousLinearMap L =
      rhoMat g.1 1 1 • yForm AH P (CoreCorrectionAux.muForm AH 1).val q := y1
  have y2' : (yForm AH P (CoreCorrectionAux.muForm AH 2).val (g • q)).compContinuousLinearMap L =
      rhoMat g.1 2 2 • yForm AH P (CoreCorrectionAux.muForm AH 2).val q := y2
  have y3' : (yForm AH P (psiY AH) (g • q)).compContinuousLinearMap L = (1 : ℝ) • yForm AH P (psiY AH) q := y3
  have key : (cc_phi1Alt P.gs (yForm AH P (CoreCorrectionAux.muForm AH 1).val (g • q))
      (yForm AH P (CoreCorrectionAux.muForm AH 2).val (g • q)) (yForm AH P (psiY AH) (g • q))
      (lam P AH 0 (g • q)) (lam P AH 1 (g • q)) (lam P AH 2 (g • q))).compContinuousLinearMap L =
      cc_phi1Alt P.gs (yForm AH P (CoreCorrectionAux.muForm AH 1).val q)
      (yForm AH P (CoreCorrectionAux.muForm AH 2).val q) (yForm AH P (psiY AH) q)
      (lam P AH 0 q) (lam P AH 1 q) (lam P AH 2 q) := by
    rw [cc_phi1Alt_comp, y1', y2', y3', l0', l1', l2']
    refine cc_phi1Alt_smul _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ rfl
    · linarith [hdet]
    · linarith [hdet]
  have := congrArg (fun f => f w) key
  rw [hL] at this
  exact this


end InvHelpers

/-- **Lemma.** `φ₁` (concrete) is `coreGroup`-invariant (field `ShellData.φ₁_inv`).
Proof: pull-back commutes with `w11`, `w12`, `yForm` (chain rule: `q ↦ q.1.2` intertwines `g•` and
`rot (rho g)`); `lam_coreGroup`; `(rot h)^*W_k = h_kk W_k` (`AH.W_rot`); `xiFlat_rot_diag` (so
`(rot h)^*muForm i = h_ii muForm i` and `(rot h)^*psiY = psiY`); signs: `h₁₁·(h₂₂h₀₀) = h₁₁² = 1` etc. -/
theorem phi1_inv (P : Params) (g : coreGroup) (q : CoreCover P AH) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (phi1 AH P)) q =
      atPoint (phi1 AH P) q :=
  phi1_inv' AH P g q

/-- **Core-structure lemma, computation (from `phi1Of_smooth`, `phi1Of_d`, `phi1Of_norm`).** From `μ`, `Ψ` as above, `φ₁ = −2λ³¹∧g_s²μ₂ − 2λ¹²∧g_s²μ₃ + g_s⁴Ψ`
(pulled back to the core cover by the projection to `Y`) satisfies the conclusion of `exists_coreCorrection`.
Proof plan: `dλ¹ = −2m̃λ²³` (`lamN`), `dλ² = dλ³ = 0`, so `dλ³¹ = dλ¹² = 0`; `dφ_prod = −2m̃λ²³∧Wc₁`;
`m̃dφ₁ = −2m̃(λ³¹∧Wc₂ + λ¹²∧Wc₃ + ½Wc₁∧Wc₁)`; sum `= τ₀ψ_prod` (`psiProd`, `τ₀ = −2m̃`). Norm: `formNorm` in the
metric of `φ_prod` (= `λ² + g_s²g_Y`) of `λ∧g_s²μ` is `≤ C g_s|μ|_{g_Y}`, of `g_s⁴Ψ` is `≤ C g_s|Ψ|_{g_Y}`. -/
theorem coreCorrection_of_muPsi {C₁ C₂ : ℝ} (μ : Fin 3 → TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 1)
    (Ψ : TauCeti.RoughForm 𝓘(ℝ, E4) AH.Y ℝ 3)
    (hμs : ∀ i, TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ (μ i)) (hμd : ∀ i y, TauCeti.mextDeriv (μ i) y = (AH.W i).val y)
    (hμn : ∀ i y, formNormY AH (μ i) y ≤ C₁ * (1 + AH.r y)) (hΨs : TauCeti.IsSmoothForm 𝓘(ℝ, E4) ∞ Ψ)
    (hΨd : ∀ y, TauCeti.mextDeriv Ψ y = -(TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y)
    (hΨn : ∀ y, formNormY AH Ψ y ≤ C₂ * (1 + AH.r y)) :
    ∃ C : ℝ, ∀ P : Params, ∃ φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3,
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ₁ ∧
      (∀ q, atPoint (k := 4) (TauCeti.mextDeriv (fun q ↦ phiProd P AH q + Scales.mt P • φ₁ q)) q =
        Scales.τ₀ P • atPoint (k := 4) (psiProd P AH) q) ∧
      ∀ q, formNorm (atPoint (phiProd P AH) q) (atPoint φ₁ q) ≤ C * (P.gs + P.gs * AH.r q.1.2) := by
  obtain ⟨C, hC⟩ := phi1Of_norm AH μ Ψ hμn hΨn
  exact ⟨C, fun P ↦ ⟨phi1Of AH P μ Ψ, phi1Of_smooth AH P μ Ψ hμs hΨs,
    fun q ↦ phi1Of_d AH P μ Ψ hμs hμd hΨs hΨd q, fun q ↦ hC P q⟩⟩

/-- **`exists_coreCorrection` from its parts** (same statement). -/
theorem exists_coreCorrection' :
    ∃ C : ℝ, ∀ P : Params, ∃ φ₁ : TauCeti.RoughForm 𝓘(ℝ, E7) (CoreCover P AH) ℝ 3,
      TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ φ₁ ∧
      (∀ q, atPoint (k := 4) (TauCeti.mextDeriv (fun q ↦ phiProd P AH q + Scales.mt P • φ₁ q)) q =
        Scales.τ₀ P • atPoint (k := 4) (psiProd P AH) q) ∧
      ∀ q, formNorm (atPoint (phiProd P AH) q) (atPoint φ₁ q) ≤ C * (P.gs + P.gs * AH.r q.1.2) := by
  obtain ⟨C₁, μ, hμs, hμd, hμn⟩ := exists_mu AH
  obtain ⟨C₂, Ψ, hΨs, hΨd, hΨn⟩ := exists_Psi AH
  exact coreCorrection_of_muPsi AH μ Ψ hμs hμd hμn hΨs hΨd hΨn

/-- Growth of the concrete `μ` (the argument of `CoreCorrectionAux.exists_mu_aux`). -/
theorem muForm_norm_le :
    ∃ C : ℝ, ∀ i y, formNormY AH (CoreCorrectionAux.muForm AH i).val y ≤ C * (1 + AH.r y) := by
  obtain ⟨C, hC0, hC⟩ := CoreCorrectionAux.xi_growth AH
  refine ⟨C, fun i y ↦ ?_⟩
  unfold formNormY
  rw [ContinuousAlternatingMap.sqrt_alternatingFormInner_self_one]
  have h1 : (CoreCorrectionAux.muForm AH i).val y = (1 / 2 : ℝ) •
      ((CoreCorrectionAux.aForm AH (i + 1) (i + 2)).val y -
        (CoreCorrectionAux.aForm AH (i + 2) (i + 1)).val y) := rfl
  have key : ∀ (a b : TangentSpace 𝓘(ℝ, E4) y [⋀^Fin 1]→L[ℝ] ℝ),
      ‖(1 / 2 : ℝ) • (a - b)‖ ≤ (‖a‖ + ‖b‖) / 2 := by
    intro a b
    have h1 := norm_smul_le (1 / 2 : ℝ) (a - b)
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at h1
    have := norm_sub_le a b
    linarith
  have h2 := key ((CoreCorrectionAux.aForm AH (i + 1) (i + 2)).val y)
    ((CoreCorrectionAux.aForm AH (i + 2) (i + 1)).val y)
  have h3 := hC (i + 1) y
  have h4 := hC (i + 2) y
  have h5 := CoreCorrectionAux.norm_aForm_le AH (i + 1) (i + 2) y
  have h6 := CoreCorrectionAux.norm_aForm_le AH (i + 2) (i + 1) y
  rw [h1]
  linarith

/-- `dΨ = −W₀∧W₀` for the concrete `psiY` (from `CoreCorrectionPsi`). -/
theorem psiY_d (y : AH.Y) :
    TauCeti.mextDeriv (psiY AH) y = -(TauCeti.SmoothForm.wedge (AH.W 0) (AH.W 0)).val y := by
  have hc : TauCeti.mextDeriv (AH.W 0).val = 0 := by
    have := congrArg (fun β => β.val) (AH.W_closed 0)
    exact this
  apply ContinuousAlternatingMap.ext; intro v
  unfold psiY
  rw [TauCeti.mextDeriv_neg]
  simp only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply]
  have hmd := TauCeti.mextDeriv_wedge (x := y)
    ((PsiParts.xiFlat_smooth AH).contMDiff.mdifferentiableAt (by simp)) ((AH.W 0).mdifferentiableAt y) v
  rw [hmd, hc, PsiParts.xiFlat_dwedge AH y]
  rw [AH.W_wedge 0 0 y]
  simp [TauCeti.RoughForm.wedge_zero_right]

/-- Growth of the concrete `Ψ` (the argument of `CoreCorrectionPsi.exists_Psi'`). -/
theorem psiY_norm_le : ∃ C : ℝ, ∀ y, formNormY AH (psiY AH) y ≤ C * (1 + AH.r y) := by
  obtain ⟨Cξ, hCξ⟩ := PsiParts.xi_growth AH
  refine ⟨2 * Cξ, fun y ↦ ?_⟩
  unfold formNormY psiY
  have hw : (TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val) y =
      ContinuousAlternatingMap.wedge (PsiParts.xiFlat AH y) ((AH.W 0).val y) := by
    rw [TauCeti.RoughForm.wedge_def, TauCeti.RoughForm.wedgeWith_apply',
      ← ContinuousAlternatingMap.wedge_def]
  set a := (TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val) y with ha
  have hneg : TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) 3
      ((-(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val)) y)
      ((-(TauCeti.RoughForm.wedge (PsiParts.xiFlat AH) (AH.W 0).val)) y) =
      TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E4) y) 3 a a := by
    simp [ha]
  rw [hneg]
  have h1 := ContinuousAlternatingMap.sqrt_alternatingFormInner_self_le
    (E := TangentSpace 𝓘(ℝ, E4) y) (k := 3) a
  have h2 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E4) y) = 4 := by
    show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4; simp
  rw [h2] at h1
  have h3 : √((Nat.choose 4 3 : ℕ) : ℝ) = 2 := by
    rw [show ((Nat.choose 4 3 : ℕ) : ℝ) = 2 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h3] at h1
  have h4 : ‖a‖ ≤ ‖AHEndFacts.xi AH 0 y‖ := by
    rw [hw]
    refine (ContinuousAlternatingMap.norm_wedge_le_norm_mul_norm _ _).trans ?_
    have e1 : ‖PsiParts.xiFlat AH y‖ = ‖AHEndFacts.xi AH 0 y‖ := by
      unfold PsiParts.xiFlat
      rw [ContinuousAlternatingMap.norm_ofSubsingleton (ι := Fin 1) 0]
      exact innerSL_apply_norm ℝ _
    have e2 := PsiParts.W_opNorm_le AH 0 y
    rw [e1]
    nlinarith [norm_nonneg (AHEndFacts.xi AH 0 y), norm_nonneg ((AH.W 0).val y)]
  have h5 := hCξ y
  nlinarith

/-- **`exists_coreCorrection` with invariance** (from the lemmas): the concrete `φ₁ = phi1 AH P` is
smooth, `coreGroup`-invariant, satisfies `d(φ_prod + m̃φ₁) = τ₀ψ_prod` and `|φ₁| ≤ C(g_s + g_s r_Y)`. This is
what `ShellData` (`φ₁_smooth`, `φ₁_inv`, `φ₁_eq`) consumes. -/
theorem exists_coreCorrection_inv :
    ∃ C : ℝ, ∀ P : Params, TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (phi1 AH P) ∧
      (∀ (g : coreGroup) (q : CoreCover P AH),
        atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun q' : CoreCover P AH ↦ g • q') (phi1 AH P)) q =
          atPoint (phi1 AH P) q) ∧
      (∀ q, atPoint (k := 4) (TauCeti.mextDeriv (fun q ↦ phiProd P AH q + Scales.mt P • phi1 AH P q)) q =
        Scales.τ₀ P • atPoint (k := 4) (psiProd P AH) q) ∧
      ∀ q, formNorm (atPoint (phiProd P AH) q) (atPoint (phi1 AH P) q) ≤ C * (P.gs + P.gs * AH.r q.1.2) := by
  obtain ⟨C₁, hμ⟩ := muForm_norm_le AH
  obtain ⟨C₂, hΨ⟩ := psiY_norm_le AH
  obtain ⟨C, hC⟩ := phi1Of_norm AH _ _ hμ hΨ
  refine ⟨C, fun P ↦ ⟨phi1Of_smooth AH P _ _ (fun i ↦ (CoreCorrectionAux.muForm AH i).isSmoothForm)
    (((PsiParts.xiFlat_smooth AH).wedge (AH.W 0).isSmoothForm).neg), fun g q ↦ phi1_inv AH P g q,
    fun q ↦ phi1Of_d AH P _ _ (fun i ↦ (CoreCorrectionAux.muForm AH i).isSmoothForm)
      (fun i y ↦ CoreCorrectionAux.mextDeriv_muForm AH i y)
      (((PsiParts.xiFlat_smooth AH).wedge (AH.W 0).isSmoothForm).neg) (psiY_d AH) q,
    fun q ↦ hC P q⟩⟩

end Approx
end EinsteinSmallDiameter
