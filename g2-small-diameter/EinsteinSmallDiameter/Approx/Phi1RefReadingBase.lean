import EinsteinSmallDiameter.Approx.ShellReduceDefs
import EinsteinSmallDiameter.Approx.PointRef
import EinsteinSmallDiameter.Approx.PointRefCharts
import EinsteinSmallDiameter.Approx.CoreCorrectionParts

/-!
# Phi1RefReadingBase: definitions and algebra for `phi1_refReading` (split off to avoid an import cycle)

Content of the first part of `Phi1RefReading.lean` (namespace `Approx`), including `ShellPt`.

* extensions to `ℝ³ × Y` of `φ_prod` (`phiProdX`) and `φ₁` (`phi1X`), with `phiProd_eq_X`, `phi1_eq_X`;
* the split `RefReading = RefPhi ∧ RefOm` (`refReading_iff`), monotonicity in the constants;
* `pr2_reading_YFX`: reading of a `Y`-form in a `rawChart`, the first step of the end/compact readings;
* four sub-lemmas `phiProdX_refPhi_{end,cpt}`, `phi1X_refOm_{end,cpt}`;
* `phi1_refReading_main` (from the four): same statement as `phi1_refReading` of `PointRefLeaves.lean`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

section Ext
variable (P : Params) (AH : AtiyahHitchinData)

theorem pr2_fst_aux (Y : CoreY) :
    ContMDiff 𝓘₇ 𝓘(ℝ, E3) ∞ (Prod.fst : E3 × Y.ah.Y → E3) :=
  contMDiff_fst.comp (CoreStep1Aux.contMDiff_idN Y)

theorem pr2_contMDiff_fst :
    ContMDiff 𝓘₇ 𝓘(ℝ, E3) ∞ (Prod.fst : E3 × AH.Y → E3) :=
  pr2_fst_aux (AHEndFacts.coreYOfEnd AH)

theorem pr2_contMDiff_snd :
    ContMDiff 𝓘₇ 𝓘₄ ∞ (Prod.snd : E3 × AH.Y → AH.Y) :=
  CoreStep1Aux.contMDiff_sndN (AHEndFacts.coreYOfEnd AH)

/-- `λⁱ` on `ℝ³ × Y`. -/
noncomputable def LamX (i : Fin 3) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 1 :=
  TauCeti.mpullback 𝓘₇ 𝓘(ℝ, E3) (Prod.fst : E3 × AH.Y → E3) (lamN P i)

/-- pull-back of a `Y`-form to `ℝ³ × Y`. -/
noncomputable def YFX {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ k :=
  TauCeti.mpullback 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) om

theorem pr2_mpullback_val {Z : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ Z ℝ k) (q : U₀) :
    TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : U₀ → Z) om q = om q.1 := by
  ext v
  rw [TauCeti.mpullback_apply]
  congr 1
  funext i
  exact TauCeti.Manifold.mfderiv_subtype_val_apply (I := 𝓘₇) q (v i)

theorem pr2_mpullback_comp_val {Z M : Type} [TopologicalSpace Z] [ChartedSpace E7 Z] [IsManifold 𝓘₇ ∞ Z]
    [TopologicalSpace M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [ChartedSpace H' M] [IsManifold I' ∞ M]
    (U₀ : TopologicalSpace.Opens Z) {k : ℕ} (g : Z → M) (hg : ContMDiff 𝓘₇ I' ∞ g)
    (om : TauCeti.RoughForm I' M ℝ k) (q : U₀) :
    TauCeti.mpullback 𝓘₇ I' (g ∘ (Subtype.val : U₀ → Z)) om q = TauCeti.mpullback 𝓘₇ I' g om q.1 := by
  have h := TauCeti.mpullback_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := I') (f := (Subtype.val : U₀ → Z))
    (g := g) ((contMDiff_subtypeVal (I := 𝓘₇) (n := ∞)).mdifferentiable (by simp))
    (hg.mdifferentiable (by simp)) om
  rw [h]
  exact pr2_mpullback_val U₀ _ q

theorem LamC_eq (i : Fin 3) (q : CoreCover P AH) : LamC P AH i q = LamX P AH i q.1 :=
  pr2_mpullback_comp_val (coreCoverOpens P AH) Prod.fst (pr2_contMDiff_fst AH) (lamN P i) q

theorem YFC_eq {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) (q : CoreCover P AH) :
    YFC P AH om q = YFX AH om q.1 :=
  pr2_mpullback_comp_val (coreCoverOpens P AH) Prod.snd (pr2_contMDiff_snd AH) om q


/-- `g_s² Wᵢ` on `ℝ³ × Y`. -/
noncomputable def WcX (i : Fin 3) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 2 :=
  P.gs ^ 2 • YFX AH (AH.W i).val

/-- `φ_prod` on `ℝ³ × Y` (the extension of `phiProd` used by the reference readings). -/
noncomputable def phiProdX : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3 :=
  (TauCeti.RoughForm.wedge (LamX P AH 0) (TauCeti.RoughForm.wedge (LamX P AH 1) (LamX P AH 2)) :
      TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3) +
    (((TauCeti.RoughForm.wedge (LamX P AH 0) (WcX P AH 0) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3) +
      TauCeti.RoughForm.wedge (LamX P AH 1) (WcX P AH 1)) + TauCeti.RoughForm.wedge (LamX P AH 2) (WcX P AH 2))

/-- `φ₁` on `ℝ³ × Y` (the extension of `phi1`). -/
noncomputable def phi1X : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3 :=
  ((-2 * P.gs ^ 2) • (TauCeti.RoughForm.wedge (YFX AH (CoreCorrectionAux.muForm AH 1).val)
      (TauCeti.RoughForm.wedge (LamX P AH 2) (LamX P AH 0)) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3) +
    (-2 * P.gs ^ 2) • (TauCeti.RoughForm.wedge (YFX AH (CoreCorrectionAux.muForm AH 2).val)
      (TauCeti.RoughForm.wedge (LamX P AH 0) (LamX P AH 1)) : TauCeti.RoughForm 𝓘₇ (E3 × AH.Y) ℝ 3) +
    P.gs ^ 4 • YFX AH (psiY AH))

theorem LamC_eq' (i : Fin 3) :
    LamC P AH i = TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) (LamX P AH i) :=
  funext fun q ↦ (LamC_eq P AH i q).trans (pr2_mpullback_val _ _ q).symm

theorem YFC_eq' {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) :
    YFC P AH om = TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) (YFX AH om) :=
  funext fun q ↦ (YFC_eq P AH om q).trans (pr2_mpullback_val _ _ q).symm

theorem phiProd_eq_pull : phiProd P AH =
    TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) (phiProdX P AH) := by
  rw [ccC_phiProd_eq]
  simp only [phiProdX, WcX, WcR, TauCeti.mpullback_add, TauCeti.mpullback_smul, TauCeti.mpullback_wedge,
    LamC_eq', YFC_eq']

theorem phiProd_eq_X (q : CoreCover P AH) : phiProd P AH q = phiProdX P AH q.1 := by
  rw [phiProd_eq_pull]
  exact pr2_mpullback_val _ _ q

theorem phi1_eq_pull : phi1 AH P =
    TauCeti.mpullback 𝓘₇ 𝓘₇ (Subtype.val : CoreCover P AH → E3 × AH.Y) (phi1X P AH) := by
  unfold phi1
  rw [phi1Of_eq_rough]
  simp only [phi1X, TauCeti.mpullback_add, TauCeti.mpullback_smul, TauCeti.mpullback_wedge,
    LamC_eq', YFC_eq']

theorem phi1_eq_X (q : CoreCover P AH) : atPoint (phi1 AH P) q = phi1X P AH q.1 := by
  show phi1 AH P q = _
  rw [phi1_eq_pull]
  exact pr2_mpullback_val _ _ q

theorem pr2_wProj_mfderiv (p : E7) : mfderiv 𝓘₇ 𝓘₄ (wProj : E7 → E4) p = wProj := by
  rw [mfderiv_eq_fderiv]; exact wProj.fderiv

/-- Reading of the `Y`-pull-back `YFX om` in the raw chart: `om_{f(wProj p)} ∘ (D f(wProj p) ∘ wProj)`. -/
theorem pr2_reading_YFX (a : E3) (T : E7 →L[ℝ] E3) (f : E4 → AH.Y) (p : E7)
    (hf : ContMDiffAt 𝓘₄ 𝓘₄ ∞ f (wProj p)) {k : ℕ} (om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k) :
    chartReading (rawChart AH a T f) (YFX AH om) p =
      (om (f (wProj p))).compContinuousLinearMap ((mfderiv 𝓘₄ 𝓘₄ f (wProj p)).comp wProj) := by
  have hΦ : ContMDiffAt 𝓘₇ 𝓘₇ ∞ (rawChart AH a T f) p := rawChart_contMDiffAt AH a T f p hf
  have hsn : MDifferentiableAt 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) (rawChart AH a T f p) :=
    ((pr2_contMDiff_snd AH).mdifferentiable (by simp)) _
  have hW : MDifferentiableAt 𝓘₇ 𝓘₄ (wProj : E7 → E4) p := ((wProj.contDiff.contMDiff : ContMDiff 𝓘₇ 𝓘₄ ∞ (wProj : E7 → E4))).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘₄ 𝓘₄ f (wProj p) := hf.mdifferentiableAt (by simp)
  have hc : mfderiv 𝓘₇ 𝓘₄ (Prod.snd ∘ rawChart AH a T f) p =
      (mfderiv 𝓘₄ 𝓘₄ f (wProj p)).comp wProj := by
    have e : (Prod.snd ∘ rawChart AH a T f : E7 → AH.Y) = f ∘ (wProj : E7 → E4) := rfl
    rw [e, mfderiv_comp p hf' hW, pr2_wProj_mfderiv]
    rfl
  have hc2 := mfderiv_comp (I := 𝓘₇) (I' := 𝓘₇) (I'' := 𝓘₄) p hsn (hΦ.mdifferentiableAt (by simp))
  unfold chartReading YFX
  ext v
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  show (TauCeti.mpullback 𝓘₇ 𝓘₄ (Prod.snd : E3 × AH.Y → AH.Y) om (rawChart AH a T f p))
    (fun i => mfderiv 𝓘₇ 𝓘₇ (rawChart AH a T f) p (v i)) = _
  rw [TauCeti.mpullback_apply]
  congr 1
  funext i
  have := congrArg (fun L => L (v i)) (hc2.symm.trans hc)
  exact this

end Ext

section Split

variable {X : Type} [TopologicalSpace X] [ChartedSpace E7 X]

/-- The `φ`-half of `RefReading`: scaled reading of `φr` in `Ψ` is `C³`, `C³`-bounded by `A₀`, positive, metric `≥ A₀⁻¹`. -/
def RefPhi (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3) (Ψ : E7 → X) (s A₀ : ℝ) : Prop :=
  ContDiffOn ℝ 3 (fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φr y) (ball 0 1) ∧
  holderENormOn 3 0 (ball 0 1) (fun y ↦ s⁻¹ ^ 3 • chartReading Ψ φr y) ≤ ENNReal.ofReal A₀ ∧
  (∀ y ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Ψ φr y) ∧
      ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Ψ φr y) v‖ ^ 2)

/-- The form-half of `RefReading`: scaled reading of `om` in `Ψ` is `C^j` with bound `e`. -/
def RefOm {k : ℕ} (om : TauCeti.RoughForm 𝓘₇ X ℝ k) (Ψ : E7 → X) (s e : ℝ) (j : ℕ) : Prop :=
  ContDiffOn ℝ j (fun y ↦ s⁻¹ ^ k • chartReading Ψ om y) (ball 0 1) ∧
  holderENormOn j 0 (ball 0 1) (fun y ↦ s⁻¹ ^ k • chartReading Ψ om y) ≤ ENNReal.ofReal e

theorem refReading_iff {k : ℕ} (φr : TauCeti.RoughForm 𝓘₇ X ℝ 3) (om : TauCeti.RoughForm 𝓘₇ X ℝ k)
    (Ψ : E7 → X) (s A₀ e : ℝ) (j : ℕ) :
    RefReading φr om Ψ s A₀ e j ↔ RefPhi φr Ψ s A₀ ∧ RefOm om Ψ s e j := by
  unfold RefReading RefPhi RefOm
  tauto

theorem RefPhi.mono {φr : TauCeti.RoughForm 𝓘₇ X ℝ 3} {Ψ : E7 → X} {s A₀ A₁ : ℝ} (h0 : 0 < A₀)
    (h : A₀ ≤ A₁) (hR : RefPhi φr Ψ s A₀) : RefPhi φr Ψ s A₁ := by
  obtain ⟨h1, h2, h3⟩ := hR
  refine ⟨h1, h2.trans (ENNReal.ofReal_le_ofReal h), fun y hy ↦ ?_⟩
  obtain ⟨h4, h5⟩ := h3 y hy
  exact ⟨h4, fun v ↦ (mul_le_mul_of_nonneg_right (inv_anti₀ h0 h) (by positivity)).trans (h5 v)⟩

theorem RefOm.mono {k : ℕ} {om : TauCeti.RoughForm 𝓘₇ X ℝ k} {Ψ : E7 → X} {s e e' : ℝ} {j : ℕ}
    (h : e ≤ e') (hR : RefOm om Ψ s e j) : RefOm om Ψ s e' j :=
  ⟨hR.1, hR.2.trans (ENNReal.ofReal_le_ofReal h)⟩

end Split

section ShellPtSec

/-- The region and scale hypotheses of the three shell lemmas on a centre `q ∈ ℝ³ × Y`. -/
def ShellPt (I : ConstructionInput) (q : E3 × I.AH.Y) (s : ℝ) : Prop :=
  0 < s ∧ I.P.gs * I.AH.r q.2 ≤ 2 * Scales.rc I.P ∧ s ≤ max I.P.gs (I.P.gs * I.AH.r q.2)

end ShellPtSec

end Approx
end EinsteinSmallDiameter
