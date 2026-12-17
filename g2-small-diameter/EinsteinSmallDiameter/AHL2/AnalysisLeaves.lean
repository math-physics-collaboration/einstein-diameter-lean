import EinsteinSmallDiameter.AHL2.CutoffLeaves
import EinsteinSmallDiameter.AHL2.AnalysisAN5Aux1
import EinsteinSmallDiameter.AHL2.AnalysisAN1Aux1
import EinsteinSmallDiameter.AHL2.AnalysisAN11Aux1
import EinsteinSmallDiameter.AHL2.AnalysisAN8Aux1
import EinsteinSmallDiameter.AHL2.AnalysisAN234Aux1
import EinsteinSmallDiameter.AHL2.AnalysisAN6Aux1

/-!
# Lemmas AN: Step 1, an `L²` harmonic two-form is invariant under the rotations

Let `β` be a smooth two-form with `dβ = 0`, `d*β = 0`, `∫|β|² < ∞`, let `X = ξ_j` and `φ_s = flow G j s`.
1. `L_X ⋆β = ⋆ L_X β` (AN3): differentiate `(φ_s^* ⋆β)_y = ⋆(φ_s^* β)_y` at `s = 0` (AN1); this identity
   holds for small `s` because `dφ_s` is an isometry (`Isometry.inner_mfderiv`, `rot_isometry`) that
   preserves the volume form for small `s` (AN2, by continuity at `s = 0` and AL3).
2. Hence `γ = L_X β` is coclosed (AN4: `d⋆γ = L_X d⋆β = 0`), and exact: `γ = d η`, `η = ι_X β` (AN5, Cartan).
3. Green's formula with the cut-off `f = χ_R²` (AN6): `∫ χ_R² |γ|² = −∫ ⟨η, ι_{grad χ_R²} γ⟩`, and by AL2,
   GE7, CU4: `|⟨η, ι_{grad χ_R²} γ⟩| ≤ K χ_R |γ| · 1_{r ≥ R} |β|` with `K` independent of `R`; Cauchy–Schwarz
   gives `∫ χ_R² |γ|² ≤ K² ∫_{r ≥ R} |β|²` (AN8), which tends to `0` (AN7); as `∫ χ_R²|γ|²` is nondecreasing
   in `R` (CU3), it is `0` for all `R`, so `γ = 0` (AN9, AN10).
4. `L_X β = 0` for the generator of a one-parameter group gives `φ_s^* β = β` for all `s` (AN11).
No bound on `L_X β` in `L²` and no invariance of the volume measure is used.

Lemmas of this file may use earlier lemmas of this file only through hypotheses; lemmas of earlier files are used directly.
-/

open scoped ContDiff Manifold Topology
open Bundle MeasureTheory

namespace EinsteinSmallDiameter.AHL2.AnalysisLeaves

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- `lieForm G j β` is `L_{ξ_j} β` (the `dite` of its definition takes the smooth branch, by GE1). -/
theorem lieForm_val (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) :
    (lieForm G j β).val = TauCeti.mlieDerivForm (gen G j) β.val := by
  unfold lieForm
  rw [dif_pos (TauCeti.SmoothForm.mlieDerivForm_mem_smoothBundleForms β (GeomLeaves.gen_smooth G j))]

/-- `interiorForm G j β` is `ι_{ξ_j} β` (the `dite` takes the smooth branch, by GE1). -/
theorem interiorForm_val (j : Fin 3) {k : ℕ} (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ (k + 1)) :
    (interiorForm G j β).val = TauCeti.RoughForm.interior (gen G j) β.val := by
  unfold interiorForm
  rw [dif_pos ((β.isSmoothForm.interior (GeomLeaves.gen_smooth G j)).mem_smoothBundleForms)]

/-- **Lemma AN1 (velocity of pull-backs at `s = 0`).** For a smooth form `α`,
`d/ds|₀ (φ_s^* α)_y = (L_{ξ_j} α)_y`. Route: `TauCeti.hasDerivAt_mpullback_of_eq_id` (Tau Ceti,
`DifferentialForm/Flow.lean`) with `ψ s = flow G j s`, `t = 0`: `hid` from `rot_one` and
`Construction.AHXiAux2.rotSO3_zero`; `hsmooth` from `rot_gen_smooth` (order `2 ≤ ∞`); `hvel`: for every `x`,
`s ↦ flow G j s x` has derivative `gen G j x` at `0` (it is `MDifferentiable` by `rot_gen_smooth`, and
`gen` is its `mfderiv` applied to `1`; note `flow G j 0 x = x` must be rewritten in the dependent type);
`hα` from `TauCeti.SmoothForm.mdifferentiable`. Test: definition of the Lie derivative. -/
theorem hasDerivAt_pullback_flow (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y) :
    HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ)
      (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
      (TauCeti.mlieDerivForm (gen G j) α.val y) 0 := by
  exact AnalysisAN1Aux1.hasDerivAt_pullback_flow' G j α y

/-- **Lemma AN2 (small rotations preserve the orientation).** For `s` near `0`, `(φ_s^* vol)_y = vol_y`.
Route: by AN1 for the smooth form `vol` (`TauCeti.isSmoothForm_riemannianVolumeForm`), `s ↦ (φ_s^* vol)_y`
is continuous at `0`, with value `vol_y` (`φ_0 = id`); by AL3 (`dφ_s` isometric: `Isometry.inner_mfderiv`
with `G.rot_isometry`) each value is `± vol_y`; `vol_y ≠ 0` (`4 > 0`), so near `0` it is `vol_y`
(the set `{vol_y, −vol_y}` is discrete). Test: `rot` is connected to the identity. -/
theorem flow_vol_eventually
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (j : Fin 3) (y : G.Y) :
    ∀ᶠ s in 𝓝 (0 : ℝ), TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) (TauCeti.riemannianVolumeForm G.orientation) y =
      TauCeti.riemannianVolumeForm G.orientation y := by
  exact AnalysisAN234Aux1.flow_vol_eventually' G hpb j y

/-- **Lemma AN3 (`L_X` commutes with `⋆` for the Killing fields `ξ_j`).** For a smooth two-form `β`,
`(L_{ξ_j} ⋆β)_y = ⋆(L_{ξ_j} β)_y`. Route: for `s` near `0`, `(φ_s^* ⋆β)_y = ⋆(φ_s^* β)_y` (AL4 with AN2 and
`Isometry.inner_mfderiv`); differentiate at `0`: the left side has derivative `(L ⋆β)_y` (AN1 for the smooth
form `SmoothForm.hodgeStar`), the right side `⋆(Lβ)_y` (AN1 composed with the continuous linear map
`⋆_y`, `TauCeti.RoughForm.hodgeStar_apply`, `HasFDerivAt.comp_hasDerivAt`); uniqueness of derivatives
(`HasDerivAt.unique`) after `HasDerivAt.congr_of_eventuallyEq`. Test: standard (a Killing field preserves
`g` and the orientation, hence `⋆`). -/
theorem lie_hodgeStar
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (hvol : ∀ (j : Fin 3) (y : G.Y), ∀ᶠ s in 𝓝 (0 : ℝ),
      TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) (TauCeti.riemannianVolumeForm G.orientation) y =
        TauCeti.riemannianVolumeForm G.orientation y)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (y : G.Y) :
    TauCeti.mlieDerivForm (gen G j)
        (TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl) β.val) y =
      TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl)
        (TauCeti.mlieDerivForm (gen G j) β.val) y := by
  exact AnalysisAN234Aux1.lie_hodgeStar' G hpb hvol j β y

/-- **Lemma AN4 (`L_X β` is coclosed).** If `d*β = 0` then `d*(L_{ξ_j} β) = 0`. Route:
`TauCeti.SmoothForm.codifferential_apply` (`d* = ± ⋆ d ⋆`); `d*β = 0` gives `d(⋆β) = 0` (`⋆` is injective:
`TauCeti.SmoothForm.hodgeStar_hodgeStar`); `⋆ L β = L ⋆β` (AN3, pointwise, with `lieForm_val`);
`d (L ⋆β) = L (d ⋆β) = 0` (`TauCeti.SmoothForm.mextDeriv_mlieDerivForm`, GE1). Degrees: `β` is a
`(1 + 1)`-form, `⋆β` a `2`-form, `d⋆β` a `3`-form. Test: standard. -/
theorem codiff_lieForm
    (hstar : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (y : G.Y),
      TauCeti.mlieDerivForm (gen G j)
          (TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl) β.val) y =
        TauCeti.RoughForm.hodgeStar G.orientation (show 2 + 2 = 4 from rfl)
          (TauCeti.mlieDerivForm (gen G j) β.val) y)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hδ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0) :
    TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) (lieForm G j β) = 0 := by
  exact AnalysisAN234Aux1.codiff_lieForm' G hstar j β hδ

/-- **Lemma AN5 (Cartan).** If `dβ = 0` then `L_{ξ_j} β = d(ι_{ξ_j} β)`. Route:
`TauCeti.SmoothForm.mlieDerivForm_eq_mextDeriv_interior` (needs `MDifferentiable` of the field: GE1) with
`lieForm_val`, `interiorForm_val`, `TauCeti.SmoothForm.isClosed_def`. Test: Cartan's formula. -/
theorem lieForm_eq_d_interior (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hd : TauCeti.mextDerivₗ 𝓘₄ 2 β = 0) :
    lieForm G j β = TauCeti.mextDerivₗ 𝓘₄ 1 (interiorForm G j β) := by
  exact AnalysisAN5Aux1.an5 G j β hd

/-- **Lemma AN6 (Green's formula with a cut-off).** For a smooth compactly supported function `f`, a smooth
one-form `η` and a smooth coclosed two-form `γ`:
`∫ ⟨dη, f γ⟩ dvol = −∫ ⟨η, ι_{grad f} γ⟩ dvol`. Route:
`TauCeti.SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential` with `α = η`,
`β = funSMulₗ f γ` (compactly supported: `tsupport` of `f • γ` inside `tsupport f`); then
`TauCeti.SmoothForm.codifferential_funSMulₗ` (`d*(fγ) = f d*γ − ι_{grad f} γ`, and `d*γ = 0`); convert both
`integralTopForm (h • vol)` into `∫ h d(riemannianVolume)` by `TauCeti.integralTopForm_smul_riemannianVolumeForm`
(continuity of the integrands: `TauCeti.IsSmoothForm.contMDiff_alternatingFormInner`, compact support from
`f`). Instances: `BoundarylessManifold`, `T2Space`, `SigmaCompactSpace` of `G.Y` (metric, second countable,
locally compact). -/
theorem green_cutoff (f : C^∞⟮𝓘₄, G.Y; ℝ⟯) (hf : HasCompactSupport f)
    (η : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 1) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (hγ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) γ = 0) :
    ∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y)
        (f y • γ.val y) ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) =
      -∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (η.val y)
        (TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ f) γ.val y)
          ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by
  exact AnalysisAN6Aux1.green_cutoff_aux G f hf η γ hγ

/-- **Lemma AN7 (tails of an integrable function).** If `|β|²` is integrable then
`∫_{r ≥ R} |β|² → 0` as `R → ∞`. Route: dominated convergence
(`MeasureTheory.tendsto_integral_filter_of_dominated_convergence`, bound `|β|²`), pointwise
`1_{r ≥ R}(y) → 0` (eventually `R > r y`); measurability of `{R ≤ r}` from `r_continuous`. -/
theorem l2_tail (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2)
    (hβ : Integrable (nsq β) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    Filter.Tendsto (fun R : ℝ ↦ ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β) y
      ∂(TauCeti.riemannianVolume 𝓘₄ G.Y)) Filter.atTop (𝓝 0) := by
  exact AnalysisAN5Aux1.an7 G β hβ

/-- **Lemma AN8 (the cut-off energy estimate).** For `β` closed, coclosed, `L²`, and `γ = L_{ξ_j} β`: there is
`K` with `∫ χ_R² |γ|² ≤ K ∫_{r ≥ R} |β|²` for all `R ≥ 4`. Route: put `f = χ_R²` (smooth by CU1, compactly
supported by CU2), `η = ι_X β`; by AN5, AN6, AN4: `∫ χ_R² |γ|² = ∫ ⟨dη, fγ⟩ = −∫ ⟨η, ι_{grad f} γ⟩`.
Pointwise (AL2 with `X = ξ_j`, `W = grad f`; GE7: `|ξ_j| ≤ C r ≤ 2CR` where `grad f ≠ 0`; CU4:
`|grad f| ≤ (C'/R) χ_R`, and `grad f = 0` off `{R ≤ r ≤ 2R}`):
`|⟨η, ι_{grad f} γ⟩| ≤ K₀ · χ_R |γ| · 1_{r ≥ R} |β|`, `K₀ = 4 C C'`. Cauchy–Schwarz
(`MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`, `p = q = 2`): with `F = ∫ χ_R²|γ|²` (finite: continuous,
compact support) and `T = ∫_{r ≥ R} |β|²`, `F ≤ K₀ √F √T`, so `F ≤ K₀² T`. Take `K = K₀²`.
Test: scaling (the `R` from `|ξ| ≤ 2CR` cancels the `1/R` of `|dχ_R|`); flat analogue: `ℝ⁴` with a rotation
field (`|X| ~ r`) where the same estimate holds. -/
theorem energy_bound
    (hcod : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2),
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) (lieForm G j β) = 0)
    (hcartan : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2), TauCeti.mextDerivₗ 𝓘₄ 2 β = 0 →
      lieForm G j β = TauCeti.mextDerivₗ 𝓘₄ 1 (interiorForm G j β))
    (hgreen : ∀ (f : C^∞⟮𝓘₄, G.Y; ℝ⟯), HasCompactSupport f →
      ∀ (η : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 1) (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2),
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) γ = 0 →
      ∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 ((TauCeti.mextDerivₗ 𝓘₄ 1 η).val y)
          (f y • γ.val y) ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) =
        -∫ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 1 (η.val y)
          (TauCeti.RoughForm.interior (TauCeti.Manifold.mgradient 𝓘₄ f) γ.val y)
            ∂(TauCeti.riemannianVolume 𝓘₄ G.Y))
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (hd : TauCeti.mextDerivₗ 𝓘₄ 2 β = 0)
    (hδ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0)
    (hL2 : Integrable (nsq β.val) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    ∃ K : ℝ, ∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq (lieForm G j β).val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) ≤
        K * ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β.val) y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) := by
  exact AnalysisAN8Aux1.energy_bound G hcod hcartan hgreen j β hd hδ hL2

/-- **Lemma AN9 (vanishing from zero cut-off energy).** If `∫ χ_R² |γ|² = 0` for every `R ≥ 4` then `γ = 0`.
Route: the integrand is continuous (CU1, `TauCeti.IsSmoothForm.contMDiff_alternatingFormInner`), `≥ 0`
(`TauCeti.alternatingFormInner_self_nonneg`) and compactly supported (CU2), so it vanishes a.e.
(`MeasureTheory.integral_eq_zero_iff_of_nonneg`) and then everywhere (`Continuous.ae_eq_iff_eq`; the
Riemannian volume charges open sets: `TauCeti` instance `IsOpenPosMeasure` in
`Riemannian/VolumeDensity/Support.lean`); at `y` take `R ≥ max 4 (r y)`, where `χ_R(y) = 1` (CU2); finally
`TauCeti.alternatingFormInner_self_eq_zero`. -/
theorem eq_zero_of_cutoff_energy (γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (h : ∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq γ.val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) = 0) : γ = 0 := by
  exact AnalysisAN5Aux1.an9 G γ h

/-- **Lemma AN10 (Step 1: `L_{ξ_j} β = 0`).** For `β` closed, coclosed and `L²`. Route: `F(R) = ∫ χ_R²|γ|²` is
`≥ 0`, nondecreasing in `R` (CU3, `MeasureTheory.integral_mono` on compactly supported continuous
functions) and `≤ K T(R) → 0` (AN8, AN7); so `F(R) ≤ F(R') ≤ K T(R')` for all `R' ≥ R`, hence `F(R) = 0`
(`ge_of_tendsto`); AN9 gives `lieForm G j β = 0`, and `lieForm_val`. -/
theorem lie_eq_zero
    (htail : ∀ (β : TauCeti.RoughForm 𝓘₄ G.Y ℝ 2), Integrable (nsq β) (TauCeti.riemannianVolume 𝓘₄ G.Y) →
      Filter.Tendsto (fun R : ℝ ↦ ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β) y
        ∂(TauCeti.riemannianVolume 𝓘₄ G.Y)) Filter.atTop (𝓝 0))
    (hen : ∀ (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2), TauCeti.mextDerivₗ 𝓘₄ 2 β = 0 →
      TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0 →
      Integrable (nsq β.val) (TauCeti.riemannianVolume 𝓘₄ G.Y) →
      ∃ K : ℝ, ∀ R : ℝ, 4 ≤ R →
        ∫ y, cutoff G R y ^ 2 * nsq (lieForm G j β).val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) ≤
          K * ∫ y, Set.indicator {y | R ≤ G.r y} (nsq β.val) y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y))
    (hzero : ∀ γ : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2, (∀ R : ℝ, 4 ≤ R →
      ∫ y, cutoff G R y ^ 2 * nsq γ.val y ∂(TauCeti.riemannianVolume 𝓘₄ G.Y) = 0) → γ = 0)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2) (hd : TauCeti.mextDerivₗ 𝓘₄ 2 β = 0)
    (hδ : TauCeti.SmoothForm.codifferential G.orientation (show 1 + 1 + 2 = 4 by norm_num) β = 0)
    (hL2 : Integrable (nsq β.val) (TauCeti.riemannianVolume 𝓘₄ G.Y)) :
    TauCeti.mlieDerivForm (gen G j) β.val = 0 := by
  exact AnalysisAN5Aux1.an10 G htail hen hzero j β hd hδ hL2

/-- **Lemma AN11 (Step 1, integrated: invariance under the rotations about the axes).** If `L_{ξ_j} β = 0`
then `φ_s^* β = β` for every `s`. Route: `TauCeti.mpullback_eq_of_forall_mlieDerivForm_eq_zero`
(`DifferentialForm/Flow.lean`) with `ψ = flow G j`, `V u = gen G j`, comparing `s` with `0`
(`φ_0 = id`, `TauCeti.mpullback_id`-type lemma); its hypothesis `hd` at a time `u`: `φ_{u'} = φ_{u'−u} ∘ φ_u`
(GR1 `rotSO3_add`, `rot_mul`), so `TauCeti.hasDerivAt_mpullback_of_eq_comp` with `g = φ_u`,
`χ_{u'} = φ_{u'−u}` and AN1 (shifted by `u`: `HasDerivAt.comp` with `u' ↦ u' − u`) gives the derivative
`(φ_u^* L β)_x`. Test: a one-parameter group with vanishing generator derivative acts trivially. -/
theorem flow_invariant
    (hpb : ∀ (j : Fin 3) {k : ℕ} (α : TauCeti.SmoothForm 𝓘₄ G.Y ℝ k) (y : G.Y),
      HasDerivAt (F := E4 [⋀^Fin k]→L[ℝ] ℝ) (fun s ↦ TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) α.val y)
        (TauCeti.mlieDerivForm (gen G j) α.val y) 0)
    (j : Fin 3) (β : TauCeti.SmoothForm 𝓘₄ G.Y ℝ 2)
    (h : TauCeti.mlieDerivForm (gen G j) β.val = 0) (s : ℝ) :
    TauCeti.mpullback 𝓘₄ 𝓘₄ (flow G j s) β.val = β.val := by
  exact AnalysisAN11Aux1.flow_invariant' G hpb j β h s

end EinsteinSmallDiameter.AHL2.AnalysisLeaves
