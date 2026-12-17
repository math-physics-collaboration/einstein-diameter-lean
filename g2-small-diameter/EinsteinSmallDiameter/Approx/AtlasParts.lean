import EinsteinSmallDiameter.Approx.TorsionParts
import EinsteinSmallDiameter.Approx.KernelParts
import EinsteinSmallDiameter.Approx.CoreTheta
import EinsteinSmallDiameter.Approx.AtlasPartsAux
import EinsteinSmallDiameter.Approx.AtlasPartsAux2
import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.AtlasPartsAux4
import EinsteinSmallDiameter.Approx.AtlasPartsAux5
import EinsteinSmallDiameter.Approx.AtlasPartsAux6
import EinsteinSmallDiameter.Approx.AtlasPartsAux7

/-!
# The explicit scale atlas and the chart-level lemmas

Problem: `fam_torsion`, `fam_kernel` are stated for an ARBITRARY atlas of the bounded-geometry assumption. Their chart lemmas
then need (1) lifts of arbitrary charts `ℝ⁷ → M` through `bulkMap`/`coreMap` and (2) `C³` bounds of the
reference structure in the lifted chart, neither of which follows from the axioms of `ScaleAtlas`.

L2's hypotheses only need ONE atlas, the one of `fam_atlas_models`. That atlas is
built explicitly from charts upstairs, so we record this as a property `CoverAtlas`:
every chart `Φ_x` is `bulkMap ∘ Φ̃` (`Φ̃ : ℝ⁷ → BulkCover`) or `coreMap F ∘ Φ̃` (`Φ̃ : ℝ⁷ → CoreCover`), with
the region conditions and a uniform `C³` bound / metric lower bound on the scaled reading of the reference
structure upstairs (`φ_add` in the bulk, `φ_prod` on the cores). Then:
* `torsion_chart_coreType`, `torsion_chart_bulkType` — the chart estimates for the two kinds of charts;
* `fam_torsion2` — the torsion assumption for every `CoverAtlas` (from them and `torsion_rate`);
* `kernel_norm2`, `fam_kernel2` — the same for the approximate-kernel assumption (from `kernel_norm2`, `kernel_volume`,
  `kernel_dkappa`);
* `fam_atlas_models2` — the atlas lemma, also delivering `CoverAtlas`;
* `fam_L2Hyps2` — L2's hypotheses (same statement as `fam_L2Hyps`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- `coreMap F` with codomain the manifold of the datum. -/
noncomputable def SolFamily.coreMapD (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (F : Fam) :
    CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH → (Sf.datum hI k).M :=
  coreMap (Is (k + Sf.N₀)) F

/-- The region clause of a core-type chart: the ball lies in `{g_s r_Y < r_c}` (where
`φ_app = φ_prod + m̃φ₁ + a_Fλ¹²³`) or in the shell `{r_c/2 ≤ g_s r_Y ≤ 2r_c}` (where `shell_torsion3` applies). -/
def CoreRegion (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (c₀ : ℝ)
    (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) : Prop :=
  (∀ p ∈ Metric.ball (0 : E7) c₀,
    (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2 < Scales.rc (Is (k + Sf.N₀)).P) ∨
  (∀ p ∈ Metric.ball (0 : E7) c₀,
    Scales.rc (Is (k + Sf.N₀)).P / 2 ≤ (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2 ∧
    (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (Is (k + Sf.N₀)).P)

/-- **The atlas is built from charts upstairs** (uniform constant `A₀`). For every centre `x` of member `k`:
either (bulk type) `Φ_x = bulkMap ∘ Φ̃`, the image in `{r ≥ L_T/64}`, the scaled reading `ρ(x)⁻³Φ̃^*φ_add` of
`C³` norm `≤ A₀` on `B_{c₀}` with metric `≥ A₀⁻¹·eucl`; or (core type) `Φ_x = coreMap F ∘ Φ̃`, the image either in
`{g_s r_Y < r_c}` (inner) or in the shell `{r_c/2 ≤ g_s r_Y ≤ 2r_c}` (`CoreRegion`, changed: the
two formulas for `T₁` hold on these two regions, and a ball meeting both cannot be split without a modulus of
continuity of `r` in the chart; the concrete atlas supplies it by choosing inner charts for centres with
`g_s r_Y ≤ 0.6 r_c` and `c₀` small), with `ρ(x) ≤ 2max(g_s, g_s r_Y)` there, and the same bounds for `φ_prod`. -/
def CoverAtlas (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) : Prop :=
  ∃ A₀ : ℝ, ∀ k (x : (Sf.datum hI k).M),
    (∃ Φ : E7 → BulkCover (Is (k + Sf.N₀)).D, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧
      (G.atlas k).chart x = Sf.bulkMapD hI k ∘ Φ ∧
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Sf.datum hI k).LT / 64 ≤
        rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p))) ∧
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) ≤
          ENNReal.ofReal A₀ ∧
      ∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 • chartReading Φ (phiAdd (Is (k + Sf.N₀))) p) v‖ ^ 2) ∨
    (∃ (F : Fam) (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧ (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ ∧
      CoreRegion hI Sf k G.c₀ Φ ∧
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Sf.datum hI k).ρ x ≤ 2 * max (Is (k + Sf.N₀)).P.gs
          ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2)) ∧
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal A₀ ∧
      ∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2)

set_option maxHeartbeats 800000 in
/-- **Lemma (inner core charts, the torsion theorem for the approximate solution on `{g_s r_Y < r_c}`).** (Restated: the
chart bounds are hypotheses for the given `Φ`, uniformly in `A₀`.)
Key identity: on `{g_s r_Y < r_c}`, `coreMap F^*φ_app = φ_prod + m̃φ₁ + a_Fλ¹²³` (`core_eq`) on an open set, and
`d(a_Fλ¹²³) = da_F∧λ¹²³ = 0` EXACTLY (`a_F` depends on `n ∈ ℝ³` only and `λ¹²³ = L_TL₂L₃ dn¹²³` is a top form
of `N`, `dλ¹²³ = 0`), so with `φ₁_eq` and `CoreTheta.theta_phiProd`:
`T₁ = τ₀(Θ(φ_prod) − Θ(φ_app))`. No derivative bound of `a_F` and no `|τ₀|`-gain beyond `close3` is needed).
Proof plan: (1) chain rule `chartReading (coreMap F ∘ Φ) T₁ = chartReading Φ (coreMap F^*T₁)` (model
`Existence.BlowupReadingsAuxC2.brc_chartReading_comp`), naturality of `d` (`mextDeriv_mpullback`) and of `Θ`
(`ThetaSmooth.Theta_pullAlt`, `coreMap_localDiffeo`); (2) the identity above; (3) dilate the chart by `c₀` and use
the scale `s = c₀ρ(x)/2` (then `s ≤ max(g_s, g_s r_Y)` from the `ρ` hypothesis; the `C³`, metric bounds become
`8A₀`-type bounds); `close3` gives `‖s⁻³Φ^*(φ_app − φ_prod)‖_{C³} ≤ K(A)·err`; (4) `ThetaSmooth.quadratic_estimate`
on the compact set of positive forms with the metric bounds of `A₀` (for `φ_prod`) and `C₀` (`metric_equiv`,
`form_bound` for `φ_app`): `‖Θ(a) − Θ(b)‖_{C²} ≤ C‖a − b‖_{C²}` if `‖a − b‖_{C⁰} ≤ δ`, and the crude bound
`C ≤ (C/δ)K·err` otherwise; (5) `C² ⇒ C^{1,α}` on the ball (`HolderBall.eHolderNorm_le_two_mul_sup_fderiv`);
`err = Sf.C·ε log(1/ε)`, `ε = g_s/L_T`. -/
theorem torsion_chart_coreInner (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ C : ℝ, ∀ k (x : (Sf.datum hI k).M) (F : Fam)
      (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀,
        (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2 < Scales.rc (Is (k + Sf.N₀)).P) →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Sf.datum hI k).ρ x ≤ 2 * max (Is (k + Sf.N₀)).P.gs
          ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2) →
      torsionChart (Sf.datum hI k) (G.atlas k) x ≤
        ENNReal.ofReal (C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|) := by
  have hc0 : 0 < G.c₀ := G.c₀_pos
  have hc1 : G.c₀ < 1 := G.c₀_lt_one
  have ht : 0 < 2 * G.c₀ := by positivity
  set t : ℝ := 2 * G.c₀ with htdef
  set A : ℝ := max (t ^ 3 * A₀) (A₀ / t ^ 2) with hAdef
  set M : ℝ := max 1 (G.c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) with hMdef
  set C₀' : ℝ := max G.C₀ 1 with hC₀'def
  set A' : ℝ := max A 1 with hA'def
  set Bb : ℝ := t ^ 3 * C₀' with hBbdef
  set Cb : ℝ := max (C₀' / t ^ 2) (t ^ 2 * C₀') with hCbdef
  set Cadm : ℝ := max Cb (max A' (A' ^ 4)) with hCadmdef
  set B : ℝ := max A' Bb with hBdef
  have hC₀'pos : 0 < C₀' := lt_max_of_lt_right one_pos
  have hA'pos : 0 < A' := lt_max_of_lt_right one_pos
  have hBbpos : 0 < Bb := by positivity
  have hCbpos : 0 < Cb := lt_max_of_lt_left (by positivity)
  have hBnn : 0 ≤ B := le_trans hA'pos.le (le_max_left _ _)
  obtain ⟨Cθ, hCθ, hθ⟩ := Existence.AtlasPartsAux5.apa5_theta_comp Cadm hBnn
  set KK : ℝ := 3 * Cθ * Sf.K A with hKKdef
  refine ⟨t⁻¹ ^ 4 * M * 2 * |KK| * |Sf.C|, ?_⟩
  intro k x F Φ hΦ hch hreg hρ hC3 hmet
  have hρpos : 0 < (Sf.datum hI k).ρ x := csAux_rho_pos _ x
  set ρ := (Sf.datum hI k).ρ x with hρdef
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k F) := coreMap_smooth _ F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k F) := coreMap_localDiffeo _ F
  have hch' : (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ := hch
  have hinv : ∀ p ∈ Metric.ball (0 : E7) G.c₀, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := by
    intro p hp
    have h1 := (G.atlas k).isInvertible x p hp
    have h2 := hld.isInvertible_mfderiv (by simp) (Φ p)
    have h3 : (mfderiv 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Φ p) : E7 →L[ℝ] E7).comp
        (mfderiv 𝓘₇ 𝓘₇ Φ p) = mfderiv 𝓘₇ 𝓘₇ ((G.atlas k).chart x) p := by
      rw [hch']
      exact (mfderiv_comp p ((hf0.mdifferentiable (by simp)) _) ((hΦ.mdifferentiable (by simp)) _)).symm
    exact apa_inv_of_comp h3 h2 h1
  have hwpos : ∀ p ∈ Metric.ball (0 : E7) G.c₀, IsPositive (ρ⁻¹ ^ 3 •
      chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) := by
    intro p hp
    exact csAux_isPositive_smul (apa_reading_pos Φ _ p (hinv p hp)
      (apa_phiProd_pos _ _ (Φ p))) (inv_ne_zero hρpos.ne')
  have hA₀ : 0 < A₀ := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 := apa_enorm_le_holder 3 0 (s := Metric.ball (0 : E7) G.c₀)
      (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p)
      (x := 0) (Metric.mem_ball_self hc0)
    have h1 := h0.trans (hC3.trans (by rw [ENNReal.ofReal_of_nonpos hneg]))
    have h2 : ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) 0 = 0 :=
      enorm_eq_zero.1 (le_antisymm h1 zero_le)
    exact apa_pos_ne_zero (hwpos 0 (Metric.mem_ball_self hc0)) h2
  have hm : ∀ p ∈ Metric.ball (0 : E7) 1, G.c₀ • p ∈ Metric.ball (0 : E7) G.c₀ := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith
  set s : ℝ := ρ / 2 with hsdef
  have hs : 0 < s := by positivity
  set Φ' : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH := fun p => Φ (G.c₀ • p) with hΦ'def
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ' :=
    hΦ.comp ((contDiff_id.const_smul G.c₀).contMDiff)
  have hreg' : ∀ p ∈ Metric.ball (0 : E7) 1,
      (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2 < Scales.rc (Is (k + Sf.N₀)).P ∧
      s ≤ max (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2) := by
    intro p hp
    have hp' := hm p hp
    refine ⟨hreg _ hp', ?_⟩
    have := hρ _ hp'
    simp only [hsdef]
    linarith
  have hF4 : (fun p => s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) =
      t ^ 3 • (fun p => ρ⁻¹ ^ 3 •
        chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (G.c₀ • p)) := by
    funext p
    rw [apa_reading_dil Φ hΦ _ G.c₀ p]
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hH4 : holderENormOn 3 0 (Metric.ball 0 1)
      (fun p => s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤
        ENNReal.ofReal A := by
    rw [hF4]
    have h1 := holderENormOn_comp_smul 3 0 (lam := G.c₀) (c := 1) hc0
      (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p)
    rw [mul_one] at h1
    have hmax : ENNReal.ofReal (max 1 (G.c₀ ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) = 1 := by
      rw [max_eq_left, ENNReal.ofReal_one]
      refine Real.rpow_le_one hc0.le hc1.le (by simp)
    calc _ ≤ ENNReal.ofReal (t ^ 3) * holderENormOn 3 0 (Metric.ball 0 1)
          (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
            (G.c₀ • p)) := apa_holder_smul 3 0 _ _ (by positivity)
      _ ≤ ENNReal.ofReal (t ^ 3) * (1 * ENNReal.ofReal A₀) := by
          gcongr
          refine h1.trans ?_
          rw [hmax]
          gcongr
      _ = ENNReal.ofReal (t ^ 3 * A₀) := by
          rw [one_mul, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmet' : ∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2 := by
    intro p hp v
    have hform := congrFun hF4 p
    simp only [Pi.smul_apply] at hform
    rw [hform]
    have hw := hwpos (G.c₀ • p) (hm p hp)
    rw [apa_frame_smul hw ht v, mul_pow]
    have hmt := hmet (G.c₀ • p) (hm p hp) v
    have hAinv : A⁻¹ ≤ t ^ 2 * A₀⁻¹ := by
      have h0 : 0 < A₀ / t ^ 2 := by positivity
      have := inv_anti₀ h0 (le_max_right (t ^ 3 * A₀) (A₀ / t ^ 2))
      calc A⁻¹ ≤ (A₀ / t ^ 2)⁻¹ := this
        _ = t ^ 2 * A₀⁻¹ := by rw [inv_div, div_eq_mul_inv]
    calc A⁻¹ * ‖v‖ ^ 2 ≤ t ^ 2 * A₀⁻¹ * ‖v‖ ^ 2 := by gcongr
      _ = t ^ 2 * (A₀⁻¹ * ‖v‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hgs : 0 < (Is (k + Sf.N₀)).P.gs := (Is (k + Sf.N₀)).P.gs_pos
  have hrnn : ∀ q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH,
      0 ≤ (Is (k + Sf.N₀)).AH.r q.1.2 := fun q => (Is (k + Sf.N₀)).AH.r_nonneg _
  have hrc : 0 < Scales.rc (Is (k + Sf.N₀)).P := by
    have h1 := hreg 0 (Metric.mem_ball_self hc0)
    have h0 : 0 ≤ (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ 0).1.2 :=
      mul_nonneg hgs.le (hrnn _)
    linarith
  have hreg2 : ∀ p ∈ Metric.ball (0 : E7) 1,
      (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2 ≤ 2 * Scales.rc (Is (k + Sf.N₀)).P ∧
      s ≤ max (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2) :=
    fun p hp => ⟨by linarith [(hreg' p hp).1], (hreg' p hp).2⟩
  have hpos' : ∀ p ∈ Metric.ball (0 : E7) 1,
      IsPositive (s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) := by
    intro p hp
    have hform := congrFun hF4 p
    simp only [Pi.smul_apply] at hform
    rw [hform]
    exact csAux_isPositive_smul (hwpos (G.c₀ • p) (hm p hp)) ht.ne'
  have hcl := (Sf.S k).close3 F Φ' s A hs hΦ' hreg2 hH4 hmet' hpos'
  set ωF := TauCeti.mpullback 𝓘₇ 𝓘₇ (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ with hωF
  have hωsm : TauCeti.IsSmoothForm 𝓘₇ ∞ ωF := (Sf.datum hI k).smooth.mpullback hf0
  have hA_pos : 0 < A := lt_max_of_lt_right (by positivity)
  have hωpos : ∀ q, IsPositive (atPoint (k := 3) ωF q) := by
    intro q
    obtain ⟨B0, hB⟩ := hld.isInvertible_mfderiv (by simp) q
    let B : E7 ≃L[ℝ] E7 := B0
    have e : atPoint (k := 3) ωF q = pullAlt (B : E7 →L[ℝ] E7) (atPoint (k := 3) (Sf.datum hI k).φ (Sf.coreMapD hI k F q)) := by
      ext v
      show (Sf.datum hI k).φ (Sf.coreMapD hI k F q) (fun i => mfderiv 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) q (v i)) = _
      rw [← hB]; rfl
    rw [e]
    exact csAux_isPositive_pullAlt ((Sf.datum hI k).positive _) B
  have hinv' : ∀ p ∈ Metric.ball (0 : E7) 1, (mfderiv 𝓘₇ 𝓘₇ Φ' p).IsInvertible := fun p hp =>
    AtlasPartsAux6.apa6_inv_dil Φ hΦ hc0.ne' p (hinv _ (hm p hp))
  set a : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ'
    (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p with ha_def
  set b : E7 → Alt 3 := fun p => s⁻¹ ^ 3 • chartReading Φ' ωF p with hb_def
  have hcl' : holderENormOn 3 0 (Metric.ball 0 1) (fun p => b p - a p) ≤
      ENNReal.ofReal (Sf.K A * (Sf.S k).err) := by
    have e : (fun p => s⁻¹ ^ 3 • (chartReading Φ' ωF p -
        chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p)) = fun p => b p - a p := by
      funext p; simp only [hb_def, ha_def, smul_sub]
    rw [← e]; exact hcl
  have ha_cd : ContDiffOn ℝ 2 a (Metric.ball (0 : E7) 1) :=
    ((apa_reading_cd Φ' hΦ' _ (AtlasPartsAux6.apa6_phiProd_smooth _ _)).const_smul _).contDiffOn
  have hb_cd : ContDiffOn ℝ 2 b (Metric.ball (0 : E7) 1) :=
    ((apa_reading_cd Φ' hΦ' _ hωsm).const_smul _).contDiffOn
  set sr : E7 → Alt 3 := fun p => ρ⁻¹ ^ 3 • chartReading ((G.atlas k).chart x) (Sf.datum hI k).φ p with hsr
  have hsr_pos : ∀ p ∈ Metric.ball (0 : E7) G.c₀, IsPositive (sr p) := by
    intro p hp
    exact csAux_isPositive_smul (apa_reading_pos _ _ p ((G.atlas k).isInvertible x p hp)
      ((Sf.datum hI k).positive _)) (inv_ne_zero hρpos.ne')
  have hb_eq : ∀ p, b p = t ^ 3 • sr (G.c₀ • p) := by
    intro p
    show s⁻¹ ^ 3 • chartReading (fun p => Φ (G.c₀ • p)) ωF p = _
    rw [apa_reading_dil Φ hΦ _ G.c₀ p]
    have e : chartReading Φ ωF (G.c₀ • p) =
        chartReading ((G.atlas k).chart x) (Sf.datum hI k).φ (G.c₀ • p) := by
      rw [hch', apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Φ hΦ _ _]
      rfl
    rw [e]
    simp only [hsr, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hC₀ : 0 < G.C₀ := by
    have h := ((G.atlas k).metric_equiv x 0 (Metric.mem_ball_self hc0) (E7.e 0)).2
    have hv : E7.e 0 ≠ 0 := fun h0 => by
      have := congrArg (E7.coord 0) h0; simp at this
    have hfv : frame (sr 0) (E7.e 0) ≠ 0 := fun h0 => hv ((frame (sr 0)).injective (by simpa using h0))
    have hn1 : 0 < ‖frame (sr 0) (E7.e 0)‖ ^ 2 := by positivity
    have hn2 : 0 < ‖E7.e 0‖ ^ 2 := by
      have : 0 < ‖E7.e 0‖ := norm_pos_iff.2 hv
      positivity
    by_contra hneg
    rw [not_lt] at hneg
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hneg (neg_nonpos.2 hn2.le)]
  have hC₀le : G.C₀ ≤ C₀' := le_max_left _ _
  have ha_adm : ∀ p ∈ Metric.ball (0 : E7) 1, a p ∈ Existence.AtlasPartsAux5.apa5Adm Cadm := by
    intro p hp
    have ea : a p = t ^ 3 • (ρ⁻¹ ^ 3 • chartReading Φ
        (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (G.c₀ • p)) := by
      have := congrFun hF4 p
      simpa using this
    have hpos : IsPositive (a p) := by
      rw [ea]; exact csAux_isPositive_smul (hwpos (G.c₀ • p) (hm p hp)) ht.ne'
    have hn : ‖a p‖ ≤ A := by
      have h1 := (apa_enorm_le_holder 3 0 a hp).trans hH4
      rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_ofReal_iff hA_pos.le] at h1
      exact h1
    have hlow : ∀ v : E7, A'⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (a p) v‖ ^ 2 := fun v =>
      le_trans (by gcongr; exact le_max_left _ _) (hmet' p hp v)
    exact Existence.AtlasPartsAux5.apa5_adm_mono (lt_max_of_lt_left hA'pos) (le_max_right _ _)
      (Existence.AtlasPartsAux5.apa5_adm_of_lower hpos hA'pos (hn.trans (le_max_left _ _)) hlow)
  have hb_adm : ∀ p ∈ Metric.ball (0 : E7) 1, b p ∈ Existence.AtlasPartsAux5.apa5Adm Cadm := by
    intro p hp
    have hp' := hm p hp
    have hw := hsr_pos _ hp'
    have hpos : IsPositive (b p) := by rw [hb_eq]; exact csAux_isPositive_smul hw ht.ne'
    have hm2 := (G.atlas k).metric_equiv x _ hp'
    have hCbC : Cb ≤ Cadm := le_max_left _ _
    refine Existence.AtlasPartsAux5.apa5_adm_mono hCbpos hCbC ⟨hpos, fun v => ?_⟩
    have hfr : ‖frame (b p) v‖ = t * ‖frame (sr (G.c₀ • p)) v‖ := by
      rw [hb_eq]; exact apa_frame_smul hw ht v
    rw [hfr, mul_pow]
    have h1 := (hm2 v).1
    have h2 := (hm2 v).2
    have hCb1 : C₀' / t ^ 2 ≤ Cb := le_max_left _ _
    have hCb2 : t ^ 2 * C₀' ≤ Cb := le_max_right _ _
    refine ⟨?_, ?_⟩
    · have hinvle : Cb⁻¹ ≤ t ^ 2 * G.C₀⁻¹ := by
        have h0 : 0 < G.C₀ / t ^ 2 := by positivity
        have h3 : G.C₀ / t ^ 2 ≤ Cb := by
          refine le_trans ?_ hCb1
          gcongr
        calc Cb⁻¹ ≤ (G.C₀ / t ^ 2)⁻¹ := inv_anti₀ h0 h3
          _ = t ^ 2 * G.C₀⁻¹ := by rw [inv_div, div_eq_mul_inv]
      calc Cb⁻¹ * ‖v‖ ^ 2 ≤ t ^ 2 * G.C₀⁻¹ * ‖v‖ ^ 2 := by gcongr
        _ = t ^ 2 * (G.C₀⁻¹ * ‖v‖ ^ 2) := by ring
        _ ≤ _ := by gcongr
    · calc t ^ 2 * ‖frame (sr (G.c₀ • p)) v‖ ^ 2 ≤ t ^ 2 * (G.C₀ * ‖v‖ ^ 2) := by gcongr
        _ = (t ^ 2 * G.C₀) * ‖v‖ ^ 2 := by ring
        _ ≤ Cb * ‖v‖ ^ 2 := by
          gcongr
          exact le_trans (by gcongr) hCb2
  have hAB : A ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hBbB : Bb ≤ B := le_max_right _ _
  have hBa : ∀ y ∈ Metric.ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 a y‖ₑ ≤ ENNReal.ofReal B ∧
      ‖iteratedFDeriv ℝ 2 a y‖ₑ ≤ ENNReal.ofReal B := fun y hy =>
    ⟨(Existence.AtlasPartsAux4.apa4_it_le 3 0 a (j := 1) (by norm_num) hy).trans
        (hH4.trans (ENNReal.ofReal_le_ofReal hAB)),
     (Existence.AtlasPartsAux4.apa4_it_le 3 0 a (j := 2) (by norm_num) hy).trans
        (hH4.trans (ENNReal.ofReal_le_ofReal hAB))⟩
  have hHb : holderENormOn 2 α₀ (Metric.ball 0 1) b ≤ ENNReal.ofReal Bb := by
    have e : b = t ^ 3 • (fun p => sr (G.c₀ • p)) := by
      funext p; exact hb_eq p
    rw [e]
    have h1 := holderENormOn_comp_smul 2 α₀ (lam := G.c₀) (c := 1) hc0 sr
    rw [mul_one] at h1
    have hmax : ENNReal.ofReal (max 1 (G.c₀ ^ (((2 : ℕ) : ℝ) + ((α₀ : ℝ≥0) : ℝ)))) = 1 := by
      rw [max_eq_left, ENNReal.ofReal_one]
      exact Real.rpow_le_one hc0.le hc1.le (by positivity)
    have hfb := (G.atlas k).form_bound x
    calc _ ≤ ENNReal.ofReal (t ^ 3) * holderENormOn 2 α₀ (Metric.ball 0 1) (fun p => sr (G.c₀ • p)) :=
          apa_holder_smul 2 α₀ _ _ (by positivity)
      _ ≤ ENNReal.ofReal (t ^ 3) * (1 * ENNReal.ofReal G.C₀) := by
          gcongr
          refine h1.trans ?_
          rw [hmax]
          gcongr
      _ = ENNReal.ofReal (t ^ 3 * G.C₀) := by
          rw [one_mul, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal Bb := ENNReal.ofReal_le_ofReal (by rw [hBbdef]; gcongr)
  have hBb : ∀ y ∈ Metric.ball (0 : E7) 1, ‖iteratedFDeriv ℝ 1 b y‖ₑ ≤ ENNReal.ofReal B ∧
      ‖iteratedFDeriv ℝ 2 b y‖ₑ ≤ ENNReal.ofReal B := fun y hy =>
    ⟨(Existence.AtlasPartsAux4.apa4_it_le 2 α₀ b (j := 1) (by norm_num) hy).trans
        (hHb.trans (ENNReal.ofReal_le_ofReal hBbB)),
     (Existence.AtlasPartsAux4.apa4_it_le 2 α₀ b (j := 2) (by norm_num) hy).trans
        (hHb.trans (ENNReal.ofReal_le_ofReal hBbB))⟩
  have hθ' := hθ (s := Metric.ball (0 : E7) 1) Metric.isOpen_ball (a := b) (b := a) hb_cd ha_cd
    hb_adm ha_adm hBb hBa
  have hread : ∀ p ∈ Metric.ball (0 : E7) 1, s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p =
      Scales.τ₀ (Is (k + Sf.N₀)).P • (Theta (a p) - Theta (b p)) := by
    intro p hp
    have hq := (hreg' p hp).1
    have h1 : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) (Φ' p) =
        atPoint (k := 4) (TauCeti.mextDeriv ωF) (Φ' p) -
          (Sf.datum hI k).τ₀ • Theta (atPoint ωF (Φ' p)) := apa_T1_pull (Sf.datum hI k) _ hf0 hld (Φ' p)
    have h2 : atPoint (k := 4) (TauCeti.mextDeriv ωF) (Φ' p) =
        Scales.τ₀ (Is (k + Sf.N₀)).P • atPoint (k := 4) (psiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Φ' p) :=
      AtlasPartsAux6.apa6_inner_d (Sf.S k) F (AtlasPartsAux6.apa6_aCore_smooth hI (k + Sf.N₀) F) hωsm (Φ' p) hq
    have h3 : atPoint (k := 4) (psiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Φ' p) =
        Theta (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φ' p)) :=
      (theta_phiProd _ _ (Φ' p)).symm
    have hL : atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) (Φ' p) =
        Scales.τ₀ (Is (k + Sf.N₀)).P • Theta (atPoint (k := 3) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Φ' p)) -
          Scales.τ₀ (Is (k + Sf.N₀)).P • Theta (atPoint (k := 3) ωF (Φ' p)) := by
      rw [h1, h2, h3]; rfl
    have key := Existence.AtlasPartsAux7b.apa7_read_id' (mfderiv 𝓘₇ 𝓘₇ Φ' p) (hinv' p hp)
      (w1 := atPoint (k := 3) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Φ' p)) (w2 := atPoint (k := 3) ωF (Φ' p))
      (apa_phiProd_pos (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH (Φ' p)) (hωpos (Φ' p))
      (Scales.τ₀ (Is (k + Sf.N₀)).P) hs (X := a p) (Y := b p) rfl rfl
    have e1 : s⁻¹ ^ 4 • chartReading Φ'
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p =
        s⁻¹ ^ 4 • (Scales.τ₀ (Is (k + Sf.N₀)).P • Theta (atPoint (k := 3) (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (Φ' p)) -
          Scales.τ₀ (Is (k + Sf.N₀)).P • Theta (atPoint (k := 3) ωF (Φ' p))).compContinuousLinearMap
            (mfderiv 𝓘₇ 𝓘₇ Φ' p : E7 →L[ℝ] E7) := by
      show s⁻¹ ^ 4 • (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁)
        (Φ' p)).compContinuousLinearMap (mfderiv 𝓘₇ 𝓘₇ Φ' p) = _
      rw [hL]
    exact e1.trans key
  have hmain' : holderENormOn 2 0 (Metric.ball 0 1) (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) ≤
      ENNReal.ofReal (KK * |Scales.τ₀ (Is (k + Sf.N₀)).P| * (Sf.S k).err) := by
    have hcong := apa_holder_congr 2 0 (Metric.isOpen_ball (x := (0 : E7)) (ε := 1))
      (f := fun p => s⁻¹ ^ 4 • chartReading Φ'
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
      (g := fun p => Scales.τ₀ (Is (k + Sf.N₀)).P • (Theta (a p) - Theta (b p))) hread
    rw [hcong]
    have hneg : (fun x => Theta (a x) - Theta (b x)) = fun x => -(Theta (b x) - Theta (a x)) := by
      funext x; rw [neg_sub]
    have hX : 0 ≤ 0 := le_rfl
    calc _ ≤ ENNReal.ofReal |Scales.τ₀ (Is (k + Sf.N₀)).P| *
          holderENormOn 2 0 (Metric.ball 0 1) (fun x => Theta (a x) - Theta (b x)) :=
          Existence.AtlasPartsAux7.apa7_holder_smul_abs 2 0 _ _ _
      _ = ENNReal.ofReal |Scales.τ₀ (Is (k + Sf.N₀)).P| *
          holderENormOn 2 0 (Metric.ball 0 1) (fun x => Theta (b x) - Theta (a x)) := by
          rw [hneg, Existence.AtlasPartsAux7.apa7_holder_neg]
      _ ≤ ENNReal.ofReal |Scales.τ₀ (Is (k + Sf.N₀)).P| * (ENNReal.ofReal Cθ *
          holderENormOn 2 0 (Metric.ball 0 1) (fun x => b x - a x)) := by gcongr
      _ ≤ ENNReal.ofReal |Scales.τ₀ (Is (k + Sf.N₀)).P| * (ENNReal.ofReal Cθ *
          (3 * ENNReal.ofReal (Sf.K A * (Sf.S k).err))) := by
          gcongr
          exact (Existence.AtlasPartsAux7.apa7_holder23 _ _).trans (by gcongr)
      _ = ENNReal.ofReal (KK * |Scales.τ₀ (Is (k + Sf.N₀)).P| * (Sf.S k).err) := by
          have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := by simp
          rw [h3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hCθ.le,
            ← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1
          rw [hKKdef]; ring
  have hsm : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) :=
    (isSmoothForm_T₁ (Sf.datum hI k)).mpullback hf0
  have hcdH : ContDiffOn ℝ 2 (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
      (Metric.ball (0 : E7) 1) :=
    ((apa_reading_cd Φ' hΦ' _ hsm).const_smul _).contDiffOn
  have hg : ∀ p, ρ⁻¹ ^ 4 • chartReading ((G.atlas k).chart x) (Sf.datum hI k).T₁ p =
      ρ⁻¹ ^ 4 • chartReading Φ
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p := by
    intro p
    rw [hch', apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Φ hΦ _ p]
  have hHg : ∀ p, (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) (G.c₀⁻¹ • p) =
      t ^ 4 • (ρ⁻¹ ^ 4 • chartReading Φ
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) := by
    intro p
    show s⁻¹ ^ 4 • chartReading (fun p => Φ (G.c₀ • p)) _ (G.c₀⁻¹ • p) = _
    rw [apa_reading_dil Φ hΦ _ G.c₀ (G.c₀⁻¹ • p), smul_inv_smul₀ hc0.ne', smul_smul, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hgeq : (fun p => ρ⁻¹ ^ 4 • chartReading ((G.atlas k).chart x) (Sf.datum hI k).T₁ p) =
      t⁻¹ ^ 4 • (fun p => (fun p => s⁻¹ ^ 4 • chartReading Φ'
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) (G.c₀⁻¹ • p)) := by
    funext p
    simp only [Pi.smul_apply]
    have h2 : s⁻¹ ^ 4 • chartReading Φ'
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) (G.c₀⁻¹ • p) =
        t ^ 4 • (ρ⁻¹ ^ 4 • chartReading Φ
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) := hHg p
    rw [hg p, h2, smul_smul]
    have : t⁻¹ ^ 4 * t ^ 4 = 1 := by field_simp
    rw [this, one_smul]
  unfold torsionChart
  rw [hgeq]
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  have hc1' := apa_holder_smul 1 α₀ (Metric.ball (0 : E7) G.c₀) (fun p => (fun p => s⁻¹ ^ 4 •
    chartReading Φ' (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
      (G.c₀⁻¹ • p)) (c := t⁻¹ ^ 4) (by positivity)
  have hcs := holderENormOn_comp_smul 1 α₀ (lam := G.c₀⁻¹) (c := G.c₀) (inv_pos.2 hc0)
    (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
  rw [inv_mul_cancel₀ hc0.ne'] at hcs
  have hc21 := apa_c2_c1 (α := α₀) hα (c := (0 : E7)) (r := 1) le_rfl hcdH
  have hMcast : (((1 : ℕ) : ℝ) + ((α₀ : ℝ≥0) : ℝ)) = 1 + (α₀ : ℝ) := by simp
  rw [hMcast] at hcs
  have hε : Scales.ε (Is (k + Sf.N₀)).P = (Sf.datum hI k).gs / (Sf.datum hI k).LT := rfl
  have herr : (Sf.S k).err = Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) := by
    rw [Sf.err_eq k, hε, one_div_div]
  have hE := epsLog_nonneg (Sf.datum hI k)
  have hτ : Scales.τ₀ (Is (k + Sf.N₀)).P = (Sf.datum hI k).τ₀ := rfl
  rw [hτ, herr] at hmain'
  set Ee : ℝ := (Sf.datum hI k).gs / (Sf.datum hI k).LT * Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)
    with hEe
  have hXle : KK * |(Sf.datum hI k).τ₀| * (Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) ≤ |KK| * |Sf.C| * |(Sf.datum hI k).τ₀| * Ee := by
    have e1 : KK * |(Sf.datum hI k).τ₀| * (Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) = (KK * Sf.C) * |(Sf.datum hI k).τ₀| * Ee := by
      rw [hEe]; ring
    rw [e1]
    have : KK * Sf.C ≤ |KK| * |Sf.C| := by rw [← abs_mul]; exact le_abs_self _
    gcongr
  have hMnn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  calc _ ≤ ENNReal.ofReal (t⁻¹ ^ 4) * holderENormOn 1 α₀ (Metric.ball 0 G.c₀) (fun p =>
        (fun p => s⁻¹ ^ 4 • chartReading Φ'
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) (G.c₀⁻¹ • p)) :=
        hc1'
    _ ≤ ENNReal.ofReal (t⁻¹ ^ 4) * (ENNReal.ofReal M * (2 * ENNReal.ofReal
          (KK * |(Sf.datum hI k).τ₀| * (Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
            Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs))))) := by
        gcongr
        refine hcs.trans ?_
        gcongr
        exact hc21.trans (by gcongr)
    _ = ENNReal.ofReal (t⁻¹ ^ 4 * (M * (2 * (KK * |(Sf.datum hI k).τ₀| * (Sf.C *
          ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
            Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)))))) := by
        symm
        rw [ENNReal.ofReal_mul (p := t⁻¹ ^ 4) (pow_nonneg (inv_nonneg.2 ht.le) 4),
          ENNReal.ofReal_mul (p := M) hMnn, ENNReal.ofReal_mul (p := 2) (by norm_num)]
        simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 ≤ t⁻¹ ^ 4 * M * 2 := by positivity
        calc t⁻¹ ^ 4 * (M * (2 * _)) = (t⁻¹ ^ 4 * M * 2) * _ := by ring
          _ ≤ (t⁻¹ ^ 4 * M * 2) * (|KK| * |Sf.C| * |(Sf.datum hI k).τ₀| * Ee) :=
              mul_le_mul_of_nonneg_left hXle hpos
          _ = _ := by rw [hEe]; ring

/-- **Lemma (shell core charts).** Same hypotheses with the ball in the shell `{r_c/2 ≤ g_s r_Y ≤ 2r_c}`.
Proof plan: steps (1), (3) of `torsion_chart_coreInner`, then `ApproxSolution.shell_torsion3` (its region hypothesis
is exactly the shell; conclusion `‖s⁻⁴Φ^*T₁‖_{C²} ≤ K(A)|τ₀|err`) and (5). -/
theorem torsion_chart_coreShell (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ C : ℝ, ∀ k (x : (Sf.datum hI k).M) (F : Fam)
      (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀,
        Scales.rc (Is (k + Sf.N₀)).P / 2 ≤ (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2 ∧
        (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2 ≤ 2 * Scales.rc (Is (k + Sf.N₀)).P) →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Sf.datum hI k).ρ x ≤ 2 * max (Is (k + Sf.N₀)).P.gs
          ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2) →
      torsionChart (Sf.datum hI k) (G.atlas k) x ≤
        ENNReal.ofReal (C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|) := by
  have hc0 : 0 < G.c₀ := G.c₀_pos
  have hc1 : G.c₀ < 1 := G.c₀_lt_one
  have ht : 0 < 2 * G.c₀ := by positivity
  set t : ℝ := 2 * G.c₀ with htdef
  set A : ℝ := max (t ^ 3 * A₀) (A₀ / t ^ 2) with hAdef
  set M : ℝ := max 1 (G.c₀⁻¹ ^ ((1 : ℝ) + (α₀ : ℝ))) with hMdef
  refine ⟨t⁻¹ ^ 4 * M * 2 * |Sf.K A| * |Sf.C|, ?_⟩
  intro k x F Φ hΦ hch hreg hρ hC3 hmet
  have hρpos : 0 < (Sf.datum hI k).ρ x := csAux_rho_pos _ x
  set ρ := (Sf.datum hI k).ρ x with hρdef
  have hf0 : ContMDiff 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k F) := coreMap_smooth _ F
  have hld : IsLocalDiffeomorph 𝓘₇ 𝓘₇ ∞ (Sf.coreMapD hI k F) := coreMap_localDiffeo _ F
  have hch' : (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ := hch
  have hinv : ∀ p ∈ Metric.ball (0 : E7) G.c₀, (mfderiv 𝓘₇ 𝓘₇ Φ p).IsInvertible := by
    intro p hp
    have h1 := (G.atlas k).isInvertible x p hp
    have h2 := hld.isInvertible_mfderiv (by simp) (Φ p)
    have h3 : (mfderiv 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Φ p) : E7 →L[ℝ] E7).comp
        (mfderiv 𝓘₇ 𝓘₇ Φ p) = mfderiv 𝓘₇ 𝓘₇ ((G.atlas k).chart x) p := by
      rw [hch']
      exact (mfderiv_comp p ((hf0.mdifferentiable (by simp)) _) ((hΦ.mdifferentiable (by simp)) _)).symm
    exact apa_inv_of_comp h3 h2 h1
  have hwpos : ∀ p ∈ Metric.ball (0 : E7) G.c₀, IsPositive (ρ⁻¹ ^ 3 •
      chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) := by
    intro p hp
    exact csAux_isPositive_smul (apa_reading_pos Φ _ p (hinv p hp)
      (apa_phiProd_pos _ _ (Φ p))) (inv_ne_zero hρpos.ne')
  have hA₀ : 0 < A₀ := by
    by_contra hneg
    rw [not_lt] at hneg
    have h0 := apa_enorm_le_holder 3 0 (s := Metric.ball (0 : E7) G.c₀)
      (fun p ↦ ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p)
      (x := 0) (Metric.mem_ball_self hc0)
    have h1 := h0.trans (hC3.trans (by rw [ENNReal.ofReal_of_nonpos hneg]))
    have h2 : ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) 0 = 0 :=
      enorm_eq_zero.1 (le_antisymm h1 zero_le)
    exact apa_pos_ne_zero (hwpos 0 (Metric.mem_ball_self hc0)) h2
  have hm : ∀ p ∈ Metric.ball (0 : E7) 1, G.c₀ • p ∈ Metric.ball (0 : E7) G.c₀ := by
    intro p hp
    rw [mem_ball_zero_iff] at hp ⊢
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    nlinarith
  set s : ℝ := ρ / 2 with hsdef
  have hs : 0 < s := by positivity
  set Φ' : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH := fun p => Φ (G.c₀ • p) with hΦ'def
  have hΦ' : ContMDiff 𝓘₇ 𝓘₇ ∞ Φ' :=
    hΦ.comp ((contDiff_id.const_smul G.c₀).contMDiff)
  have hreg' : ∀ p ∈ Metric.ball (0 : E7) 1,
      Scales.rc (Is (k + Sf.N₀)).P / 2 ≤ (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2 ∧
      (Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2 ≤ 2 * Scales.rc (Is (k + Sf.N₀)).P ∧
      s ≤ max (Is (k + Sf.N₀)).P.gs ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ' p).1.2) := by
    intro p hp
    have hp' := hm p hp
    obtain ⟨h1, h2⟩ := hreg _ hp'
    refine ⟨h1, h2, ?_⟩
    have := hρ _ hp'
    simp only [hsdef]
    linarith
  have hF4 : (fun p => s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) =
      t ^ 3 • (fun p => ρ⁻¹ ^ 3 •
        chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (G.c₀ • p)) := by
    funext p
    rw [apa_reading_dil Φ hΦ _ G.c₀ p]
    simp only [Pi.smul_apply, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hH4 : holderENormOn 3 0 (Metric.ball 0 1)
      (fun p => s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤
        ENNReal.ofReal A := by
    rw [hF4]
    have h1 := holderENormOn_comp_smul 3 0 (lam := G.c₀) (c := 1) hc0
      (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p)
    rw [mul_one] at h1
    have hmax : ENNReal.ofReal (max 1 (G.c₀ ^ (((3 : ℕ) : ℝ) + ((0 : ℝ≥0) : ℝ)))) = 1 := by
      rw [max_eq_left, ENNReal.ofReal_one]
      refine Real.rpow_le_one hc0.le hc1.le (by simp)
    calc _ ≤ ENNReal.ofReal (t ^ 3) * holderENormOn 3 0 (Metric.ball 0 1)
          (fun p => ρ⁻¹ ^ 3 • chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH)
            (G.c₀ • p)) := apa_holder_smul 3 0 _ _ (by positivity)
      _ ≤ ENNReal.ofReal (t ^ 3) * (1 * ENNReal.ofReal A₀) := by
          gcongr
          refine h1.trans ?_
          rw [hmax]
          gcongr
      _ = ENNReal.ofReal (t ^ 3 * A₀) := by
          rw [one_mul, ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal A := ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmet' : ∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤
      ‖frame (s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2 := by
    intro p hp v
    have hform := congrFun hF4 p
    simp only [Pi.smul_apply] at hform
    rw [hform]
    have hw := hwpos (G.c₀ • p) (hm p hp)
    rw [apa_frame_smul hw ht v, mul_pow]
    have hmt := hmet (G.c₀ • p) (hm p hp) v
    have hAinv : A⁻¹ ≤ t ^ 2 * A₀⁻¹ := by
      have h0 : 0 < A₀ / t ^ 2 := by positivity
      have := inv_anti₀ h0 (le_max_right (t ^ 3 * A₀) (A₀ / t ^ 2))
      calc A⁻¹ ≤ (A₀ / t ^ 2)⁻¹ := this
        _ = t ^ 2 * A₀⁻¹ := by rw [inv_div, div_eq_mul_inv]
    calc A⁻¹ * ‖v‖ ^ 2 ≤ t ^ 2 * A₀⁻¹ * ‖v‖ ^ 2 := by gcongr
      _ = t ^ 2 * (A₀⁻¹ * ‖v‖ ^ 2) := by ring
      _ ≤ _ := by gcongr
  have hpos' : ∀ p ∈ Metric.ball (0 : E7) 1,
      IsPositive (s⁻¹ ^ 3 • chartReading Φ' (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) := by
    intro p hp
    have hform := congrFun hF4 p
    simp only [Pi.smul_apply] at hform
    rw [hform]
    exact csAux_isPositive_smul (hwpos (G.c₀ • p) (hm p hp)) ht.ne'
  have hmain := (Sf.S k).shell_torsion3 F Φ' s A hs hΦ' hreg' hH4 hmet' hpos'
  have hU : (fun q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH =>
      atPoint (k := 4) (TauCeti.mextDeriv (TauCeti.mpullback 𝓘₇ 𝓘₇
        (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ)) q -
        Scales.τ₀ (Is (k + Sf.N₀)).P • Theta (atPoint (TauCeti.mpullback 𝓘₇ 𝓘₇
          (coreMap (Is (k + Sf.N₀)) F) (Sf.S k).φ) q)) =
      TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁ :=
    funext fun q => (apa_T1_pull (Sf.datum hI k) _ hf0 hld q).symm
  have hmain' : holderENormOn 2 0 (Metric.ball 0 1) (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) ≤
      ENNReal.ofReal (Sf.K A * |Scales.τ₀ (Is (k + Sf.N₀)).P| * (Sf.S k).err) := by
    rw [← hU]; exact hmain
  have hsm : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) :=
    (isSmoothForm_T₁ (Sf.datum hI k)).mpullback hf0
  have hcdH : ContDiffOn ℝ 2 (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
      (Metric.ball (0 : E7) 1) :=
    ((apa_reading_cd Φ' hΦ' _ hsm).const_smul _).contDiffOn
  have hg : ∀ p, ρ⁻¹ ^ 4 • chartReading ((G.atlas k).chart x) (Sf.datum hI k).T₁ p =
      ρ⁻¹ ^ 4 • chartReading Φ
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p := by
    intro p
    rw [hch', apa_reading_comp (Sf.datum hI k).toSevenManifold (Sf.coreMapD hI k F) hf0 Φ hΦ _ p]
  have hHg : ∀ p, (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) (G.c₀⁻¹ • p) =
      t ^ 4 • (ρ⁻¹ ^ 4 • chartReading Φ
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) := by
    intro p
    show s⁻¹ ^ 4 • chartReading (fun p => Φ (G.c₀ • p)) _ (G.c₀⁻¹ • p) = _
    rw [apa_reading_dil Φ hΦ _ G.c₀ (G.c₀⁻¹ • p), smul_inv_smul₀ hc0.ne', smul_smul, smul_smul]
    congr 1
    simp only [hsdef, htdef]
    field_simp
  have hgeq : (fun p => ρ⁻¹ ^ 4 • chartReading ((G.atlas k).chart x) (Sf.datum hI k).T₁ p) =
      t⁻¹ ^ 4 • (fun p => (fun p => s⁻¹ ^ 4 • chartReading Φ'
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) (G.c₀⁻¹ • p)) := by
    funext p
    simp only [Pi.smul_apply]
    have h2 : s⁻¹ ^ 4 • chartReading Φ'
        (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) (G.c₀⁻¹ • p) =
        t ^ 4 • (ρ⁻¹ ^ 4 • chartReading Φ
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) := hHg p
    rw [hg p, h2, smul_smul]
    have : t⁻¹ ^ 4 * t ^ 4 = 1 := by field_simp
    rw [this, one_smul]
  unfold torsionChart
  rw [hgeq]
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  have hc1' := apa_holder_smul 1 α₀ (Metric.ball (0 : E7) G.c₀) (fun p => (fun p => s⁻¹ ^ 4 •
    chartReading Φ' (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
      (G.c₀⁻¹ • p)) (c := t⁻¹ ^ 4) (by positivity)
  have hcs := holderENormOn_comp_smul 1 α₀ (lam := G.c₀⁻¹) (c := G.c₀) (inv_pos.2 hc0)
    (fun p => s⁻¹ ^ 4 • chartReading Φ'
      (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p)
  rw [inv_mul_cancel₀ hc0.ne'] at hcs
  have hc21 := apa_c2_c1 (α := α₀) hα (c := (0 : E7)) (r := 1) le_rfl hcdH
  have hMcast : (((1 : ℕ) : ℝ) + ((α₀ : ℝ≥0) : ℝ)) = 1 + (α₀ : ℝ) := by simp
  rw [hMcast] at hcs
  have hε : Scales.ε (Is (k + Sf.N₀)).P = (Sf.datum hI k).gs / (Sf.datum hI k).LT := rfl
  have herr : (Sf.S k).err = Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) := by
    rw [Sf.err_eq k, hε, one_div_div]
  have hE := epsLog_nonneg (Sf.datum hI k)
  have hτ : Scales.τ₀ (Is (k + Sf.N₀)).P = (Sf.datum hI k).τ₀ := rfl
  rw [hτ, herr] at hmain'
  set Ee : ℝ := (Sf.datum hI k).gs / (Sf.datum hI k).LT * Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)
    with hEe
  have hXle : Sf.K A * |(Sf.datum hI k).τ₀| * (Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) ≤ |Sf.K A| * |Sf.C| * |(Sf.datum hI k).τ₀| * Ee := by
    have e1 : Sf.K A * |(Sf.datum hI k).τ₀| * (Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
      Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) = (Sf.K A * Sf.C) * |(Sf.datum hI k).τ₀| * Ee := by
      rw [hEe]; ring
    rw [e1]
    have : Sf.K A * Sf.C ≤ |Sf.K A| * |Sf.C| := by rw [← abs_mul]; exact le_abs_self _
    gcongr
  have hMnn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  calc _ ≤ ENNReal.ofReal (t⁻¹ ^ 4) * holderENormOn 1 α₀ (Metric.ball 0 G.c₀) (fun p =>
        (fun p => s⁻¹ ^ 4 • chartReading Φ'
          (TauCeti.mpullback 𝓘₇ 𝓘₇ (Sf.coreMapD hI k F) (Sf.datum hI k).T₁) p) (G.c₀⁻¹ • p)) :=
        hc1'
    _ ≤ ENNReal.ofReal (t⁻¹ ^ 4) * (ENNReal.ofReal M * (2 * ENNReal.ofReal
          (Sf.K A * |(Sf.datum hI k).τ₀| * (Sf.C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
            Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs))))) := by
        gcongr
        refine hcs.trans ?_
        gcongr
        exact hc21.trans (by gcongr)
    _ = ENNReal.ofReal (t⁻¹ ^ 4 * (M * (2 * (Sf.K A * |(Sf.datum hI k).τ₀| * (Sf.C *
          ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
            Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)))))) := by
        symm
        rw [ENNReal.ofReal_mul (p := t⁻¹ ^ 4) (pow_nonneg (inv_nonneg.2 ht.le) 4),
          ENNReal.ofReal_mul (p := M) hMnn, ENNReal.ofReal_mul (p := 2) (by norm_num)]
        simp
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hpos : 0 ≤ t⁻¹ ^ 4 * M * 2 := by positivity
        calc t⁻¹ ^ 4 * (M * (2 * _)) = (t⁻¹ ^ 4 * M * 2) * _ := by ring
          _ ≤ (t⁻¹ ^ 4 * M * 2) * (|Sf.K A| * |Sf.C| * |(Sf.datum hI k).τ₀| * Ee) :=
              mul_le_mul_of_nonneg_left hXle hpos
          _ = _ := by rw [hEe]; ring

/-- **Core-type charts** (from `torsion_chart_coreInner`, `torsion_chart_coreShell`). -/
theorem torsion_chart_coreType (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) (A₀ : ℝ) :
    ∃ C : ℝ, ∀ k (x : (Sf.datum hI k).M) (F : Fam)
      (Φ : E7 → CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ → (G.atlas k).chart x = Sf.coreMapD hI k F ∘ Φ →
      CoreRegion hI Sf k G.c₀ Φ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (Sf.datum hI k).ρ x ≤ 2 * max (Is (k + Sf.N₀)).P.gs
          ((Is (k + Sf.N₀)).P.gs * (Is (k + Sf.N₀)).AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 G.c₀)
        (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) ≤ ENNReal.ofReal A₀ →
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤
        ‖frame (((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
          chartReading Φ (phiProd (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) p) v‖ ^ 2) →
      torsionChart (Sf.datum hI k) (G.atlas k) x ≤
        ENNReal.ofReal (C * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|) := by
  obtain ⟨C1, h1⟩ := torsion_chart_coreInner hI hF Sf G A₀
  obtain ⟨C2, h2⟩ := torsion_chart_coreShell hI hF Sf G A₀
  refine ⟨max C1 C2, fun k x F Φ hΦ hc hreg hρ hC3 hmet ↦ ?_⟩
  have hE := epsLog_nonneg (Sf.datum hI k)
  have hτ : 0 ≤ |(Sf.datum hI k).τ₀| := abs_nonneg _
  have key : ∀ Ci : ℝ, Ci ≤ max C1 C2 →
      ENNReal.ofReal (Ci * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
        Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|) ≤
      ENNReal.ofReal (max C1 C2 * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
        Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|) := by
    intro Ci hCi
    apply ENNReal.ofReal_le_ofReal
    have := mul_le_mul_of_nonneg_right hCi hE
    calc Ci * ((Sf.datum hI k).gs / (Sf.datum hI k).LT) *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs) * |(Sf.datum hI k).τ₀|
        = Ci * ((Sf.datum hI k).gs / (Sf.datum hI k).LT *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) * |(Sf.datum hI k).τ₀| := by ring
      _ ≤ max C1 C2 * ((Sf.datum hI k).gs / (Sf.datum hI k).LT *
          Real.log ((Sf.datum hI k).LT / (Sf.datum hI k).gs)) * |(Sf.datum hI k).τ₀| :=
          mul_le_mul_of_nonneg_right this hτ
      _ = _ := by ring
  rcases hreg with hr | hr
  · exact (h1 k x F Φ hΦ hc hr hρ hC3 hmet).trans (key C1 (le_max_left _ _))
  · exact (h2 k x F Φ hΦ hc hr hρ hC3 hmet).trans (key C2 (le_max_right _ _))

/-- **The atlas sees the kernel forms through the bulk cover** (what `kernel_norm2`
needs and `CoverAtlas` does not give). Uniform constant `A₁`; for every centre `x`, either
(a) the ball maps into `{r_M ≤ 2R}`, where every `κ_a` vanishes (`kappa_vanish`); or
(b) on the ball `Φ_x = bulkMap ∘ Φ̃` with `Φ̃ : ℝ⁷ → BulkCover` smooth, and the scaled readings
`ρ(x)⁻¹Φ̃^*θ`, `ρ(x)⁻¹Φ̃^*eⁱ` (1-forms: one power of `ρ`, as `ρ(x)⁻³` for the 3-forms `k_a` they build) and the
function `cutoff(r_min∘bulkProj∘Φ̃/(2R))` (degree 0, no power) have `C²` norm `≤ A₁` on `B_{c₀}`.
Scale check: `|θ|_g = |eⁱ|_g = 1` and `ρ^j|∇^jθ| ≲ ρ|dθ| ≲ ρ(m̃ + g_s/r²) ≲ 1`; the cutoff varies only on
`2R ≤ r_min ≤ 4R`, where `ρ ≍ r_min ≍ R` and `ρ|d r_min|/R ≲ 1`.
Who supplies it (concrete atlas, `fam_atlas_models2`): bulk charts take (b) with their own `Φ̃`; core charts of
the compact part of `Y` (centres with `g_s r_Y ≤ 3R₁g_s = 1.5R`, `c₀` small) take (a); core charts on the end
(`Φ̃ = (dilation, endMap ∘ …)`, ball in `{r_Y > R₁}` and in `{r_M > R}`) take (b) with
`Φ̃ := NearPlaneData'.lift F ∘ (n, z)-chart` (`nu_lift`, `coreMap_bulkMap`: `coreMap F (n, endMap z) =
bulkMap (lift F (n, z))`), bounds from `lift_theta` (`θ = g_sθ_model + A_F`) and `lift_proj` (coframe). -/
def KernelAtlas (hI : FamilyScales Is) (Sf : SolFamily Is) (G : HGeometry (Sf.datum hI) α₀) : Prop :=
  ∃ A₁ : ℝ, ∀ k (x : (Sf.datum hI k).M),
    (∀ p ∈ Metric.ball (0 : E7) G.c₀,
      (Sf.datum hI k).r ((G.atlas k).chart x p) ≤ 2 * (Is (k + Sf.N₀)).P.R) ∨
    (∃ Φ : E7 → BulkCover (Is (k + Sf.N₀)).D, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ ∧
      (∀ p ∈ Metric.ball (0 : E7) G.c₀, (G.atlas k).chart x p = Sf.bulkMapD hI k (Φ p)) ∧
      holderENormOn 2 0 (Metric.ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ •
        chartReading Φ (thetaCover (Is (k + Sf.N₀)).D).val p) ≤ ENNReal.ofReal A₁ ∧
      (∀ i : Fin 6, holderENormOn 2 0 (Metric.ball 0 G.c₀) (fun p ↦ ((Sf.datum hI k).ρ x)⁻¹ •
        chartReading Φ (coframeCover (Is (k + Sf.N₀)).D i) p) ≤ ENNReal.ofReal A₁) ∧
      holderENormOn 2 0 (Metric.ball 0 G.c₀) (fun p ↦ cutoff (rmin (Is (k + Sf.N₀)).P.L2
        (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ p)) /
          (2 * (Is (k + Sf.N₀)).P.R))) ≤ ENNReal.ofReal A₁)

/-- **Lemma.** The kernel forms vanish on `{r_M ≤ 2R}` (not only on `{r_M ≤ R}` as recorded in
`KernelSpec`). Proof: for `R < r_M(x) ≤ 2R`, `x = bulkMap p` (`bulkMap_onto`) with `r_min(bulkProj p) = r_M(x)`
(`bulkMap_radius`), so `1 − cutoff(r_min/(2R)) = 0` (`cutoff t = 1` for `t ≤ 1`) and `bulkMap^*κ_a = 0` at `p`; the
differential of `bulkMap` at `p` is invertible (`bulkMap_localDiffeo`), so `κ_a(x) = 0`. -/
theorem kappa_vanish (hI : FamilyScales Is) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ) :
    ∀ k a (x : (Sf.datum hI k).M), (Sf.datum hI k).r x ≤ 2 * (Is (k + Sf.N₀)).P.R → κ k a x = 0 := by
  intro k a x hx
  obtain ⟨-, h2, h3⟩ := hκ k a
  by_cases hxR : (Sf.datum hI k).r x ≤ (Is (k + Sf.N₀)).P.R
  · exact h3 x hxR
  · rw [not_le] at hxR
    obtain ⟨p, rfl⟩ := bulkMap_onto (Is (k + Sf.N₀)) x hxR
    have hpb := bulkMap_radius (Is (k + Sf.N₀)) p
    have hRpos := (Is (k + Sf.N₀)).P.R_pos
    have h1 : cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D p) / (2 * (Is (k + Sf.N₀)).P.R)) = 1 := by
      apply Curv.cutoff_of_le
      rw [div_le_one (by positivity), ← hpb]
      exact hx
    have h4 := h2 p
    rw [h1, sub_self, zero_smul] at h4
    exact ((bulkMap_localDiffeo (Is (k + Sf.N₀)) p).mpullback_apply_eq_zero_iff (by simp)).1 h4

/-- **Lemma (H10).** `‖κ_a‖_{C^{1,α}_0} ≤ C` in an atlas with `KernelAtlas` (restated:
the hypothesis `CoverAtlas` is replaced by `KernelAtlas`, which carries the needed bounds).
Proof plan: case (a): the reading of `κ_a` vanishes on the open ball (`kappa_vanish`), so its `C^{1,α}` norm is
`0`. Case (b): on the ball, `chartReading (bulkMap ∘ Φ̃) κ_a = chartReading Φ̃ (bulkMap^*κ_a)` (chain rule, the
two maps agree on the open ball) `= (1 − cutoff(…))·Φ̃^*k_a` (`KernelSpec`), and `ρ(x)⁻³Φ̃^*k_a` is a wedge of three
of the 1-forms `ρ(x)⁻¹Φ̃^*θ`, `ρ(x)⁻¹Φ̃^*eⁱ` (`kForm`); products of `C²`-bounded maps are `C²`-bounded
(`HolderBall` bilinear lemmas) and `C² ⇒ C^{1,α}` on the ball (`eHolderNorm_le_two_mul_sup_fderiv`, `c₀ < 1`). -/
theorem kernel_norm2 (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Sf : SolFamily Is)
    (κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3) (hκ : KernelSpec hI Sf κ)
    (G : HGeometry (Sf.datum hI) α₀) (hK : KernelAtlas hI Sf G) :
    ∃ C : ℝ, ∀ k a, (G.atlas k).weightedNorm 1 0 0 (κ k a) ≤ ENNReal.ofReal C := by
  obtain ⟨A₁, hA₁⟩ := hK
  have hα : α₀ ≤ 1 := by unfold α₀; norm_num
  obtain ⟨Kf, hKf⟩ := apa_kchain (α := α₀) hα apaW11 apaW12
  refine ⟨max (Kf (max A₁ 0)) 0, fun k a => ?_⟩
  unfold ScaleAtlas.weightedNorm
  refine iSup_le fun x => ?_
  have hw : ((Sf.datum hI k).w 0 x)⁻¹ * (Sf.datum hI k).ρ x ^ (0 : ℝ) = 1 := by
    simp [G2Datum.w]
  rw [hw, ENNReal.ofReal_one, one_mul]
  have hc1 : G.c₀ ≤ 1 := G.c₀_lt_one.le
  rcases hA₁ k x with h | ⟨Φ, hΦ, hch, hθ, hcf, hcut⟩
  · have h0 : ∀ p ∈ ball (0 : E7) G.c₀, ((Sf.datum hI k).ρ x)⁻¹ ^ 3 •
        chartReading ((G.atlas k).chart x) (κ k a) p = (fun _ : E7 => (0 : Alt 3)) p := by
      intro p hp
      have : κ k a ((G.atlas k).chart x p) = 0 :=
        kappa_vanish hI Sf κ hκ k a _ (h p hp)
      have hz : chartReading ((G.atlas k).chart x) (κ k a) p = 0 := by
        unfold chartReading
        rw [this]
        ext v
        rfl
      rw [hz]
      simp
    rw [apa_holder_congr _ _ isOpen_ball h0, apa_holder_zero]
    exact zero_le
  · obtain ⟨u0, u1, u2, hu, hshape⟩ := apa_kform_shape (Is (k + Sf.N₀)) a
    have hsm : ∀ u : TauCeti.RoughForm 𝓘₇ (BulkCover (Is (k + Sf.N₀)).D) ℝ 1,
        (u = (thetaCover (Is (k + Sf.N₀)).D).val ∨ ∃ i : Fin 6, u = coframeCover (Is (k + Sf.N₀)).D i) →
        TauCeti.IsSmoothForm 𝓘₇ ∞ u ∧
        holderENormOn 2 0 (ball 0 G.c₀) (fun p => ((Sf.datum hI k).ρ x)⁻¹ • chartReading Φ u p) ≤
          ENNReal.ofReal (max A₁ 0) := by
      intro u hu
      rcases hu with rfl | ⟨i, rfl⟩
      · exact ⟨(thetaCover _).isSmoothForm, hθ.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
      · exact ⟨kcoframe_smooth _ i, (hcf i).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
    have hcd : ∀ u : TauCeti.RoughForm 𝓘₇ (BulkCover (Is (k + Sf.N₀)).D) ℝ 1,
        TauCeti.IsSmoothForm 𝓘₇ ∞ u →
        ContDiffOn ℝ 2 (fun p => ((Sf.datum hI k).ρ x)⁻¹ • chartReading Φ u p) (ball 0 G.c₀) :=
      fun u hu => ((apa_reading_cd Φ hΦ u hu).const_smul _).contDiffOn
    have h0 := hsm u0 (hu u0 (by simp))
    have h1 := hsm u1 (hu u1 (by simp))
    have h2 := hsm u2 (hu u2 (by simp))
    have hfct : ContDiff ℝ 2 (fun p => Real.smoothTransition
        (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
          (bulkProj (Is (k + Sf.N₀)).D (Φ p)) / (2 * (Is (k + Sf.N₀)).P.R) - 1)) :=
      contMDiff_iff_contDiff.1 (((kcut_contMDiff (Is (k + Sf.N₀)).D).comp hΦ).of_le (by simp))
    have hcutd : ContDiffOn ℝ 2 (fun p => cutoff (rmin (Is (k + Sf.N₀)).P.L2
        (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D (Φ p)) /
          (2 * (Is (k + Sf.N₀)).P.R))) (ball 0 G.c₀) :=
      (contDiff_const.sub hfct).contDiffOn
    have hread := apa_read_pull (X := (Sf.datum hI k).toSevenManifold) (N := BulkCover (Is (k + Sf.N₀)).D) (Sf.bulkMapD hI k) (bulkMap_smooth (Is (k + Sf.N₀))) Φ hΦ (κ k a)
      ((G.atlas k).chart x) (isOpen_ball (x := (0 : E7)) (ε := G.c₀)) hch
      (fun y => 1 - cutoff (rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT
        (bulkProj (Is (k + Sf.N₀)).D y) / (2 * (Is (k + Sf.N₀)).P.R))) (kForm (Is (k + Sf.N₀)) a)
      (fun y => (hκ k a).2.1 y) u0 u1 u2 hshape ((Sf.datum hI k).ρ x)
    rw [apa_holder_congr _ _ isOpen_ball hread]
    have hmain := hKf (c := 0) (r := G.c₀) hc1 (le_max_right A₁ 0) (hcd u0 h0.1) (hcd u1 h1.1)
      (hcd u2 h2.1) hcutd h0.2 h1.2 h2.2 (hcut.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    exact hmain.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

end Approx
end EinsteinSmallDiameter
