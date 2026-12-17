import EinsteinSmallDiameter.Existence.SpacesBuild
import EinsteinSmallDiameter.Models.Hypotheses
import EinsteinSmallDiameter.Existence.SpacesIntegralsAux

/-!
# The integral functionals `Π_K`, `π_K`, `∫ u dμ` and their lemmas

The definitions `G2Datum.PiK`, `G2Datum.piK4`, `G2Datum.intU` are here, not in
`PackageSpaces.lean`, so that the facts the construction of the
spaces needs about them can be stated in a file of their own.

Lemmas (integrability and size of the integrands; all TRUE as stated):
`piK4_add'`, `piK4_bound'`, `intU_add'`, `intU_bound'`. Proved: `piK4_smul'`, `intU_smul'`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set MeasureTheory

namespace EinsteinSmallDiameter
namespace Existence

open Models Assembly

local notation "𝓘₇" => 𝓘(ℝ, E7)

namespace G2Datum

variable (D : G2Datum)

/-- `Π_K η = (∫⟨η, κ_a⟩_φ dμ)_a`. -/
noncomputable def PiK (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun a => ∫ z, inner3φ (D.φ z.ofWithMetric) (η z.ofWithMetric)
    (κ a z.ofWithMetric) ∂normVol D

/-- `|τ₀|⁻¹ π_K(f) = |τ₀|⁻¹ (∫ κ_a ∧ f / vol dμ)_a` (`π_K` of the reduced-operator assumption). -/
noncomputable def piK4 (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) :
    EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 fun a => |D.τ₀|⁻¹ * ∫ z, topRatio (D.φ z.ofWithMetric)
    (ContinuousAlternatingMap.wedge (atPoint (κ a) z.ofWithMetric) (atPoint (k := 4) f z.ofWithMetric))
    ∂normVol D

/-- `∫ u dμ`. -/
noncomputable def intU (u : D.M → ℝ) : ℝ := ∫ z, u z.ofWithMetric ∂normVol D

/-- `normVol D` has total mass `≤ 1`. -/
theorem normVol_univ_le : normVol D univ ≤ 1 := by
  unfold normVol
  simp only [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_le_one _

/-- `normVol D` is a finite measure. -/
instance normVol_finite : IsFiniteMeasure (normVol D) :=
  ⟨lt_of_le_of_lt (normVol_univ_le D) ENNReal.one_lt_top⟩


/-- Continuous functions on `M` are `normVol`-integrable. -/
theorem intU_integrable (u : D.M → ℝ) (hu : Continuous u) :
    Integrable (fun z : TauCeti.WithMetric (formMetric D) => u z.ofWithMetric) (normVol D) := by
  have : Continuous (fun z : TauCeti.WithMetric (formMetric D) => u z.ofWithMetric) :=
    hu.comp (TauCeti.WithMetric.homeomorph (formMetric D)).continuous
  exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Additivity of `∫ · dμ` on continuous functions. -/
theorem intU_add_of_continuous (u v : D.M → ℝ) (hu : Continuous u) (hv : Continuous v) :
    D.intU (u + v) = D.intU u + D.intU v := by
  unfold intU
  exact integral_add (intU_integrable D u hu) (intU_integrable D v hv)

/-- `weight · |u(x)| ≤ ‖u‖_{C^{1,α}_δ}` for a function `u`. -/
theorem intU_pointwise {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀) (δ : ℝ)
    (u : D.M → ℝ) (x : D.M) :
    ScaleAtlas.weight D δ 0 x * ENNReal.ofReal |u x| ≤
      A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) := by
  have h := A.weight_mul_enorm_le hc₀ 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) x 0 (mem_ball_self hc₀)
  have e : A.scaledReading (TauCeti.RoughForm.ofFunction 𝓘₇ u) x 0 =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E7 (Fin 0) (u x) := by
    ext v
    simp only [ScaleAtlas.scaledReading, chartReading, pow_zero, one_smul]
    rw [A.chart_zero x]
    rfl
  rw [e, ← ofReal_norm, ContinuousAlternatingMap.norm_constOfIsEmpty, Real.norm_eq_abs] at h
  exact h

/-- The bound of `∫ · dμ` by the weighted norm, for every function (no regularity needed). -/
theorem intU_bound_aux {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀) (δ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : D.M → ℝ,
      ENNReal.ofReal |D.intU u| ≤ C * A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) := by
  set c := min 1 ((D.gs / D.Lb) ^ (-δ)) with hc
  have hcpos : 0 < c := inv_w_pos D δ
  refine ⟨ENNReal.ofReal c⁻¹, ENNReal.ofReal_ne_top, fun u => ?_⟩
  set N := A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) with hN
  by_cases hNt : N = ⊤
  · rw [hNt, ENNReal.mul_top (by simpa using hcpos)]; exact le_top
  have hpt : ∀ x : D.M, |u x| ≤ c⁻¹ * N.toReal := by
    intro x
    have h := intU_pointwise D A hc₀ δ u x
    have hw : ENNReal.ofReal c ≤ ScaleAtlas.weight D δ 0 x := by
      unfold ScaleAtlas.weight
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_zero, mul_one]
      exact inv_w_ge D δ x
    have h2 : ENNReal.ofReal c * ENNReal.ofReal |u x| ≤ N := (mul_le_mul_left hw _).trans h
    rw [← ENNReal.ofReal_mul hcpos.le, ← ENNReal.ofReal_toReal hNt,
      ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at h2
    rw [inv_mul_eq_div, le_div_iff₀ hcpos]; linarith
  have hb : ‖D.intU u‖ ≤ c⁻¹ * N.toReal * (normVol D).real univ := by
    unfold intU
    exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun z => hpt _)
  have hr : (normVol D).real univ ≤ 1 := by
    rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using normVol_univ_le D)
  have hnn : 0 ≤ c⁻¹ * N.toReal := by positivity
  rw [Real.norm_eq_abs] at hb
  rw [← ENNReal.ofReal_toReal hNt, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hb.trans (by nlinarith))

/-- The integrand of `π_K` is `normVol`-integrable for `C⁰` arguments. -/
theorem sia_piK4_integrable (D : G2Datum) (κ' : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (hκ : TauCeti.IsSmoothForm 𝓘₇ 0 κ') (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4)
    (hf : TauCeti.IsSmoothForm 𝓘₇ 0 f) :
    Integrable (fun z : TauCeti.WithMetric (formMetric D) => siaI D κ' f z.ofWithMetric)
      (normVol D) := by
  have hc : Continuous (fun z : TauCeti.WithMetric (formMetric D) => siaI D κ' f z.ofWithMetric) :=
    (siaI_continuous D κ' hκ f hf).comp (TauCeti.WithMetric.homeomorph (formMetric D)).continuous
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `π_K` coordinate as an integral of `siaI`. -/
theorem piK4_apply (D : G2Datum) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (h : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (a : Fin 7) :
    (D.piK4 κ h) a = |D.τ₀|⁻¹ * ∫ z, siaI D (κ a) h z.ofWithMetric ∂normVol D := by
  simp only [piK4, PiLp.toLp_apply]
  rfl

/-- **Lemma (additivity of `π_K` on `C^{0,α}_{δ;1}`).** Proof plan: for `f` of finite
`C^{0,α}_{δ;1}` norm the readings are continuous (`continuousOn_chartReading`), so `f` is a
continuous section (local diffeomorphism `Φ_x` at `0`); `z ↦ topRatio φ(z) (κ_a(z) ∧ f(z))` is
frame independent (ratio of two top forms in the same coordinates), continuous on the compact `M`
(`exists_local_frame`), hence bounded and measurable; `normVol D` is finite (mass `≤ 1`), so the
integrand is integrable; then `wedge_add_right`, additivity of `topRatio` in the top form, and
`integral_add`. -/
theorem piK4_add' {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀) (hα : 0 < α)
    (δ : ℝ) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a))
    (f g : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) (hf : A.weightedNorm 0 δ 1 f ≠ ⊤)
    (hg : A.weightedNorm 0 δ 1 g ≠ ⊤) : D.piK4 κ (f + g) = D.piK4 κ f + D.piK4 κ g := by
  refine PiLp.ext fun a => ?_
  have hκ0 : TauCeti.IsSmoothForm 𝓘₇ 0 (κ a) := (hκ a).of_le (by simp)
  have hf0 := A.sia_isSmoothForm_zero hc₀ hα δ 1 f hf
  have hg0 := A.sia_isSmoothForm_zero hc₀ hα δ 1 g hg
  rw [PiLp.add_apply, piK4_apply, piK4_apply, piK4_apply, ← mul_add,
    ← integral_add (sia_piK4_integrable D (κ a) hκ0 f hf0) (sia_piK4_integrable D (κ a) hκ0 g hg0)]
  simp only [siaI_add]


/-- `topRatio w (κ' ∧ (a • t)) = a · topRatio w (κ' ∧ t)`. -/
theorem topRatio_wedge_smul (w κ' : Alt 3) (t : Alt 4) (a : ℝ) :
    topRatio w (ContinuousAlternatingMap.wedge κ' (a • t)) =
      a * topRatio w (ContinuousAlternatingMap.wedge κ' t) := by
  rw [ContinuousAlternatingMap.wedge_smul_right]
  unfold topRatio
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, mul_div_assoc]

/-- Homogeneity of `π_K`. -/
theorem piK4_smul' (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (a : ℝ)
    (f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4) : D.piK4 κ (a • f) = a • D.piK4 κ f := by
  refine PiLp.ext fun a' => ?_
  simp only [piK4, PiLp.smul_apply, smul_eq_mul]
  have e : ∀ z : TauCeti.WithMetric (formMetric D),
      topRatio (D.φ z.ofWithMetric) (ContinuousAlternatingMap.wedge (atPoint (κ a') z.ofWithMetric)
        (atPoint (k := 4) (a • f) z.ofWithMetric)) =
      a * topRatio (D.φ z.ofWithMetric) (ContinuousAlternatingMap.wedge (atPoint (κ a') z.ofWithMetric)
        (atPoint (k := 4) f z.ofWithMetric)) := fun z =>
    topRatio_wedge_smul _ _ _ a
  simp only [e, integral_const_mul]
  ring


/-- Real-valued bound for `π_K` by the weighted norm. -/
theorem piK4_bound_aux {c₀ C₀ : ℝ} {α : ℝ≥0} (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀)
    (δ : ℝ) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ f : TauCeti.RoughForm 𝓘₇ D.M ℝ 4, A.weightedNorm 0 δ 1 f ≠ ⊤ →
      ‖D.piK4 κ f‖ ≤ K * (A.weightedNorm 0 δ 1 f).toReal := by
  have hκ0 : ∀ a, TauCeti.IsSmoothForm 𝓘₇ 0 (κ a) := fun a => (hκ a).of_le (by simp)
  choose B hB0 hB using fun a => sia_formNorm_bdd D (κ a) (hκ0 a)
  set K1 : ℝ := max (C₀ ^ ((4 : ℝ) / 2) / (min 1 ((D.gs / D.Lb) ^ (-δ)) * D.gs)) 0 with hK1
  have hK1nn : 0 ≤ K1 := le_max_right _ _
  refine ⟨∑ a, |D.τ₀|⁻¹ * (35 * (B a * K1)), Finset.sum_nonneg fun a _ => by
    have := hB0 a; positivity, fun f hf => ?_⟩
  set N := (A.weightedNorm 0 δ 1 f).toReal with hN
  have hNnn : 0 ≤ N := ENNReal.toReal_nonneg
  have hpt : ∀ a z, |siaI D (κ a) f z| ≤ 35 * (B a * (K1 * N)) := by
    intro a z
    have h1 := sia_topRatio_wedge_le (D.positive z) (atPoint (κ a) z) (atPoint (k := 4) f z)
    have h2 := A.sia_formNorm_le hc₀ δ f hf z
    have h3 : formNorm (D.φ z) (atPoint (k := 4) f z) ≤ K1 * N :=
      h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hNnn)
    have h4 := hB a z
    have hf0 : 0 ≤ formNorm (D.φ z) (atPoint (k := 4) f z) := norm_nonneg _
    have hk0 : 0 ≤ formNorm (D.φ z) (atPoint (κ a) z) := norm_nonneg _
    refine h1.trans ?_
    have := mul_le_mul h4 h3 hf0 (hB0 a)
    nlinarith
  have hint : ∀ a, |(D.piK4 κ f) a| ≤ |D.τ₀|⁻¹ * (35 * (B a * (K1 * N))) := by
    intro a
    rw [piK4_apply, abs_mul, abs_of_nonneg (inv_nonneg.2 (abs_nonneg D.τ₀))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg D.τ₀))
    have hb := norm_integral_le_of_norm_le_const (μ := normVol D)
      (f := fun z : TauCeti.WithMetric (formMetric D) => siaI D (κ a) f z.ofWithMetric)
      (C := 35 * (B a * (K1 * N))) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]; exact hpt a _)
    have hr : (normVol D).real univ ≤ 1 := by
      rw [Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using normVol_univ_le D)
    have hm : 0 ≤ 35 * (B a * (K1 * N)) := by
      have := hB0 a; positivity
    rw [Real.norm_eq_abs] at hb
    nlinarith
  calc ‖D.piK4 κ f‖ ≤ ∑ a, |(D.piK4 κ f) a| := sia_norm_le_sum _
    _ ≤ ∑ a, |D.τ₀|⁻¹ * (35 * (B a * (K1 * N))) := Finset.sum_le_sum fun a _ => hint a
    _ = (∑ a, |D.τ₀|⁻¹ * (35 * (B a * K1))) * N := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring

/-- **Lemma (bound for `π_K`).** Proof plan: `|topRatio φ (κ_a ∧ f)| ≤ C |κ_a|_φ |f|_φ` pointwise
(frame `A` of `φ(z)`, `topRatio` = coefficient of `e¹²³⁴⁵⁶⁷` after `pullAlt A⁻¹`); `sup |κ_a|_φ < ∞`
(`κ_a` smooth, `M` compact, or `weightedSupNorm_le_weightedNorm` with G1);
`|f(z)|_φ ≤ C₀^2 ‖ρ(z)^{-4}Φ_z^*f(0)‖ ρ(z)^4 ≤ C w_δ(z) ρ(z)^{-1} ‖f‖_{C^{0,α}_{δ;1}}`
(`formNorm_le_chartReading`, `weight_mul_enorm_le`, `g_s ≤ ρ ≤ L_b`); mass of `normVol D` `≤ 1`;
`‖v‖ ≤ ∑_a |v_a|` on `EuclideanSpace`. -/
theorem piK4_bound' {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀)
    (δ : ℝ) (κ : Fin 7 → TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hκ : ∀ a, TauCeti.IsSmoothForm 𝓘₇ ∞ (κ a)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f, A.weightedNorm 0 δ 1 f ≠ ⊤ →
      ‖D.piK4 κ f‖ₑ ≤ C * A.weightedNorm 0 δ 1 f := by
  obtain ⟨K, hK0, hK⟩ := piK4_bound_aux D A hc₀ δ κ hκ
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun f hf => ?_⟩
  have h := hK f hf
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal h).trans ?_
  rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_toReal hf]

/-- **Lemma (additivity of `∫ · dμ` on `C¹` functions).** Proof: continuous functions on the
compact `M` (transported to `WithMetric`, same topology) are bounded and measurable, `normVol D`
is a finite measure (`(m⁻¹) • m` has mass `≤ 1`), so they are integrable; `integral_add`. -/
theorem intU_add' (u v : D.M → ℝ) (hu : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u)
    (hv : ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 v) : D.intU (u + v) = D.intU u + D.intU v :=
  intU_add_of_continuous D u v hu.continuous hv.continuous

/-- Homogeneity of `∫ · dμ`. -/
theorem intU_smul' (c : ℝ) (u : D.M → ℝ) : D.intU (c • u) = c * D.intU u := by
  unfold intU
  simp only [Pi.smul_apply, smul_eq_mul]
  exact integral_const_mul c _

/-- **Lemma (bound for `∫ · dμ`).** Proof plan: `|∫ u dμ| ≤ μ(M) sup|u| ≤ sup |u|`;
`|u(x)| = ‖ρ(x)^0 Φ_x^*u(0)‖ ≤ weight(x)⁻¹ ‖u‖_{C^{1,α}_δ}` (`weight_mul_enorm_le`, `k = 0`), and
`weight(x) = (ρ(x)/L_b)^{-δ} ≥ min((g_s/L_b)^{-δ}, 1) > 0`. -/
theorem intU_bound' {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α) (hc₀ : 0 < c₀) (δ : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u : D.M → ℝ, ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) 1 u →
      ENNReal.ofReal |D.intU u| ≤ C * A.weightedNorm 1 δ 0 (TauCeti.RoughForm.ofFunction 𝓘₇ u) := by
  obtain ⟨C, hC, h⟩ := intU_bound_aux D A hc₀ δ
  exact ⟨C, hC, fun u _ => h u⟩

end G2Datum

end Existence
end EinsteinSmallDiameter
