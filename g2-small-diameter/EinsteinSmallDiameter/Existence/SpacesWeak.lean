import EinsteinSmallDiameter.Existence.SpacesWeighted
import EinsteinSmallDiameter.Existence.WeakExtDeriv

/-!
# Continuity of readings and the weak exterior derivative on the space `Y`

* readings of a form with finite `C^{0,α}_{δ;m}` norm are continuous on the chart ball
  (`continuousOn_chartReading`), and convergence in that norm gives uniform convergence of the
  readings on the ball (`tendstoUniformlyOn_chartReading`);
* the weak relation `A.HasWeakExtDeriv f h` is linear in `(f, h)` for such forms, closed under
  convergence, and `h` is determined by `f`.

All proved.
-/

open Metric Set Filter MeasureTheory
open scoped NNReal ENNReal Manifold ContDiff Topology

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

section Euclid

variable {k : ℕ} {U : Set E7}

theorem dTestWedge_add (ψ : E7 → ℝ) (f g : E7 → Alt k) (x : E7) :
    dTestWedge ψ (f + g) x = dTestWedge ψ f x + dTestWedge ψ g x := by
  unfold dTestWedge
  have : (fderiv ℝ ψ x).smulRight ((f + g) x) =
      (fderiv ℝ ψ x).smulRight (f x) + (fderiv ℝ ψ x).smulRight (g x) := by
    ext v; simp [smul_add]
  rw [this]
  exact map_add (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ) _ _

theorem dTestWedge_smul (ψ : E7 → ℝ) (c : ℝ) (f : E7 → Alt k) (x : E7) :
    dTestWedge ψ (c • f) x = c • dTestWedge ψ f x := by
  unfold dTestWedge
  have : (fderiv ℝ ψ x).smulRight ((c • f) x) = c • (fderiv ℝ ψ x).smulRight (f x) := by
    ext v; simp [smul_comm c]
  rw [this]
  exact map_smul (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ) _ _

/-- `ψ • h` is integrable for a test `ψ` supported in `U` and `h` continuous on `U`. -/
theorem integrable_test_smul {ψ : E7 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ U) {h : E7 → Alt (k + 1)} (hh : ContinuousOn h U) :
    Integrable (fun x => ψ x • h x) :=
  integrable_of_continuousOn_of_zero hc hs (hψ.continuous.continuousOn.smul hh)
    (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])

/-- Additivity of the weak relation (continuous data). -/
theorem HasWeakExtDerivOn.add {f g : E7 → Alt k} {h₁ h₂ : E7 → Alt (k + 1)}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) (hh₁ : ContinuousOn h₁ U)
    (hh₂ : ContinuousOn h₂ U) (w₁ : HasWeakExtDerivOn U f h₁) (w₂ : HasWeakExtDerivOn U g h₂) :
    HasWeakExtDerivOn U (f + g) (h₁ + h₂) := by
  intro ψ hψ hc hs
  have e1 : (fun x => ψ x • (h₁ + h₂) x) = fun x => ψ x • h₁ x + ψ x • h₂ x := by
    funext x; simp [smul_add]
  have e2 : dTestWedge ψ (f + g) = fun x => dTestWedge ψ f x + dTestWedge ψ g x :=
    funext (dTestWedge_add ψ f g)
  rw [e1, e2, integral_add (integrable_test_smul hψ hc hs hh₁) (integrable_test_smul hψ hc hs hh₂),
    integral_add (integrable_dTestWedge hψ hc hs hf) (integrable_dTestWedge hψ hc hs hg),
    w₁ ψ hψ hc hs, w₂ ψ hψ hc hs, neg_add]

/-- Homogeneity of the weak relation. -/
theorem HasWeakExtDerivOn.smul {f : E7 → Alt k} {h : E7 → Alt (k + 1)} (c : ℝ)
    (w : HasWeakExtDerivOn U f h) : HasWeakExtDerivOn U (c • f) (c • h) := by
  intro ψ hψ hc hs
  have e1 : (fun x => ψ x • (c • h) x) = fun x => c • (ψ x • h x) := by
    funext x; simp [smul_comm c]
  have e2 : dTestWedge ψ (c • f) = fun x => c • dTestWedge ψ f x :=
    funext (dTestWedge_smul ψ c f)
  rw [e1, e2, integral_smul, integral_smul, w ψ hψ hc hs, smul_neg]

end Euclid

/-- Two forms agreeing after composition with an invertible map agree. -/
theorem alt_eq_of_comp_eq {k : ℕ} (η η' : Alt k) (B : E7 ≃L[ℝ] E7)
    (h : η.compContinuousLinearMap (B : E7 →L[ℝ] E7) = η'.compContinuousLinearMap (B : E7 →L[ℝ] E7)) :
    η = η' := by
  ext v
  have := congrArg (fun η : Alt k => η (fun i => B.symm (v i))) h
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearEquiv.coe_coe,
    Function.comp_def, ContinuousLinearEquiv.apply_symm_apply] at this
  exact this

namespace ScaleAtlas

variable {D : G2Datum} {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)

/-- A finite weighted norm bounds each chart term. -/
theorem holderENormOn_ne_top {k : ℕ} (j : ℕ) (δ m : ℝ) (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (hu : A.weightedNorm j δ m u ≠ ⊤) (x : D.M) :
    holderENormOn j α (ball 0 c₀) (A.scaledReading u x) ≠ ⊤ := by
  have h : weight D δ m x * holderENormOn j α (ball 0 c₀) (A.scaledReading u x) ≤
      A.weightedNorm j δ m u := by
    rw [weightedNorm_eq]; exact le_iSup (fun x => weight D δ m x *
      holderENormOn j α (ball 0 c₀) (A.scaledReading u x)) x
  intro htop
  rw [htop, ENNReal.mul_top (weight_pos δ m x).ne'] at h
  exact hu (top_le_iff.1 h)

/-- The chart reading is `ρ(x)^k` times the scaled reading. -/
theorem chartReading_eq_smul {k : ℕ} (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (x : D.M) :
    chartReading (A.chart x) u = (D.ρ x) ^ k • A.scaledReading u x := by
  funext p
  simp only [scaledReading, Pi.smul_apply, smul_smul, ← mul_pow,
    mul_inv_cancel₀ (D.ρ_pos x).ne', one_pow, one_smul]

/-- **Readings of a form of finite `C^{0,α}` weighted norm are continuous on the ball.** -/
theorem continuousOn_scaledReading (hα : 0 < α) {k : ℕ} (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu : A.weightedNorm 0 δ m u ≠ ⊤) (x : D.M) :
    ContinuousOn (A.scaledReading u x) (ball 0 c₀) := by
  have h1 := A.holderENormOn_ne_top 0 δ m u hu x
  rw [holderENormOn_zero_eq] at h1
  have h2 : eHolderNorm α ((ball (0 : E7) c₀).domRestrict (A.scaledReading u x)) ≠ ⊤ :=
    fun h => h1 (by rw [h]; simp)
  obtain ⟨C, hC⟩ := (eHolderNorm_ne_top.1 h2)
  rw [continuousOn_iff_continuous_restrict]
  exact hC.continuous hα

/-- Chart readings of a form of finite `C^{0,α}` weighted norm are continuous on the ball. -/
theorem continuousOn_chartReading (hα : 0 < α) {k : ℕ} (δ m : ℝ)
    (u : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hu : A.weightedNorm 0 δ m u ≠ ⊤) (x : D.M) :
    ContinuousOn (chartReading (A.chart x) u) (ball 0 c₀) := by
  rw [A.chartReading_eq_smul]
  exact (A.continuousOn_scaledReading hα δ m u hu x).const_smul _

/-- **Uniform convergence of readings from convergence in a weighted norm.** -/
theorem tendstoUniformlyOn_chartReading (hc₀ : 0 < c₀) {k : ℕ} (j : ℕ) (δ m : ℝ)
    (u : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k) (l : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (ht : Tendsto (fun n => A.weightedNorm j δ m (l - u n)) atTop (𝓝 0)) (x : D.M) :
    TendstoUniformlyOn (fun n => chartReading (A.chart x) (u n)) (chartReading (A.chart x) l)
      atTop (ball 0 c₀) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hρk : 0 < D.ρ x ^ k := pow_pos (D.ρ_pos x) k
  set e : ℝ≥0∞ := weight D δ m x * ENNReal.ofReal (ε / (2 * D.ρ x ^ k)) with he
  have hepos : 0 < e := ENNReal.mul_pos (weight_pos δ m x).ne'
    (ENNReal.ofReal_pos.2 (by positivity)).ne'
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 ht) e hepos] with n hn p hp
  have h1 := A.weight_mul_enorm_le hc₀ j δ m (l - u n) x p hp
  have h2 : ‖A.scaledReading (l - u n) x p‖ₑ ≤ ENNReal.ofReal (ε / (2 * D.ρ x ^ k)) :=
    (ENNReal.mul_le_mul_iff_right (weight_pos δ m x).ne' (weight_ne_top δ m x)).1 (h1.trans hn)
  rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [dist_eq_norm, ← chartReading_sub, A.chartReading_eq_smul, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg hρk.le]
  calc D.ρ x ^ k * ‖A.scaledReading (l - u n) x p‖ ≤ D.ρ x ^ k * (ε / (2 * D.ρ x ^ k)) := by
        gcongr
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

/-- Two forms with the same reading at the centre of the chart at `x` agree at `x`. -/
theorem eq_at_of_chartReading_zero (hc₀ : 0 < c₀) {k : ℕ} (u v : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (x : D.M) (h : chartReading (A.chart x) u 0 = chartReading (A.chart x) v 0) : u x = v x := by
  obtain ⟨B, hB⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
  unfold chartReading at h
  rw [A.chart_zero x, ← hB] at h
  exact alt_eq_of_comp_eq _ _ B h

/-- **Additivity of the weak relation on forms of finite `C^{0,α}` weighted norm.** -/
theorem hasWeakExtDeriv_add (hα : 0 < α) {k : ℕ} (δ m : ℝ)
    {f g : TauCeti.RoughForm 𝓘₇ D.M ℝ k} {h₁ h₂ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)}
    (hf : A.weightedNorm 0 δ m f ≠ ⊤) (hg : A.weightedNorm 0 δ m g ≠ ⊤)
    (hh₁ : A.weightedNorm 0 δ m h₁ ≠ ⊤) (hh₂ : A.weightedNorm 0 δ m h₂ ≠ ⊤)
    (w₁ : A.HasWeakExtDeriv f h₁) (w₂ : A.HasWeakExtDeriv g h₂) :
    A.HasWeakExtDeriv (f + g) (h₁ + h₂) := by
  intro x
  have e1 : chartReading (A.chart x) (f + g) = chartReading (A.chart x) f + chartReading (A.chart x) g :=
    funext (chartReading_add _ f g)
  have e2 : chartReading (A.chart x) (h₁ + h₂) =
      chartReading (A.chart x) h₁ + chartReading (A.chart x) h₂ := funext (chartReading_add _ h₁ h₂)
  rw [e1, e2]
  exact HasWeakExtDerivOn.add (A.continuousOn_chartReading hα δ m f hf x)
    (A.continuousOn_chartReading hα δ m g hg x) (A.continuousOn_chartReading hα δ m h₁ hh₁ x)
    (A.continuousOn_chartReading hα δ m h₂ hh₂ x) (w₁ x) (w₂ x)

/-- Homogeneity of the weak relation. -/
theorem hasWeakExtDeriv_smul {k : ℕ} (c : ℝ) {f : TauCeti.RoughForm 𝓘₇ D.M ℝ k}
    {h : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)} (w : A.HasWeakExtDeriv f h) :
    A.HasWeakExtDeriv (c • f) (c • h) := by
  intro x
  have e1 : chartReading (A.chart x) (c • f) = c • chartReading (A.chart x) f :=
    funext (chartReading_smul _ c f)
  have e2 : chartReading (A.chart x) (c • h) = c • chartReading (A.chart x) h :=
    funext (chartReading_smul _ c h)
  rw [e1, e2]
  exact (w x).smul c

/-- **Uniqueness of the weak derivative** (for derivatives of finite `C^{0,α}` weighted norm). -/
theorem hasWeakExtDeriv_unique (hc₀ : 0 < c₀) (hα : 0 < α) {k : ℕ} (δ m : ℝ)
    {f : TauCeti.RoughForm 𝓘₇ D.M ℝ k} {h₁ h₂ : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1)}
    (hh₁ : A.weightedNorm 0 δ m h₁ ≠ ⊤) (hh₂ : A.weightedNorm 0 δ m h₂ ≠ ⊤)
    (w₁ : A.HasWeakExtDeriv f h₁) (w₂ : A.HasWeakExtDeriv f h₂) : h₁ = h₂ := by
  funext x
  apply A.eq_at_of_chartReading_zero hc₀
  exact HasWeakExtDerivOn.eqOn isOpen_ball (A.continuousOn_chartReading hα δ m h₁ hh₁ x)
    (A.continuousOn_chartReading hα δ m h₂ hh₂ x) (w₁ x) (w₂ x) (mem_ball_self hc₀)

/-- **Closedness of the weak relation** under convergence in `C^{0,α}` weighted norms. -/
theorem hasWeakExtDeriv_of_tendsto (hc₀ : 0 < c₀) (hα : 0 < α) {k : ℕ} (δ m : ℝ)
    (f : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ k) (h : ℕ → TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (fl : TauCeti.RoughForm 𝓘₇ D.M ℝ k) (hl : TauCeti.RoughForm 𝓘₇ D.M ℝ (k + 1))
    (hf : ∀ n, A.weightedNorm 0 δ m (f n) ≠ ⊤) (hh : ∀ n, A.weightedNorm 0 δ m (h n) ≠ ⊤)
    (w : ∀ n, A.HasWeakExtDeriv (f n) (h n))
    (tf : Tendsto (fun n => A.weightedNorm 0 δ m (fl - f n)) atTop (𝓝 0))
    (th : Tendsto (fun n => A.weightedNorm 0 δ m (hl - h n)) atTop (𝓝 0)) :
    A.HasWeakExtDeriv fl hl := by
  intro x
  exact HasWeakExtDerivOn.of_tendstoLocallyUniformlyOn isOpen_ball
    (fun n => A.continuousOn_chartReading hα δ m (f n) (hf n) x)
    (fun n => A.continuousOn_chartReading hα δ m (h n) (hh n) x) (fun n => w n x)
    (A.tendstoUniformlyOn_chartReading hc₀ 0 δ m f fl tf x).tendstoLocallyUniformlyOn
    (A.tendstoUniformlyOn_chartReading hc₀ 0 δ m h hl th x).tendstoLocallyUniformlyOn

end ScaleAtlas

end Existence
end EinsteinSmallDiameter
