import EinsteinSmallDiameter.Existence.Data
import EinsteinSmallDiameter.Existence.E7Measure
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Weak exterior derivative, chart-locally

The target space `Y` contains 4-forms `f ∈ C^{0,α}` whose exterior derivative
`df ∈ C^{0,α}` exists only *weakly*. We never use distributions on `M`: weak `d` is defined on
open sets of `ℝ⁷ = E7` for chart readings, through the identity
`∫ ψ · df = -∫ dψ ∧ f` for scalar test functions `ψ` (which follows from `∫ d(ψ f) = 0`).
Here `dψ ∧ f` is written `alternatizeUncurryFin ((Dψ)(·) • f)`, the same operation Mathlib
uses in `extDeriv` (so classical and weak derivative agree with Mathlib's normalisation).

Lemmas: `hasWeakExtDerivOn_extDeriv`, `HasWeakExtDerivOn.eqOn`,
`HasWeakExtDerivOn.of_tendstoLocallyUniformlyOn`, `HasWeakExtDerivOn.weak_zero`, and
`HasWeakExtDerivOn.mono`.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology Manifold

namespace EinsteinSmallDiameter
namespace Existence

/-- The test-function term `dψ ∧ f` at `x`: `alternatizeUncurryFin (Dψ(x) ⊗ f(x))`. -/
noncomputable def dTestWedge {k : ℕ} (ψ : E7 → ℝ) (f : E7 → Alt k) (x : E7) : Alt (k + 1) :=
  ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight (f x))

/-- `h` is a weak exterior derivative of `f` on `U`: for every smooth `ψ : ℝ⁷ → ℝ` with compact
support in `U`, `∫ ψ h = -∫ dψ ∧ f` (Lebesgue measure, Bochner integrals in `Λ^{k+1}`). -/
def HasWeakExtDerivOn {k : ℕ} (U : Set E7) (f : E7 → Alt k) (h : E7 → Alt (k + 1)) : Prop :=
  ∀ ψ : E7 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    ∫ x, ψ x • h x = -∫ x, dTestWedge ψ f x

/-- Restriction to a smaller set. -/
theorem HasWeakExtDerivOn.mono {k : ℕ} {U V : Set E7} {f : E7 → Alt k} {h : E7 → Alt (k + 1)}
    (hf : HasWeakExtDerivOn U f h) (hVU : V ⊆ U) : HasWeakExtDerivOn V f h :=
  fun ψ hψ hc hs => hf ψ hψ hc (hs.trans hVU)

/-- A function continuous on `U`, vanishing outside a compact `K ⊆ U`, is integrable. -/
theorem integrable_of_continuousOn_of_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U K : Set E7} (hK : IsCompact K) (hKU : K ⊆ U) {F : E7 → V} (hF : ContinuousOn F U)
    (hz : ∀ x ∉ K, F x = 0) : Integrable F := by
  have h1 : IntegrableOn F K := (hF.mono hKU).integrableOn_compact hK
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx => by by_contra h; exact hx (hz x h))).1 h1

/-- `∫ Dg(x) v dx = 0` for `g` of class `C¹` with compact support. -/
theorem integral_fderiv_apply_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E7 → G} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (v : E7) :
    ∫ x, fderiv ℝ g x v = 0 := by
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcs : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E7 →L[ℝ] G => L v) (by simp)
  have h1 := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : E7 => (1:ℝ)) (g := g) (v := v) (by simp)
    (by simpa using hd.integrable_of_hasCompactSupport hcs)
    (by simpa using (hg.continuous.integrable_of_hasCompactSupport hc))
    (fun x _ => differentiableAt_const _) (fun x _ => hg.differentiable one_ne_zero x)
  simpa using h1

/-- `∫ extDeriv g = 0` for `g` of class `C¹` with compact support. -/
theorem integral_extDeriv_eq_zero {k : ℕ} {g : E7 → Alt k} (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) : ∫ x, extDeriv g x = 0 := by
  have hint : Integrable (fun x => fderiv ℝ g x) :=
    (hg.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hc.fderiv (𝕜 := ℝ))
  have h0 : ∫ x, fderiv ℝ g x = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [ContinuousLinearMap.integral_apply hint]
    simpa using integral_fderiv_apply_eq_zero hg hc v
  have := ContinuousLinearMap.integral_comp_comm (E := E7 →L[ℝ] Alt k) (Fₗ := Alt (k+1)) (𝕜 := ℝ) (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ) hint
  have e : ∫ x, extDeriv g x = ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ (∫ x, fderiv ℝ g x) := this
  rw [e, h0]; exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ)

/-- **Lemma (classical ⇒ weak).** If `f` is `C¹` on the open set `U`, then Mathlib's `extDeriv f`
is a weak exterior derivative of `f` on `U`.
Proof: for a test `ψ`, `ψ • f` is `C¹` with compact support (extend by `0` outside `U`: on
`tsupport ψ` it equals the `C¹` function, elsewhere it is locally `0`); `fderiv_smul` gives
`extDeriv (ψ • f) = ψ • extDeriv f + dTestWedge ψ f` (linearity of `alternatizeUncurryFin`);
and `∫ extDeriv g = 0` for compactly supported `C¹` `g` because each value is a finite sum of
partial derivatives (`extDeriv_apply`/`alternatizeUncurryFin_apply`) and
`integral_fderiv_eq_zero`-type lemmas (`MeasureTheory.integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable`,
or the one-variable `integral_eq_zero_of_hasDerivAt_of_integrable` with Fubini). -/
theorem hasWeakExtDerivOn_extDeriv {k : ℕ} {U : Set E7} (hU : IsOpen U) {f : E7 → Alt k}
    (hf : ContDiffOn ℝ 1 f U) : HasWeakExtDerivOn U f (extDeriv f) := by
  intro ψ hψ hc hs
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  set g : E7 → Alt k := fun x => ψ x • f x with hgdef
  have hloc : ∀ x, x ∉ tsupport ψ → ψ =ᶠ[𝓝 x] 0 := fun x hx =>
    notMem_tsupport_iff_eventuallyEq.1 hx
  have hg : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]; intro x
    by_cases hx : x ∈ tsupport ψ
    · exact hψ1.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds (hs hx)))
    · have : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hloc x hx] with y hy
        simp [hgdef, hy]
      exact contDiffAt_const.congr_of_eventuallyEq this
  have hgc : HasCompactSupport g := hc.smul_right (f' := f)
  have hid : ∀ x, extDeriv g x = ψ x • extDeriv f x + dTestWedge ψ f x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hfd : DifferentiableAt ℝ f x := (hf.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt one_ne_zero
      have : fderiv ℝ g x = ψ x • fderiv ℝ f x + (fderiv ℝ ψ x).smulRight (f x) :=
        fderiv_smul (hψ1.differentiable one_ne_zero x) hfd
      simp only [extDeriv, this, dTestWedge, ContinuousAlternatingMap.alternatizeUncurryFin_add,
        ContinuousAlternatingMap.alternatizeUncurryFin_smul]
    · have h1 : g =ᶠ[𝓝 x] 0 := by
        filter_upwards [hloc x hx] with y hy
        simp [hgdef, hy]
      have h2 := hloc x hx
      have h3 : fderiv ℝ g x = 0 := by rw [h1.fderiv_eq]; simp
      have h4 : fderiv ℝ ψ x = 0 := by rw [h2.fderiv_eq]; simp
      have h5 : ψ x = 0 := image_eq_zero_of_notMem_tsupport hx
      have z : ContinuousAlternatingMap.alternatizeUncurryFin
          (0 : E7 →L[ℝ] E7 [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
        map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ)
      simp only [extDeriv, h3, dTestWedge, h4, h5, z]
      simp [z]
  have hcont : ContinuousOn (fun x => ψ x • extDeriv f x) U := by
    refine hψ1.continuous.continuousOn.smul ?_
    have : ContinuousOn (fun x => (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ)
        (fderiv ℝ f x)) U :=
      (ContinuousLinearMap.continuous _).comp_continuousOn (hf.continuousOn_fderiv_of_isOpen hU le_rfl)
    exact this
  have hA : Integrable (fun x => ψ x • extDeriv f x) :=
    integrable_of_continuousOn_of_zero hc hs hcont (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
  have hD : Integrable (extDeriv g) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (ContinuousLinearMap.continuous _).comp (hg.continuous_fderiv one_ne_zero)
    · exact (hgc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E7 →L[ℝ] Alt k =>
        ContinuousAlternatingMap.alternatizeUncurryFin L) (map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ))
  have hB : Integrable (dTestWedge ψ f) := by
    have := hD.sub hA
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [hid x]
  have := integral_extDeriv_eq_zero hg hgc
  simp only [hid] at this
  rw [integral_add hA hB] at this
  exact eq_neg_of_add_eq_zero_left this

/-- **Lemma (uniqueness).** Two weak exterior derivatives of the same `f` that are continuous on
the open set `U` agree on `U`. Proof: the difference `g` satisfies `∫ ψ • g = 0` for all tests;
`ae_eq_zero_of_integral_contDiff_smul_eq_zero` (Mathlib, `Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean`)
on the open set `U` (as a manifold, or via `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`),
then continuity upgrades a.e. to everywhere. -/
theorem HasWeakExtDerivOn.eqOn {k : ℕ} {U : Set E7} (hU : IsOpen U) {f : E7 → Alt k}
    {h₁ h₂ : E7 → Alt (k + 1)} (h₁c : ContinuousOn h₁ U) (h₂c : ContinuousOn h₂ U)
    (hw₁ : HasWeakExtDerivOn U f h₁) (hw₂ : HasWeakExtDerivOn U f h₂) : EqOn h₁ h₂ U := by
  have hI : ∀ ψ : E7 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x, ψ x • (h₁ x - h₂ x) = 0 := by
    intro ψ hψ hc hs
    have i1 : Integrable (fun x => ψ x • h₁ x) :=
      integrable_of_continuousOn_of_zero hc hs (hψ.continuous.continuousOn.smul h₁c)
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    have i2 : Integrable (fun x => ψ x • h₂ x) :=
      integrable_of_continuousOn_of_zero hc hs (hψ.continuous.continuousOn.smul h₂c)
        (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
    simp_rw [smul_sub]
    rw [integral_sub i1 i2, hw₁ ψ hψ hc hs, hw₂ ψ hψ hc hs]; simp
  have hloc : LocallyIntegrableOn (fun x => h₁ x - h₂ x) U :=
    (h₁c.sub h₂c).locallyIntegrableOn hU.measurableSet
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc hI
  have : h₁ =ᵐ[volume.restrict U] h₂ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
    filter_upwards [hae] with x hx hxU using sub_eq_zero.1 (hx hxU)
  exact Measure.eqOn_open_of_ae_eq this hU h₁c h₂c

/-- Uniform convergence on a compact set of integrands supported there gives convergence of
the integrals. -/
theorem tendsto_integral_of_tendstoUniformlyOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {K : Set E7} (hK : IsCompact K) {F : ℕ → E7 → V} {F0 : E7 → V}
    (hF : ∀ n, Integrable (F n)) (hF0 : Integrable F0) (hz : ∀ n, ∀ x ∉ K, F n x = 0)
    (hz0 : ∀ x ∉ K, F0 x = 0) (hu : TendstoUniformlyOn F F0 atTop K) :
    Tendsto (fun n => ∫ x, F n x) atTop (nhds (∫ x, F0 x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set m := (volume K).toReal with hm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hδ : 0 < ε / (m + 1) := by positivity
  have := (Metric.tendstoUniformlyOn_iff.1 hu) _ hδ
  filter_upwards [this] with n hn
  rw [dist_eq_norm, ← integral_sub (hF n) hF0]
  have hKm : MeasurableSet K := hK.measurableSet
  have hint : Integrable (K.indicator (fun _ => ε / (m + 1))) :=
    (integrable_indicator_iff hKm).2 (integrableOn_const hK.measure_lt_top.ne)
  calc ‖∫ x, (F n x - F0 x)‖ ≤ ∫ x, K.indicator (fun _ => ε / (m + 1)) x := by
        refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ K
        · simp only [indicator_of_mem hx]
          rw [← dist_eq_norm, dist_comm]; exact (hn x hx).le
        · simp [hz n x hx, hz0 x hx, indicator_of_notMem hx]
    _ = m * (ε / (m + 1)) := by
        rw [integral_indicator_const _ hKm]; simp [hm, Measure.real]
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- Uniform convergence transfers along a map that is `A`-Lipschitz pointwise. -/
theorem tendstoUniformlyOn_of_le_mul {α β γ : Type*} [PseudoMetricSpace β] [PseudoMetricSpace γ]
    {K : Set α} {a : ℕ → α → β} {a0 : α → β} {b : ℕ → α → γ} {b0 : α → γ} {A : ℝ} (hA : 0 ≤ A)
    (h : TendstoUniformlyOn a a0 atTop K)
    (hb : ∀ n, ∀ x ∈ K, dist (b0 x) (b n x) ≤ A * dist (a0 x) (a n x)) :
    TendstoUniformlyOn b b0 atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  filter_upwards [h (ε / (A + 1)) (by positivity)] with n hn x hx
  calc dist (b0 x) (b n x) ≤ A * dist (a0 x) (a n x) := hb n x hx
    _ ≤ A * (ε / (A + 1)) := by gcongr; exact (hn x hx).le
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith

/-- `dTestWedge ψ f` vanishes outside `tsupport ψ`. -/
theorem dTestWedge_eq_zero_of_notMem {k : ℕ} {ψ : E7 → ℝ} (f : E7 → Alt k)
    {x : E7} (hx : x ∉ tsupport ψ) : dTestWedge ψ f x = 0 := by
  have h4 : fderiv ℝ ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (tsupport_fderiv_subset ℝ h))
  have z : ContinuousAlternatingMap.alternatizeUncurryFin
      (0 : E7 →L[ℝ] E7 [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
    map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ)
  simp only [dTestWedge, h4]
  convert z
  ext v; simp

/-- `x ↦ (c x) ⊗ (f x)` is continuous on `U` if `c` and `f` are. -/
theorem continuousOn_smulRight {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E7}
    {c : E7 → StrongDual ℝ E7} {f : E7 → F} (hc : ContinuousOn c U) (hf : ContinuousOn f U) :
    ContinuousOn (fun x => (c x).smulRight (f x)) U :=
  (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E7) (F := F)).continuous.comp_continuousOn
    (hc.prodMk hf)

/-- `dTestWedge ψ f` is continuous on `U` if `f` is (`ψ` smooth). -/
theorem continuousOn_dTestWedge {k : ℕ} {U : Set E7} {ψ : E7 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {f : E7 → Alt k} (hf : ContinuousOn f U) : ContinuousOn (dTestWedge ψ f) U := by
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hd : Continuous (fderiv ℝ ψ) := hψ1.continuous_fderiv one_ne_zero
  have h1 : ContinuousOn (fun x => (fderiv ℝ ψ x).smulRight (f x)) U :=
    continuousOn_smulRight hd.continuousOn hf
  exact (ContinuousLinearMap.continuous (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ)).comp_continuousOn h1

/-- `dTestWedge ψ f` is integrable for a test function `ψ` supported in `U` and `f` continuous on `U`. -/
theorem integrable_dTestWedge {k : ℕ} {U : Set E7} {ψ : E7 → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) {f : E7 → Alt k} (hf : ContinuousOn f U) :
    Integrable (dTestWedge ψ f) :=
  integrable_of_continuousOn_of_zero hc hs (continuousOn_dTestWedge hψ hf)
    (fun _ hx => dTestWedge_eq_zero_of_notMem f hx)

/-- Pointwise Lipschitz bound of `f ↦ dTestWedge ψ f x`. -/
theorem dist_dTestWedge_le {k : ℕ} (ψ : E7 → ℝ) (f g : E7 → Alt k) (x : E7) :
    dist (dTestWedge ψ f x) (dTestWedge ψ g x) ≤ (k + 1) * ‖fderiv ℝ ψ x‖ * dist (f x) (g x) := by
  have e : dTestWedge ψ f x - dTestWedge ψ g x =
      ContinuousAlternatingMap.alternatizeUncurryFin ((fderiv ℝ ψ x).smulRight (f x - g x)) := by
    have : (fderiv ℝ ψ x).smulRight (f x - g x) =
        (fderiv ℝ ψ x).smulRight (f x) - (fderiv ℝ ψ x).smulRight (g x) := by
      ext v; simp [smul_sub]
    rw [this]
    exact (map_sub (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ E7 ℝ) _ _).symm
  rw [dist_eq_norm, e, dist_eq_norm]
  calc _ ≤ (k + 1) * ‖(fderiv ℝ ψ x).smulRight (f x - g x)‖ :=
        ContinuousAlternatingMap.norm_alternatizeUncurryFin_le _
    _ = _ := by rw [ContinuousLinearMap.norm_smulRight_apply]; ring

/-- **Lemma (closed graph; "`Y` is Banach").** If `f n → f` and `h n → h` locally
uniformly on the open set `U`, all continuous on `U`, and `h n` is a weak exterior derivative of
`f n`, then `h` is one of `f`. Proof: for a test `ψ`, the integrands are supported in the compact
`tsupport ψ ⊆ U`, where the convergence is uniform; pass to the limit with
`tendsto_integral_of_dominated_convergence` (bound `‖ψ‖_∞ (sup ‖h‖ + 1)` on `tsupport ψ`) or
directly with `norm_integral_le_of_norm_le_const`. -/
theorem HasWeakExtDerivOn.of_tendstoLocallyUniformlyOn {k : ℕ} {U : Set E7} (hU : IsOpen U)
    {fn : ℕ → E7 → Alt k} {hn : ℕ → E7 → Alt (k + 1)} {f : E7 → Alt k} {h : E7 → Alt (k + 1)}
    (hfc : ∀ n, ContinuousOn (fn n) U) (hhc : ∀ n, ContinuousOn (hn n) U)
    (hw : ∀ n, HasWeakExtDerivOn U (fn n) (hn n))
    (hf : TendstoLocallyUniformlyOn fn f atTop U) (hh : TendstoLocallyUniformlyOn hn h atTop U) :
    HasWeakExtDerivOn U f h := by
  intro ψ hψ hc hs
  have hfc' : ContinuousOn f U := hf.continuousOn (Eventually.of_forall hfc).frequently
  have hhc' : ContinuousOn h U := hh.continuousOn (Eventually.of_forall hhc).frequently
  have huf := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hf _ hs hc
  have huh := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hh _ hs hc
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by exact_mod_cast le_top)
  have hd : Continuous (fderiv ℝ ψ) := hψ1.continuous_fderiv one_ne_zero
  obtain ⟨C, hC⟩ := hψ.continuous.bounded_above_of_compact_support hc
  obtain ⟨C', hC'⟩ := hd.bounded_above_of_compact_support (hc.fderiv (𝕜 := ℝ))
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hC0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have hz : ∀ (G : E7 → Alt (k + 1)), ∀ x ∉ tsupport ψ, ψ x • G x = 0 := fun G x hx => by
    simp [image_eq_zero_of_notMem_tsupport hx]
  have hI : ∀ (G : E7 → Alt (k + 1)), ContinuousOn G U → Integrable (fun x => ψ x • G x) :=
    fun G hG => integrable_of_continuousOn_of_zero hc hs
      (hψ.continuous.continuousOn.smul hG) (hz G)
  have T1 : Tendsto (fun n => ∫ x, ψ x • hn n x) atTop (nhds (∫ x, ψ x • h x)) := by
    refine tendsto_integral_of_tendstoUniformlyOn hc (F := fun n x => ψ x • hn n x)
      (fun n => hI _ (hhc n)) (hI _ hhc') (fun n => hz _) (hz _) ?_
    refine tendstoUniformlyOn_of_le_mul hC0 huh (fun n x _ => ?_)
    have e : ψ x • h x - ψ x • hn n x = ψ x • (h x - hn n x) := (smul_sub _ _ _).symm
    rw [dist_eq_norm, dist_eq_norm, e, norm_smul]
    gcongr; exact hC x
  have T2 : Tendsto (fun n => ∫ x, dTestWedge ψ (fn n) x) atTop
      (nhds (∫ x, dTestWedge ψ f x)) := by
    refine tendsto_integral_of_tendstoUniformlyOn hc
      (fun n => integrable_dTestWedge hψ hc hs (hfc n)) (integrable_dTestWedge hψ hc hs hfc')
      (fun n x hx => dTestWedge_eq_zero_of_notMem _ hx) (fun x hx => dTestWedge_eq_zero_of_notMem _ hx) ?_
    refine tendstoUniformlyOn_of_le_mul (A := (k + 1) * C') (by positivity) huf (fun n x _ => ?_)
    refine (dist_dTestWedge_le ψ f (fn n) x).trans ?_
    gcongr
    exact hC' x
  have T3 := T2.neg
  have e : (fun n => ∫ x, ψ x • hn n x) = fun n => -∫ x, dTestWedge ψ (fn n) x :=
    funext fun n => hw n ψ hψ hc hs
  rw [e] at T1
  exact tendsto_nhds_unique T1 T3

/-- `y ↦ (c ↦ c ⊗ y)` as a continuous linear map `StrongDual ℝ E7 →L (E7 →L F)`. -/
noncomputable def smulRightCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : F) :
    StrongDual ℝ E7 →L[ℝ] (E7 →L[ℝ] F) :=
  (StrongDual.smulRightL ℝ E7 F).flip y

theorem smulRightCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (y : F)
    (c : StrongDual ℝ E7) : smulRightCLM y c = c.smulRight y := rfl

/-- The derivative of the test function `x ↦ Dψ(x) v` is `w ↦ D²ψ(x) w v`. -/
theorem fderiv_fderiv_apply_eq {ψ : E7 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (v x : E7) :
    fderiv ℝ (fun y => fderiv ℝ ψ y v) x = (fderiv ℝ (fderiv ℝ ψ) x).flip v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ ψ) x :=
    ((hψ.fderiv_right (m := ∞) (by exact_mod_cast le_top)).differentiable
      (by simp)) x
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- Key cancellation: `d d = 0` at the level of second derivatives of the test function. -/
theorem sum_dTestWedge_fderiv_eq_zero {k : ℕ} {ψ : E7 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (f : E7 → Alt k)
    (x : E7) (w : Fin (k + 2) → E7) :
    ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) •
      (dTestWedge (fun y => fderiv ℝ ψ y (w i)) f x) (Fin.removeNth i w) = 0 := by
  set S := fderiv ℝ (fderiv ℝ ψ) x with hS
  have hsymm : ∀ u v, S u v = S v u :=
    (hψ.contDiffAt.isSymmSndFDerivAt (by simp)) 
  let B : E7 →L[ℝ] E7 →L[ℝ] Alt k := (smulRightCLM (f x)).comp S
  have hB : ∀ u v, B u v = (S u v) • f x := fun u v => by
    simp [B, smulRightCLM_apply]
  have hsB : ∀ u v, B u v = B v u := fun u v => by rw [hB, hB, hsymm]
  have key := congrArg (fun F => F w)
    (ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric
      (𝕜 := ℝ) (E := E7) (F := ℝ) (n := k) (f := B) hsB)
  simp only [ContinuousAlternatingMap.alternatizeUncurryFin_apply] at key
  have e : ∀ i, dTestWedge (fun y => fderiv ℝ ψ y (w i)) f x =
      ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E7 ℝ (B (w i)) := by
    intro i
    have h1 : (fderiv ℝ (fderiv ℝ ψ) x).flip (w i) = S (w i) :=
      ContinuousLinearMap.ext fun u => hsymm _ _
    unfold dTestWedge
    rw [fderiv_fderiv_apply_eq hψ, h1]
    rfl
  simp only [e]
  simpa using key

/-- Evaluation commutes with the Bochner integral of alternating-form-valued functions. -/
theorem integral_alt_apply {m : ℕ} {G : E7 → Alt m} (hG : Integrable G) (w : Fin m → E7) :
    (∫ x, G x) w = ∫ x, G x w :=
  (ContinuousLinearMap.integral_comp_comm (E := Alt m) (Fₗ := ℝ) (𝕜 := ℝ)
    (ContinuousAlternatingMap.apply ℝ E7 ℝ w) hG).symm

/-- The derivative `x ↦ Dψ(x) v` of a test function is again a test function supported in
`tsupport ψ`. -/
theorem testDeriv {ψ : E7 → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (v : E7) :
    ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) ∧ HasCompactSupport (fun y => fderiv ℝ ψ y v) ∧
      tsupport (fun y => fderiv ℝ ψ y v) ⊆ tsupport ψ := by
  refine ⟨(hψ.fderiv_right (m := ∞) (by exact_mod_cast le_top)).clm_apply contDiff_const,
    (hc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E7 →L[ℝ] ℝ => L v) (by simp), ?_⟩
  exact (tsupport_comp_subset (g := fun L : E7 →L[ℝ] ℝ => L v) rfl _).trans
    (tsupport_fderiv_subset ℝ)

/-- **Lemma (`d ∘ d = 0` weakly).** If `h` is a weak exterior derivative of `f` on the open `U`
(both continuous on `U`), then `0` is a weak exterior derivative of `h`.
Proof: `∫ dψ ∧ h = alternatizeUncurryFin (∑ᵢ eⁱ ⊗ ∫ ∂ᵢψ · h)` (linearity, integral commutes
with continuous linear maps: `ContinuousLinearMap.integral_comp_comm`); apply the hypothesis to
the tests `∂ᵢψ` to get `-∑ᵢ eⁱ ⊗ ∫ d(∂ᵢψ) ∧ f`, which is `alternatizeUncurryFin` of
`alternatizeUncurryFin` of the symmetric `D²ψ ⊗ f`, hence `0`
(`ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_of_symmetric` —
the lemma Mathlib uses for `extDeriv_extDeriv`). -/
theorem HasWeakExtDerivOn.weak_zero {k : ℕ} {U : Set E7} (hU : IsOpen U) {f : E7 → Alt k}
    {h : E7 → Alt (k + 1)} (hfc : ContinuousOn f U) (hhc : ContinuousOn h U)
    (hw : HasWeakExtDerivOn U f h) : HasWeakExtDerivOn U h 0 := by
  intro ψ hψ hc hs
  suffices hz : ∫ x, dTestWedge ψ h x = 0 by simp [hz]
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [integral_alt_apply (integrable_dTestWedge hψ hc hs hhc) w]
  -- the test functions `ψ_i = Dψ(·)(w i)`
  set ψv : Fin (k + 2) → E7 → ℝ := fun i y => fderiv ℝ ψ y (w i) with hψv
  have hψv1 : ∀ i, ContDiff ℝ ∞ (ψv i) := fun i => (testDeriv hψ hc (w i)).1
  have hψv2 : ∀ i, HasCompactSupport (ψv i) := fun i => (testDeriv hψ hc (w i)).2.1
  have hψv3 : ∀ i, tsupport (ψv i) ⊆ U := fun i => ((testDeriv hψ hc (w i)).2.2).trans hs
  set u : Fin (k + 2) → Fin (k + 1) → E7 := fun i => Fin.removeNth i w with hu
  set L : Fin (k + 2) → Alt (k + 1) →L[ℝ] ℝ := fun i =>
    ((-1 : ℝ) ^ (i : ℕ)) • ContinuousAlternatingMap.apply ℝ E7 ℝ (u i) with hL
  have hLapp : ∀ i y, L i y = (-1 : ℝ) ^ (i : ℕ) * y (u i) := fun i y => by simp [hL]
  set G : Fin (k + 2) → E7 → Alt (k + 1) := fun i x => ψv i x • h x with hG
  have hGi : ∀ i, Integrable (G i) := fun i =>
    integrable_of_continuousOn_of_zero hc (hs.trans (subset_refl _)) ((hψv1 i).continuous.continuousOn.smul hhc)
      (fun x hx => by
        have : ψv i x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx ((testDeriv hψ hc (w i)).2.2 h'))
        simp [hG, this])
  set D : Fin (k + 2) → E7 → Alt (k + 1) := fun i => dTestWedge (ψv i) f with hD
  have hDi : ∀ i, Integrable (D i) := fun i =>
    integrable_dTestWedge (hψv1 i) (hψv2 i) (hψv3 i) hfc
  have step1 : ∀ x, dTestWedge ψ h x w = ∑ i, L i (G i x) := by
    intro x
    simp [dTestWedge, ContinuousAlternatingMap.alternatizeUncurryFin_apply, hLapp, hG, hψv, hu,
      zsmul_eq_mul]
  have hLG : ∀ i, Integrable (fun x => L i (G i x)) := fun i => (L i).integrable_comp (hGi i)
  have hLD : ∀ i, Integrable (fun x => L i (D i x)) := fun i => (L i).integrable_comp (hDi i)
  have hzero : ∀ x, ∑ i, L i (D i x) = 0 := fun x => by
    have := sum_dTestWedge_fderiv_eq_zero hψ f x w
    simpa [hLapp, hD, hψv, hu, zsmul_eq_mul] using this
  show _ = (0 : ℝ)
  calc ∫ x, dTestWedge ψ h x w = ∫ x, ∑ i, L i (G i x) := by simp_rw [step1]
    _ = ∑ i, ∫ x, L i (G i x) := integral_finsetSum _ (fun i _ => hLG i)
    _ = ∑ i, L i (∫ x, G i x) := Finset.sum_congr rfl fun i _ =>
        ContinuousLinearMap.integral_comp_comm (L i) (hGi i)
    _ = ∑ i, -∫ x, L i (D i x) := Finset.sum_congr rfl fun i _ => by
        have e := hw (ψv i) (hψv1 i) (hψv2 i) (hψv3 i)
        have e' : ∫ x, G i x = -∫ x, D i x := e
        rw [e', map_neg, ContinuousLinearMap.integral_comp_comm (L i) (hDi i)]
    _ = -∫ x, ∑ i, L i (D i x) := by
        rw [integral_finsetSum _ (fun i _ => hLD i), Finset.sum_neg_distrib]
    _ = 0 := by simp [hzero]

/-- The chart-local weak exterior derivative on a datum: `h` is a weak `d` of `f` (forms on `M`)
in every chart of the scale atlas, on the chart ball `B_{c₀}(0)`. This is the meaning of
"`df ∈ C^{0,α}_{δ;1}` in distributions" in the definition of the space `Y`; the weak derivative is then unique by `HasWeakExtDerivOn.eqOn`. -/
def ScaleAtlas.HasWeakExtDeriv {D : G2Datum} {c₀ C₀ : ℝ} {α : NNReal} (A : ScaleAtlas D c₀ C₀ α)
    {k : ℕ} (f : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ k)
    (h : TauCeti.RoughForm 𝓘(ℝ, E7) D.M ℝ (k + 1)) : Prop :=
  ∀ x, HasWeakExtDerivOn (Metric.ball 0 c₀) (chartReading (A.chart x) f)
    (chartReading (A.chart x) h)

end Existence
end EinsteinSmallDiameter
