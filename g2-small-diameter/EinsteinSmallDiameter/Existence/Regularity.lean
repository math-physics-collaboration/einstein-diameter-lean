import EinsteinSmallDiameter.Existence.GaugeOperators
import EinsteinSmallDiameter.Existence.RegularityStep
import EinsteinSmallDiameter.Existence.HolderBall
import EinsteinSmallDiameter.Existence.ChartSystem
import EinsteinSmallDiameter.Existence.ThetaSmooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The regularity lemma in the gauge of Route A, geometric layer

Statement: if `η ∈ C^{1,α}` with `𝔤*_φ(𝖳_φη) = 0` solves `d(φ+η) = τ₀Θ(φ+η)` and
`sup|η|_{g_φ}` is below a threshold, then `η` is smooth.

Layers:
* H (`RegularityHolder.lean`): local Hölder classes `HC α m U` through first partials;
  products, compositions with smooth maps, `C^∞` from all `m`.
* E (`RegularityPert.lean`): scaled exact and perturbed interior estimates.
* S (`RegularityStep.lean`): one difference-quotient step, the induction on `m` in FIXED
  dimension, quasilinear regularity (proved from the step).
* G (this file): the ρ-SCALED chart reading `ũ = ρ(x)⁻³Φ_x^*η` (in coordinates `cf`) is `C^{1,α}`
  (`chartReading_scaled_hc1`) and solves a quasilinear system with an exact Dirac factor up to
  `E = O(|ũ|)` with UNIFORM constants (`quasilinear_chart_system`); chart smoothness gives
  smoothness (`isSmoothForm_of_chartReading`); `regularity` is proved from these.
-/

open Metric Set
open scoped NNReal ENNReal Manifold ContDiff RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

local notation "R7" => EuclideanSpace ℝ (Fin 7)
local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {N R : ℕ}

local notation "VN" => EuclideanSpace ℝ (Fin N)
local notation "WR" => EuclideanSpace ℝ (Fin R)

/-- On the model space `E7` itself the coordinate expression of a form in the chart at any point
is the form (the chart is the identity). -/
theorem reg_model_inChartAt (k : ℕ) (v : TauCeti.RoughForm 𝓘₇ E7 ℝ k) (x z : E7) :
    TauCeti.RoughForm.inChartAt v x z = v z := by
  ext w
  rw [TauCeti.RoughForm.inChartAt_apply]
  simp
  rfl

/-- **Base case: the scaled chart reading is `C^{1,α}`.** If `η` is a `C¹` form with
finite `C^{1,α}_0` norm, then for every `x` the scaled reading `q ↦ ρ(x)⁻³ Φ_x^*η(q)` is of class
`HC α 1` on `B(0, c₀)`.
Proof: (i) differentiability on the ball: `Φ_x` is smooth (`A.smooth x`) and `η` is `C¹`, so
`TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η` is a `C¹` form on the model space (pullback of a `C¹`
form by a smooth map; same API as in `isSmoothForm_of_chartReading`), i.e. its reading
`chartReading (A.chart x) η` is `C¹` (`reg_model_inChartAt`), hence differentiable, and `pd · j`
is continuous (`ContDiffOn.continuousOn_fderiv_of_isOpen`);
(ii) local Hölder bound for `pd · j`: the `x`-term of `A.weightedNorm 1 0 0 η` is
`ofReal 1 * holderENormOn 1 α (ball 0 c₀) (ρ(x)⁻³ • chartReading …)` (`D.w 0 x = 1`,
`ρ^0 = 1`), finite (`le_iSup` + `hfin`), so `eHolderNorm α` of the restricted first derivative is
finite (`holderENormOn_one_eq`, `HolderBall.lean`), giving `HolderOnWith C α (fderiv …)` on the
ball (`eHolderNorm_lt_top`/`HolderWith` of `domRestrict`, `HolderWith.restrict_iff`), and
`holderOnWith_pd_of_fderiv`. -/
theorem chartReading_scaled_hc1 (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (hη : TauCeti.IsSmoothForm 𝓘₇ 1 η)
    (hfin : A.weightedNorm 1 0 0 η ≠ ⊤) (x : D.M) :
    HC α 1 (ball (0 : R7) c₀)
      (fun q : R7 => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from q)) := by
  set G : E7 → Alt 3 := fun p => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p with hG
  -- (i) smoothness of the reading
  have hpull : TauCeti.IsSmoothForm 𝓘₇ 1 (TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η) :=
    hη.mpullback ((A.smooth x).of_le (by simp))
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  have hcd0 : ∀ z : E7, ContDiffAt ℝ 1 (chartReading (A.chart x) η) z := by
    intro z
    have h := hpull.contDiffWithinAt_inChartAt_self z
    rw [hmp] at h
    have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := 3)
        (chartReading (A.chart x) η) z = chartReading (A.chart x) η := by
      funext w; exact reg_model_inChartAt 3 (chartReading (A.chart x) η) z w
    rw [this] at h
    simp at h
    exact contDiffWithinAt_univ.1 h
  have hcd : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun z => (hcd0 z).const_smul _
  -- (ii) the Hölder seminorm of `DG` on the ball is finite
  have hterm : holderENormOn 1 α (ball 0 c₀) G ≠ ⊤ := by
    have hle : ENNReal.ofReal ((D.w 0 x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
        holderENormOn 1 α (ball 0 c₀) G ≤ A.weightedNorm 1 0 0 η :=
      le_iSup (fun x => ENNReal.ofReal ((D.w 0 x)⁻¹ * D.ρ x ^ (0 : ℝ)) *
        holderENormOn 1 α (ball 0 c₀)
          (fun p => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η p)) x
    have h1 : ENNReal.ofReal ((D.w 0 x)⁻¹ * D.ρ x ^ (0 : ℝ)) = 1 := by
      simp [G2Datum.w]
    rw [h1, one_mul] at hle
    exact ne_top_of_le_ne_top hfin hle
  rw [holderENormOn_one_eq] at hterm
  have hK : eHolderNorm α ((ball (0 : E7) c₀).domRestrict (fderiv ℝ G)) ≠ ⊤ := by
    intro h; apply hterm; rw [h]; simp
  have hHol : HolderOnWith (eHolderNorm α ((ball (0 : E7) c₀).domRestrict (fderiv ℝ G))).toNNReal α
      (fderiv ℝ G) (ball 0 c₀) := fun y hy z hz => by
    rw [ENNReal.coe_toNNReal hK]
    exact edist_le_holder_domRestrict _ hy hz
  refine ⟨hcd.differentiable one_ne_zero |>.differentiableOn, fun j => ⟨?_, fun y hy => ?_⟩⟩
  · exact ((hcd.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn
  · obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
    exact ⟨r, hr, hrb, _, (holderOnWith_pd_of_fderiv hHol j).mono hrb⟩

/-- **Lemma (the quasilinear chart system of the nearly parallel equation, Route A gauge;
ρ-scaled).**
Given the atlas constants `c₀ > 0, C₀`, there are `C_E ≥ 1`, `r_E > 0` and a linear isomorphism
`cf : Λ³ ≃ ℝ³⁵` such that: for a datum, a scale atlas with these constants, and a `C¹` 3-form `η`
with finite `C^{1,α}_0` norm, `φ + η` positive (`Θ` is junk at non-positive forms),
`|η|_{g_φ} ≤ s ≤ r_E`, solving `d(φ+η) = τ₀Θ(φ+η)` with
`𝔤*_φ(𝖳_φη) = 0`, in every chart `Φ_x` the coordinates `u = cf(ρ(x)⁻³Φ_x^*η)` of the SCALED reading
satisfy on `B_{c₀}` a system `∑ⱼ (Aⱼ + Eⱼ)∂ⱼu + Bu = f` (63 equations), where, with
`φ̃ = ρ(x)⁻³Φ_x^*φ` (smooth; `C^{2,α}` norm `≤ C₀` and metric in `[C₀⁻¹, C₀]`, `ScaleAtlas`):
* rows 1 (35): `dũ = τ₀ρ(x)Θ(φ̃ + ũ) - dφ̃` (pull back `d(φ+η) = τ₀Θ(φ+η)` by `Φ_x`,
  `chartReading_mextDeriv`; naturality and homogeneity `Θ(λ³ω) = λ⁴Θ(ω)` of `Θ`;
  `ρ(x)` is a constant);
* rows 2 (21): `d(Θ(φ̃ + ũ)) = 0`, from `d d(φ̃+ũ) = 0` (weak `d∘d = 0`,
  `HasWeakExtDerivOn.weak_zero`, `τ₀ ≠ 0`; `Θ(φ̃+ũ)` is `C¹`), expanded by the chain rule:
  `∑ⱼ dxʲ ∧ DΘ_{φ̃+ũ}(∂ⱼũ) = -∑ⱼ dxʲ ∧ DΘ_{φ̃+ũ}(∂ⱼφ̃)`, `DΘ_ω = ∗_ω𝖲_ω`
  (`fderiv_Theta_eq_star_opS`);
* rows 3 (7): the gauge `𝔤*_{φ̃}(𝖳_{φ̃}ũ) = 0` (linear in `ũ`, smooth coefficients; invariant
  under the scaling).
`A, K, g` = symbol of `𝒟_{𝖳,φ̃}`, its Dirac factor (transport of `dT_dirac_factor` by the frame
of `φ̃`) and the inverse metric of `φ̃` (smooth, exact factor, `C_E⁻¹ ≤ g ≤ C_E`, `‖A‖, ‖K‖ ≤ C_E`:
uniform by the `C₀` bounds); `E = Ê(p, u(p))` with `Ê(p, w) =` symbol of
`ξ ∧ (DΘ_{φ̃+w} - DΘ_{φ̃})` (in coordinates), so `‖Ê(p,w)‖ ≤ C_E‖w‖` (Lipschitz bound of `DΘ` on a
compact neighbourhood of the compact set of admissible `φ̃(p)`, `ThetaSmooth.lean`);
`B̂, f̂` smooth on `B_{c₀} × B(0, C_E r_E)` (they contain `τ₀ρ(x)` and `Dφ̃`: no uniformity
needed). `‖u‖ ≤ C_E s`: `|ũ|_{g_{φ̃}} = |η|_{g_φ}` at `Φ_x(p)` (naturality and scaling of
`formNorm`) and the metric equivalence. ORDER: `C_E` first (from `C₀` and the Lipschitz constant on
a fixed compact neighbourhood), then `r_E` so that `C_E r_E` is below the positivity margin. -/
theorem quasilinear_chart_system {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) :
    ∃ CE rE : ℝ, 1 ≤ CE ∧ 0 < rE ∧ ∃ cf : Alt 3 ≃L[ℝ] EuclideanSpace ℝ (Fin 35),
    ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3) (s : ℝ),
    TauCeti.IsSmoothForm 𝓘₇ 1 η → A.weightedNorm 1 0 0 η ≠ ⊤ → GaugeCondT D.φ η →
    (∀ x, IsPositive (D.φ x + η x)) →
    (∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + η y)) x =
      D.τ₀ • Theta (D.φ x + η x)) →
    (∀ x, formNorm (D.φ x) (η x) ≤ s) → s ≤ rE → ∀ x : D.M,
    ∃ (Ah : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (Kh : Fin 7 → R7 → (EuclideanSpace ℝ (Fin 63) →L[ℝ] EuclideanSpace ℝ (Fin 35)))
      (gh : R7 → Matrix (Fin 7) (Fin 7) ℝ)
      (Eh : Fin 7 → R7 → EuclideanSpace ℝ (Fin 35) →
        (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (Bh : R7 → EuclideanSpace ℝ (Fin 35) →
        (EuclideanSpace ℝ (Fin 35) →L[ℝ] EuclideanSpace ℝ (Fin 63)))
      (fh : R7 → EuclideanSpace ℝ (Fin 35) → EuclideanSpace ℝ (Fin 63)),
      let u : R7 → EuclideanSpace ℝ (Fin 35) :=
        fun q => cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from q))
      (∀ j, ContDiffOn ℝ ∞ (Ah j) (ball 0 c₀)) ∧ (∀ i, ContDiffOn ℝ ∞ (Kh i) (ball 0 c₀)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Ah j p‖ ≤ CE ∧ ‖Kh j p‖ ≤ CE) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, (Kh i p).comp (Ah j p) + (Kh j p).comp (Ah i p) =
        (2 * gh p i j) • ContinuousLinearMap.id ℝ _) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ i j, gh p i j = gh p j i) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ ξ : Fin 7 → ℝ, CE⁻¹ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, gh p i j * ξ i * ξ j ∧
        ∑ i, ∑ j, gh p i j * ξ i * ξ j ≤ CE * ∑ i, ξ i ^ 2) ∧
      (∀ j, ContDiffOn ℝ ∞ (fun q : R7 × EuclideanSpace ℝ (Fin 35) => Eh j q.1 q.2)
        (ball 0 c₀ ×ˢ ball 0 (CE * rE))) ∧
      ContDiffOn ℝ ∞ (fun q : R7 × EuclideanSpace ℝ (Fin 35) => Bh q.1 q.2)
        (ball 0 c₀ ×ˢ ball 0 (CE * rE)) ∧
      ContDiffOn ℝ ∞ (fun q : R7 × EuclideanSpace ℝ (Fin 35) => fh q.1 q.2)
        (ball 0 c₀ ×ˢ ball 0 (CE * rE)) ∧
      (∀ p ∈ ball (0 : R7) c₀, ∀ j w, ‖w‖ < CE * rE → ‖Eh j p w‖ ≤ CE * ‖w‖) ∧
      (∀ p ∈ ball (0 : R7) c₀, ‖u p‖ ≤ CE * s ∧ ‖u p‖ < CE * rE) ∧
      ∀ p ∈ ball (0 : R7) c₀,
        ∑ j, (Ah j p + Eh j p (u p)) (pd u j p) + Bh p (u p) (u p) = fh p (u p) := by
  obtain ⟨cf, H⟩ := model_nonlinear_system (c₀ := c₀) (C₀ := C₀) (α := α) hc₀
  obtain ⟨CE, rE, hCE, hrE, H'⟩ := H (C₀ ^ ((3 : ℝ) / 2))
  refine ⟨CE, rE, hCE, hrE, cf, ?_⟩
  intro D A η s hη hfin hgauge hpos heq hsmall hs x
  have hN := chartReading_nonlinear_natural' D A η hη hpos heq hgauge x
  have hs0 : 0 ≤ s := le_trans (by unfold formNorm; exact norm_nonneg _) (hsmall x)
  have hρ : 0 < D.ρ x :=
    lt_min (lt_max_of_lt_right D.gs_pos) (D.gs_pos.trans (D.gs_lt.trans D.LT_lt))
  have hC1 : ContDiffOn ℝ 1 (fun q : R7 => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η
      (show E7 from q)) (ball 0 c₀) := by
    have := (chartReading_scaled_hc1 D A η hη hfin x).contDiffOn isOpen_ball
    exact_mod_cast this
  have hC₀ : 0 ≤ C₀ := by
    by_contra hneg
    rw [not_le] at hneg
    set v : E7 := EuclideanSpace.single (0 : Fin 7) (1 : ℝ) with hvdef
    have hn : ‖v‖ = 1 := by
      have : ‖(EuclideanSpace.single (0 : Fin 7) (1 : ℝ) : EuclideanSpace ℝ (Fin 7))‖ = 1 := by
        simp [PiLp.norm_single]
      exact this
    have h1 := ((scaledReading_phi_admissible D A x).metric 0 (mem_ball_self hc₀) v).2
    have h2 := (sq_nonneg _).trans h1
    have h3 : 0 < ‖v‖ ^ 2 := by rw [hn]; norm_num
    nlinarith
  have hC0 : 0 ≤ C₀ ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hC₀ _
  exact H' (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) D.φ q)
    (fun q => (D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η q) (D.τ₀ * D.ρ x) s
    (scaledReading_phi_admissible D A x)
    (mul_ne_zero D.τ₀_ne hρ.ne') hC1
    (fun p hp => (hN p hp).2.2.trans (mul_le_mul_of_nonneg_left (hsmall _) hC0)) hs0 hs
    (fun p hp => (hN p hp).1) (fun p hp => (hN p hp).2.1)

/-- **Lemma (chart smoothness ⇒ smooth form).** If every chart reading `Φ_x^*η` of a scale atlas is
`C^∞` on a neighbourhood of `0`, then `η` is smooth. Proof: `Φ_x` is a local diffeomorphism at `0`
(`ScaleAtlas.isInvertible`, inverse function theorem `ContMDiffAt` version), `Φ_x(0) = x`, and
`IsSmoothForm` is local (`TauCeti.isSmoothForm_def`; pull back by the local inverse,
`TauCeti.mpullback`). -/
theorem isSmoothForm_of_chartReading (D : G2Datum) {c₀ C₀ : ℝ} {α : ℝ≥0} (A : ScaleAtlas D c₀ C₀ α)
    (hc₀ : 0 < c₀) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3)
    (h : ∀ x, ∃ r > 0, ContDiffOn ℝ ∞ (chartReading (A.chart x) η) (ball 0 r)) :
    TauCeti.IsSmoothForm 𝓘₇ ∞ η := by
  rw [TauCeti.isSmoothForm_def]
  intro x
  obtain ⟨r, hr, hcd⟩ := h x
  have hloc : IsLocalDiffeomorphAt 𝓘₇ 𝓘₇ ∞ (A.chart x) 0 := by
    obtain ⟨e, he⟩ := A.isInvertible x 0 (mem_ball_self hc₀)
    exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq (s := univ) (A.smooth x).contMDiffOn
      isOpen_univ (mem_univ _) BoundarylessManifold.isInteriorPoint (by simp) (e := e) he
  have h0 : A.chart x 0 = x := A.chart_zero x
  rw [← h0]
  refine (hloc.contMDiffAt_mpullback_form_iff (m := ∞) (by simp)).mp ?_
  refine TauCeti.contMDiffAt_form_of_contDiffWithinAt_inChartAt_self ?_
  have hmp : TauCeti.mpullback 𝓘₇ 𝓘₇ (A.chart x) η = chartReading (A.chart x) η := by
    funext q; ext v; exact TauCeti.mpullback_apply _ _ q v
  rw [hmp]
  have : TauCeti.RoughForm.inChartAt (I := 𝓘₇) (M := E7) (F := ℝ) (k := 3)
      (chartReading (A.chart x) η) 0 = chartReading (A.chart x) η := by
    funext z; exact reg_model_inChartAt 3 (chartReading (A.chart x) η) 0 z
  rw [this]
  exact (hcd.contDiffAt (ball_mem_nhds _ hr)).contDiffWithinAt

/-- `ρ(x) > 0`. -/
theorem reg_rho_pos (D : G2Datum) (x : D.M) : 0 < D.ρ x :=
  lt_min (lt_max_of_lt_right D.gs_pos) (D.gs_pos.trans (D.gs_lt.trans D.LT_lt))

/-- **The regularity lemma, Route A (proved from the lemmas).** For the atlas constants `c₀ > 0, C₀`
and `0 < α < 1` there is `c > 0` such that: for every datum `D`, scale atlas with these constants,
and `C¹` 3-form `η` with finite `C^{1,α}_0` chart norm, if `𝔤*_φ(𝖳_φη) = 0`,
`d(φ+η) = τ₀Θ(φ+η)` and `|η|_{g_φ} ≤ c`, then `η` is smooth. (Here `c`
depends on `c₀, C₀, α`, which are fixed for the whole sequence.)
Proof: `quasilinear_chart_system` gives `C_E, r_E`; `quasilinear_regularity` with
`lam = C_E⁻¹`, `Lam = C_E` gives `ε₀`; `c = min(r_E, ε₀/C_E², c_pos/2)` (`c_pos` of
`exists_isPositive_add`, so `φ + η` is positive, needed by `chartReading_nonlinear_natural'`), so `‖Ê(p,u)‖ ≤ C_E‖u‖ ≤ C_E²c ≤ ε₀`;
base case `chartReading_scaled_hc1`; the reading is `ρ(x)³ cf⁻¹(u)`, smooth on `B(0,c₀)`;
`isSmoothForm_of_chartReading`. -/
theorem regularity {c₀ C₀ : ℝ} {α : ℝ≥0} (hc₀ : 0 < c₀) (hα : 0 < α) (hα1 : α < 1) :
    ∃ c > 0, ∀ (D : G2Datum) (A : ScaleAtlas D c₀ C₀ α) (η : TauCeti.RoughForm 𝓘₇ D.M ℝ 3),
    TauCeti.IsSmoothForm 𝓘₇ 1 η → A.weightedNorm 1 0 0 η ≠ ⊤ →
    GaugeCondT D.φ η →
    (∀ x, atPoint (k := 4) (TauCeti.mextDeriv (fun y => D.φ y + η y)) x =
      D.τ₀ • Theta (D.φ x + η x)) →
    (∀ x, formNorm (D.φ x) (η x) ≤ c) →
    TauCeti.IsSmoothForm 𝓘₇ ∞ η := by
  obtain ⟨CE, rE, hCE, hrE, cf, hsys⟩ := quasilinear_chart_system (C₀ := C₀) (α := α) hc₀
  have hCE0 : 0 < CE := lt_of_lt_of_le one_pos hCE
  obtain ⟨ε₀, hε₀, hQ⟩ := quasilinear_regularity (N := 35) (R := 63) hα hα1 (lam := CE⁻¹)
    (Lam := CE) (inv_pos.2 hCE0)
  obtain ⟨cpos, hcpos, hposadd⟩ := exists_isPositive_add
  refine ⟨min (min rE (ε₀ / CE ^ 2)) (cpos / 2), lt_min (lt_min hrE (by positivity)) (by positivity), ?_⟩
  intro D A η hη hfin hgauge heq hsmall'
  have hsmall : ∀ x, formNorm (D.φ x) (η x) ≤ min rE (ε₀ / CE ^ 2) :=
    fun x => (hsmall' x).trans (min_le_left _ _)
  have hpos : ∀ x, IsPositive (D.φ x + η x) := fun x =>
    hposadd _ _ (D.positive x) ((hsmall' x).trans_lt
      ((min_le_right _ _).trans_lt (half_lt_self hcpos)))
  refine isSmoothForm_of_chartReading D A hc₀ η fun x => ⟨c₀, hc₀, ?_⟩
  obtain ⟨Ah, Kh, gh, Eh, Bh, fh, hAs, hKs, hbd, hfac, hsym, hell, hEs, hBs, hfs, hEb, hub, heqn⟩ :=
    hsys D A η _ hη hfin hgauge hpos heq hsmall (min_le_left _ _) x
  set u : R7 → EuclideanSpace ℝ (Fin 35) :=
    fun q => cf ((D.ρ x)⁻¹ ^ 3 • chartReading (A.chart x) η (show E7 from q)) with hu
  have hS : DiracStruct CE⁻¹ CE Ah Kh gh (ball 0 c₀) :=
    ⟨isOpen_ball, hAs, hKs, hbd, hfac, hsym, hell⟩
  have hu1 : HC α 1 (ball (0 : R7) c₀) u :=
    HC.comp isOpen_ball hα1.le (O := univ) isOpen_univ (Φ := fun q => cf q.2)
      (cf.contDiff.comp contDiff_snd).contDiffOn (chartReading_scaled_hc1 D A η hη hfin x)
      (fun _ _ => mem_univ _)
  have hsm : ∀ p ∈ ball (0 : R7) c₀, ∀ j, ‖Eh j p (u p)‖ ≤ ε₀ := by
    intro p hp j
    have h1 := hEb p hp j (u p) (hub p hp).2
    have h2 := (hub p hp).1
    have h3 : CE * min rE (ε₀ / CE ^ 2) ≤ CE * (ε₀ / CE ^ 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hCE0.le
    have h4 : CE * (CE * (ε₀ / CE ^ 2)) = ε₀ := by field_simp
    calc ‖Eh j p (u p)‖ ≤ CE * ‖u p‖ := h1
      _ ≤ CE * (CE * (ε₀ / CE ^ 2)) := mul_le_mul_of_nonneg_left (h2.trans h3) hCE0.le
      _ = ε₀ := h4
  have hsmooth : ContDiffOn ℝ ∞ u (ball 0 c₀) :=
    hQ hS isOpen_ball hEs hBs hfs hu1 (fun p hp => mem_ball_zero_iff.2 (hub p hp).2) hsm heqn
  have hρ : D.ρ x ≠ 0 := (reg_rho_pos D x).ne'
  have hfun : chartReading (A.chart x) η = fun q : E7 => (D.ρ x) ^ 3 • cf.symm (u q) := by
    funext q
    simp only [hu, ContinuousLinearEquiv.symm_apply_apply, smul_smul]
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 3 hρ), one_smul]
  rw [hfun]
  have h2 : ContDiffOn ℝ ∞ (fun q : R7 => (D.ρ x) ^ 3 • cf.symm (u q)) (ball 0 c₀) :=
    (cf.symm.contDiff.comp_contDiffOn hsmooth).const_smul ((D.ρ x) ^ 3)
  exact h2

end Existence
end EinsteinSmallDiameter
