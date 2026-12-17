import EinsteinSmallDiameter.Existence.CoreSteps
import EinsteinSmallDiameter.Existence.CoreRicciFlatAux2
import EinsteinSmallDiameter.Existence.CoreAsdAux5
import EinsteinSmallDiameter.Existence.CoreAsdAux6
import EinsteinSmallDiameter.Existence.CoreCodiff
import TauCeti.Geometry.Manifold.Riemannian.FormMetric
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.NumberOperator

/-!
# Decomposition of `asd_liouville` (Steps 4-5 of the core Liouville proposition)

`asd_liouville'` is the proof of `CoreSteps.asd_liouville`.

**No general Weitzenböck formula is needed.** For a closed and co-closed 2-form `ν`, in an orthonormal
frame (`T_{abc} = (∇_aν)_{bc}`): `dν = 0` is `T_{abc} + T_{bca} + T_{cab} = 0`, `d*ν = 0` is
`Σₐ T_{aab} = 0`. Hence
`Σ_c ∇²_{cc}ν_{ab} = −Σ_c (∇²_{ca}ν_{bc} + ∇²_{cb}ν_{ca}) = −Σ_c ([∇_c,∇_a]ν)_{bc} − Σ_c([∇_c,∇_b]ν)_{ca}`
(the terms `∇_a Σ_c ∇_cν_{bc}` vanish by `d*ν = 0`), and the Ricci identity
(`Form4.secondCov_sub_swap_apply`) turns the commutators into contractions of `Rm` with `ν`:
`|Σ_c∇²_{cc}ν| ≤ K·B·|ν|` where `B` bounds the curvature at the point (`rough_laplacian_bound`).
Then, with `s = |ν|²` and `v_κ = (s + κ²)^{1/4}`:
`Δs = 2|∇ν|² + 2⟨Σ∇²_{cc}ν, ν⟩ ≥ 2|∇ν|² − 2KBs`, `|∇s|² = 4Σ_c⟨∇_cν,ν⟩² ≤ (8/3)s|∇ν|²` (refined Kato,
`kato_asd`, needs `∇ν` anti-self-dual), and the chain rule gives
`Δv_κ = ¼(s+κ²)^{-3/4}Δs − (3/16)(s+κ²)^{-7/4}|∇s|² ≥ ½(s+κ²)^{-7/4}κ²|∇ν|² − ½KB s(s+κ²)^{-3/4}
≥ −½KB·v_κ` — uniformly in `κ`. On the end `B = Crm r⁻³` (`CoreY.curv_le`), so `barrier_comparison`
applies to `v_κ`, and `κ → 0` gives `|ν| ≤ A²r^{−2β}`.

Notation: `fsq ν y = Σ_{a,b} ν_y(b_a, b_b)²` for the standard orthonormal basis `b` of `T_yY`
(`= 2|ν|²`; the sum does not depend on the orthonormal basis).
-/

open scoped ContDiff Manifold Topology InnerProductSpace
open Set Bundle Filter

namespace EinsteinSmallDiameter
namespace Existence
namespace CoreAsd

open Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (Y : CoreY)

/-- `finrank T_yY = 4`. -/
theorem finrank_tangent (y : Y.ah.Y) : Module.finrank ℝ (TangentSpace 𝓘₄ y) = 4 := by
  show Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4
  simp

/-- The standard orthonormal basis of `T_yY`, indexed by `Fin 4`. -/
noncomputable def onb (y : Y.ah.Y) : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ y) :=
  (stdOrthonormalBasis ℝ (TangentSpace 𝓘₄ y)).reindex (finCongr (finrank_tangent Y y))

/-- `fsq ν y = Σ_{a,b} ν_y(bₐ, b_b)²` (twice the squared norm of the 2-form). -/
noncomputable def fsq (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y) : ℝ :=
  ∑ a, ∑ b, (ν.val y ![onb Y y a, onb Y y b]) ^ 2

/-- `⟨ν, ν⟩ = fsq ν / 2` (frame expansion of the Gram inner product of 2-forms). -/
theorem inner_eq_half_fsq (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y) :
    TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) = fsq Y ν y / 2 := by
  have h := (onb Y y).sum_sum_alternatingFormInner_curryLeft_curryLeft (ν.val y)
  have h0 : ∀ j i, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 0
      (((ν.val y).curryLeft ((onb Y y) j)).curryLeft ((onb Y y) i))
      (((ν.val y).curryLeft ((onb Y y) j)).curryLeft ((onb Y y) i)) =
      (ν.val y ![onb Y y j, onb Y y i]) ^ 2 := by
    intro j i
    rw [TauCeti.alternatingFormInner_zero_apply _ _ ![]]
    have : ((ν.val y).curryLeft ((onb Y y) j)).curryLeft ((onb Y y) i) ![] =
        ν.val y ![onb Y y j, onb Y y i] := by
      rw [ContinuousAlternatingMap.curryLeft_apply_apply, ContinuousAlternatingMap.curryLeft_apply_apply]
    rw [this]; ring
  simp only [h0] at h
  unfold fsq
  norm_num at h
  linarith

/-- The pointwise Gram norm of a smooth 2-form is continuous. -/
theorem inner_continuous (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) :
    Continuous (fun y => TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y)) :=
  (TauCeti.IsSmoothForm.contMDiff_alternatingFormInner (I := 𝓘₄) (n := ∞) ν.property ν.property).continuous

/-- `fsq ν` is continuous. -/
theorem fsq_continuous (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) : Continuous (fsq Y ν) := by
  have : fsq Y ν = fun y => 2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) := by
    ext y; rw [inner_eq_half_fsq]; ring
  rw [this]; exact continuous_const.mul (inner_continuous Y ν)

/-- `fsq ν` is smooth. -/
theorem fsq_contMDiff (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) :
    ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fsq Y ν) := by
  have h := TauCeti.IsSmoothForm.contMDiff_alternatingFormInner (I := 𝓘₄) (n := ∞) ν.property ν.property
  have : fsq Y ν = fun y => 2 * TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) := by
    ext y; have := inner_eq_half_fsq Y ν y; linarith
  rw [this]
  exact contMDiff_const.mul h

/-- `fsq ν ≥ 0`. -/
theorem fsq_nonneg (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (y : Y.ah.Y) : 0 ≤ fsq Y ν y := by
  unfold fsq; positivity

/-- `(κ²)^{1/4} = κ^{1/2}`. -/
theorem sqrt_sq_rpow (κ : ℝ) (hκ : 0 ≤ κ) : (κ ^ 2) ^ (1 / 4 : ℝ) = κ ^ (1 / 2 : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hκ]
  norm_num

/-- **Lemma.** Anti-self-duality in a positively oriented orthonormal frame, for `ν` and for
`∇ν`: `ν₀₁ = −ν₂₃`, `ν₀₂ = ν₁₃`, `ν₀₃ = −ν₁₂` (the conventions of `kato_asd`), and the same for
`∇_vν`. Proof: `∗e⁰¹ = e²³`, `∗e⁰² = −e¹³`, `∗e⁰³ = e¹²` for the orientation of `b`
(Tau Ceti `Orientation.formHodgeStar` on basis forms); `∇` commutes with `∗` (the Levi-Civita
connection preserves the metric and the orientation: `∇vol = 0`), so `∇_vν` is anti-self-dual. -/
theorem asd_frame (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2)
    (hasd : TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν = -ν)
    (x : Y.ah.Y) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x))
    (hb : b.toBasis.orientation = Y.ah.orientation.orientationAt x) :
    (ν.val x ![b 0, b 1] = -ν.val x ![b 2, b 3] ∧ ν.val x ![b 0, b 2] = ν.val x ![b 1, b 3] ∧
      ν.val x ![b 0, b 3] = -ν.val x ![b 1, b 2]) ∧
    ∀ v, (Form4.covForm ν.val x v ![b 0, b 1] = -Form4.covForm ν.val x v ![b 2, b 3] ∧
      Form4.covForm ν.val x v ![b 0, b 2] = Form4.covForm ν.val x v ![b 1, b 3] ∧
      Form4.covForm ν.val x v ![b 0, b 3] = -Form4.covForm ν.val x v ![b 1, b 2]) := by
  exact AsdAux.asd_frame_gen Y.ah.orientation ν hasd x b hb

/-- **Lemma.** `dν = 0` and `d*ν = 0` in an orthonormal frame: with
`T a b c = (∇_{bₐ}ν)(b_b, b_c)`, `T a b c + T b c a + T c a b = 0` and `Σₐ T a a c = 0`.
Proof: `Form4.mextDeriv_eq_alt_covForm` (`d = alt ∇`) for the first; for the second,
`d*ν = −Σₐ ι_{bₐ}∇_{bₐ}ν` (from `codifferential = ±∗d∗`, `∇∗ = ∗∇` and the frame formula of `d`). -/
theorem closed_coclosed_frame (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2)
    (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (hcoclosed : TauCeti.SmoothForm.codifferential Y.ah.orientation
      (show 1 + 1 + 2 = 4 by norm_num) ν = 0)
    (x : Y.ah.Y) (b : OrthonormalBasis (Fin 4) ℝ (TangentSpace 𝓘₄ x)) :
    (∀ a c d, Form4.covForm ν.val x (b a) ![b c, b d] + Form4.covForm ν.val x (b c) ![b d, b a] +
        Form4.covForm ν.val x (b d) ![b a, b c] = 0) ∧
      ∀ c, ∑ a, Form4.covForm ν.val x (b a) ![b a, b c] = 0 := by
  refine ⟨fun a c d => ?_, fun c => ?_⟩
  · have h := Form4.mextDeriv_eq_alt_covForm ν x ![b a, b c, b d]
    have h0 : TauCeti.mextDeriv ν.val = 0 := by
      have := congrArg Subtype.val hclosed
      simpa using this
    rw [h0] at h
    simp [Fin.sum_univ_succ] at h
    have r1 : Fin.removeNth 1 ![b a, b c, b d] = ![b a, b d] := by
      funext i; fin_cases i <;> rfl
    have r2 : Fin.removeNth 2 ![b a, b c, b d] = ![b a, b c] := by
      funext i; fin_cases i <;> rfl
    rw [r1, r2] at h
    have s1 : Form4.covForm ν.val x (b c) ![b a, b d] =
        - Form4.covForm ν.val x (b c) ![b d, b a] := by
      have := (Form4.covFormAlt ν x (b c)).map_swap ![b a, b d] (i := 0) (j := 1) (by decide)
      have e : (![b a, b d] ∘ Equiv.swap (0 : Fin 2) 1) = ![b d, b a] := by
        funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
      rw [e] at this
      have h2 : Form4.covForm ν.val x (b c) ![b d, b a] =
          - Form4.covForm ν.val x (b c) ![b a, b d] := this
      linarith
    rw [s1] at h
    linarith
  · have h := CoreCodiff.codifferential_frame Y.ah (k := 1) (l := 2) (show 1 + 1 + 2 = 4 by norm_num) ν x b ![b c]
    rw [hcoclosed] at h
    have e : ∀ a, (Fin.cons (b a) ![b c] : Fin 2 → TangentSpace 𝓘₄ x) = ![b a, b c] := by
      intro a; funext i; fin_cases i <;> rfl
    simp only [e] at h
    simpa using h.symm

/-- **Lemma (replaces the Weitzenböck formula).** For closed, co-closed `ν` and a bound
`B` of the curvature at `x`, the rough Laplacian `Σ_c ∇²_{b_c b_c}ν` is bounded by `K B |ν|`
(`K` universal). Proof: the computation of the module docstring, with
`Form4.secondCov_sub_swap_apply` (Ricci identity) and the differentiated constraints
(`closed_coclosed_frame` holds at every point; differentiate along a frame parallel at `x`,
`Form4.exists_parallelAt`, `Form4.secondCov_apply_of_parallelAt`); finite sums, Cauchy–Schwarz. -/
theorem rough_laplacian_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2),
    TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0 →
    TauCeti.SmoothForm.codifferential Y.ah.orientation (show 1 + 1 + 2 = 4 by norm_num) ν = 0 →
    ∀ (x : Y.ah.Y) (B : ℝ), (∀ u v w : TangentSpace 𝓘₄ x,
      ‖(CovariantDerivative.leviCivitaConnection 𝓘₄ Y.ah.Y).curvatureTensor x u v w‖ ≤
        B * ‖u‖ * ‖v‖ * ‖w‖) →
    ∑ a, ∑ b, (∑ c, (Form4.formCov Y.ah.Y 2).secondCovariantDerivative
        (CovariantDerivative.leviCivitaConnection 𝓘₄ Y.ah.Y) (Form4.toMult ν.val) x
        (onb Y x c) (onb Y x c) ![onb Y x a, onb Y x b]) ^ 2 ≤ (K * B) ^ 2 * fsq Y ν x := by
  refine ⟨256, by norm_num, fun ν hcl hco x B hB => ?_⟩
  exact AsdAux.rough_gen2 ν hcl
    (fun y b' c => (closed_coclosed_frame Y ν hcl hco y b').2 c) x (onb Y x) hB

/-- **Lemma.** The Laplacian and the gradient of `fsq`:
`Δfsq = 2Σ_c Σ_{ab}((∇_cν)_{ab})² + 2Σ_{ab} ν_{ab} Σ_c(∇²_{cc}ν)_{ab}` and
`|∇fsq|² = Σ_c (2Σ_{ab}ν_{ab}(∇_cν)_{ab})²`.
Proof: `fsq` is frame-independent; at `x` use a frame parallel at `x` (`Form4.exists_parallelAt`)
and `TauCeti.Manifold.laplaceBeltrami_eq_sum_hessian`; metric compatibility of `formCov`
(`Form4.covForm_apply_of_parallelAt`, `secondCov_apply_of_parallelAt`). -/
theorem laplaceBeltrami_fsq (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2) (x : Y.ah.Y) :
    TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fsq Y ν) x =
      2 * ∑ c, ∑ a, ∑ b, (Form4.covForm ν.val x (onb Y x c) ![onb Y x a, onb Y x b]) ^ 2 +
      2 * ∑ a, ∑ b, ν.val x ![onb Y x a, onb Y x b] *
        ∑ c, (Form4.formCov Y.ah.Y 2).secondCovariantDerivative
          (CovariantDerivative.leviCivitaConnection 𝓘₄ Y.ah.Y) (Form4.toMult ν.val) x
          (onb Y x c) (onb Y x c) ![onb Y x a, onb Y x b] ∧
    ‖TauCeti.Manifold.mgradient 𝓘₄ (fsq Y ν) x‖ ^ 2 =
      ∑ c, (2 * ∑ a, ∑ b, ν.val x ![onb Y x a, onb Y x b] *
        Form4.covForm ν.val x (onb Y x c) ![onb Y x a, onb Y x b]) ^ 2 := by
  exact AsdAux.laplace_gen ν (fun y => ⟨onb Y y, rfl⟩) (fsq_contMDiff Y ν) x (onb Y x)

/-- **Stronger form of `regularized_subsolution`** (needed by `asd_decay`, since `v_κ → κ^{1/2} ≠ 0`
at infinity): `-K' B (v_κ - κ^{1/2}) ≤ Δ v_κ`. From the generic `AsdAux.subsol_gen` with `K' = 512`. -/
theorem regularized_subsolution' : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2),
    TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0 →
    TauCeti.SmoothForm.codifferential Y.ah.orientation (show 1 + 1 + 2 = 4 by norm_num) ν = 0 →
    TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν = -ν →
    ∀ (κ : ℝ), 0 < κ → ∀ (x : Y.ah.Y) (B : ℝ), (∀ u v w : TangentSpace 𝓘₄ x,
      ‖(CovariantDerivative.leviCivitaConnection 𝓘₄ Y.ah.Y).curvatureTensor x u v w‖ ≤
        B * ‖u‖ * ‖v‖ * ‖w‖) →
    -K' * B * ((fsq Y ν x + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ)) x := by
  refine ⟨512, by norm_num, fun ν hcl _ has κ hκ x B hB => ?_⟩
  have := AsdAux.subsol_gen Y.ah.orientation ν hcl has (F := fsq Y ν)
    (fun y => ⟨onb Y y, rfl⟩) (fsq_contMDiff Y ν) hκ x hB
  have e : -(512 : ℝ) * B = -(512 * B) := by ring
  rw [e]
  exact this

/-- **Lemma (real analysis from the four lemmas above and `kato_asd`).** The regularised
norm `v_κ = (fsq + κ²)^{1/4}` satisfies `Δv_κ ≥ −K' B v_κ` wherever `B` bounds the curvature,
uniformly in `κ > 0`. Proof: module docstring (`laplaceBeltrami_comp` with `h(s) = (s+κ²)^{1/4}` on
`(−κ², ∞)`, `kato_asd` in a positively oriented orthonormal frame via `asd_frame`,
`closed_coclosed_frame`; the frame sums of `kato_asd` are the `fsq`-type sums used here). -/
theorem regularized_subsolution : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2),
    TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0 →
    TauCeti.SmoothForm.codifferential Y.ah.orientation (show 1 + 1 + 2 = 4 by norm_num) ν = 0 →
    TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν = -ν →
    ∀ (κ : ℝ), 0 < κ → ∀ (x : Y.ah.Y) (B : ℝ), (∀ u v w : TangentSpace 𝓘₄ x,
      ‖(CovariantDerivative.leviCivitaConnection 𝓘₄ Y.ah.Y).curvatureTensor x u v w‖ ≤
        B * ‖u‖ * ‖v‖ * ‖w‖) →
    -K' * B * (fsq Y ν x + κ ^ 2) ^ (1 / 4 : ℝ) ≤
      TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ)) x := by
  obtain ⟨K', hK', h⟩ := regularized_subsolution' Y
  refine ⟨K', hK', fun ν hcl hco has κ hκ x B hB => ?_⟩
  have h1 := h ν hcl hco has κ hκ x B hB
  have hB0 : 0 ≤ B := by
    have := hB (onb Y x 0) (onb Y x 0) (onb Y x 0)
    simp only [OrthonormalBasis.norm_eq_one, mul_one] at this
    exact (norm_nonneg _).trans this
  have h2 := mul_nonneg (mul_nonneg hK' hB0) (show 0 ≤ κ ^ (1 / 2 : ℝ) by positivity)
  nlinarith

set_option maxHeartbeats 800000 in
/-- **Lemma (Step 4).** Decay: for closed, co-closed, anti-self-dual `ν` with
`|ν| ≤ C(1+r)^δ`, `δ < 0`, and every `β ∈ (3/4, 1)`, there are `R ≥ 1`, `A` with
`√(fsq ν) ≤ A r^{−2β}` on `{r ≥ R}`.
Proof: `regularized_subsolution` with `B = Crm r⁻³` (`Y.curv_le`), `Y.barrier β`,
`CoreY.barrier_comparison` applied to `v_κ − κ^{1/2}`-type comparison or directly to `v_κ` with
`M = sup v_κ ≤ (sup fsq + 1)^{1/4}` (`κ ≤ 1`), `v_κ → κ^{1/2}` at infinity (use `v_κ − κ^{1/2}` or
let `R₁ → ∞` with the `ε`-slack of `barrier_comparison`), constants independent of `κ`; then
`κ → 0`: `fsq^{1/4} ≤ A r^{−β}`. `r` smooth on the end: `Y.r_smooth`. -/
theorem asd_decay (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2)
    (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (hcoclosed : TauCeti.SmoothForm.codifferential Y.ah.orientation
      (show 1 + 1 + 2 = 4 by norm_num) ν = 0)
    (hasd : TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν = -ν)
    {C δ : ℝ} (hδ : δ < 0)
    (hdecay : ∀ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) ≤
      (C * (1 + Y.ah.r y) ^ δ) ^ 2)
    {β : ℝ} (hβ : β ∈ Ioo (3 / 4 : ℝ) 1) :
    ∃ R A : ℝ, 1 ≤ R ∧ ∀ y, R ≤ Y.ah.r y → Real.sqrt (fsq Y ν y) ≤ A * Y.ah.r y ^ (-2 * β) := by
  obtain ⟨K', hK', hsub⟩ := regularized_subsolution' Y
  have hβ' : β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  obtain ⟨Rb, c, hRb, hc, hbar⟩ := Y.barrier β hβ'
  set R : ℝ := max (max Rb (2 * Y.R₀)) 1 with hR
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR0 : 0 < R := by linarith
  have hRb' : Rb ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
  have hR₀ : 2 * Y.R₀ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
  have hR₀' : Y.R₀ ≤ R := by linarith [Y.R₀_pos]
  set Cr : ℝ := max Y.Crm 0 with hCr
  have hCr0 : 0 ≤ Cr := le_max_right _ _
  set K : ℝ := K' * Cr with hK
  have hK0 : 0 ≤ K := mul_nonneg hK' hCr0
  set M : ℝ := (2 * C ^ 2 + 1) ^ (1 / 4 : ℝ) with hM
  have hM0 : 0 ≤ M := by positivity
  set A : ℝ := max (M * R ^ β) (K * M / (c * R ^ (1 - β))) with hA
  have hRβ : 0 < R ^ (1 - β) := Real.rpow_pos_of_pos hR0 _
  have hRβ' : 0 < R ^ β := Real.rpow_pos_of_pos hR0 _
  have hfM : ∀ y, fsq Y ν y ≤ 2 * C ^ 2 := by
    intro y
    have h1 := hdecay y
    have h2 : (1 + Y.ah.r y) ^ δ ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Y.ah.r_nonneg y]) hδ.le
    have h3 : 0 ≤ (1 + Y.ah.r y) ^ δ := Real.rpow_nonneg (by linarith [Y.ah.r_nonneg y]) _
    have h4 : (C * (1 + Y.ah.r y) ^ δ) ^ 2 ≤ C ^ 2 := by
      rw [mul_pow]
      have : ((1 + Y.ah.r y) ^ δ) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg C]
    have := inner_eq_half_fsq Y ν y
    linarith
  have hsmooth : ∀ κ : ℝ, 0 < κ →
      ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ)) := by
    intro κ hκ y
    have hf := (fsq_contMDiff Y ν) y
    have hpos : fsq Y ν y + κ ^ 2 ≠ 0 := by have := fsq_nonneg Y ν y; positivity
    have : ContDiffAt ℝ ∞ (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ)) (fsq Y ν y) :=
      ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne hpos)
    exact this.comp_contMDiffAt hf
  have hρ : ∀ κ : ℝ, 0 < κ → κ ^ (1 / 2 : ℝ) = (κ ^ 2) ^ (1 / 4 : ℝ) :=
    fun κ hκ => (sqrt_sq_rpow κ hκ.le).symm
  have hgeq : ∀ κ : ℝ, 0 < κ → ∀ y, (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ) ≥ 0 := by
    intro κ hκ y
    rw [hρ κ hκ, ge_iff_le, sub_nonneg]
    exact Real.rpow_le_rpow (by positivity) (by linarith [fsq_nonneg Y ν y]) (by norm_num)
  have key : ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ y, R ≤ Y.ah.r y →
      (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ) ≤ A * Y.ah.r y ^ (-β) := by
    intro κ hκ hκ1
    have hsm2 : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) 2
        (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) :=
      (((hsmooth κ hκ).sub contMDiff_const)).of_le (by norm_num)
    refine barrier_comparison Y (R := R) (c := c) (K := K) (M := M) (A := A) hβ' hR0 hc
      (fun y hy => hbar y (le_trans hRb' hy)) ?_
      (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ))
      (fun y => hgeq κ hκ y) ?_ ?_ ?_ ?_ hK0 ?_ ?_
    · refine (Y.r_smooth.mono ?_).of_le (by norm_num)
      intro y hy
      simp only [mem_setOf_eq] at hy ⊢
      linarith
    · intro y
      have h1 : (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) ≤ M :=
        Real.rpow_le_rpow (by have := fsq_nonneg Y ν y; positivity)
          (by have := hfM y; nlinarith) (by norm_num)
      have : 0 ≤ κ ^ (1 / 2 : ℝ) := by positivity
      linarith
    · exact hsm2.contMDiffOn
    · intro ε hε
      have hc0 : ContinuousAt (fun s : ℝ => (s + κ ^ 2) ^ (1 / 4 : ℝ)) 0 :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
          (continuous_id.add continuous_const).continuousAt
      obtain ⟨δ', hδ', hcl⟩ := Metric.continuousAt_iff.1 hc0 ε hε
      have ht : Tendsto (fun r : ℝ => (1 + r) ^ δ) atTop (nhds 0) := by
        have h1 := tendsto_rpow_neg_atTop (neg_pos.2 hδ)
        rw [neg_neg] at h1
        exact h1.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
      have h2 : Tendsto (fun r : ℝ => 2 * (C * (1 + r) ^ δ) ^ 2) atTop (nhds (2 * (C * 0) ^ 2)) :=
        (tendsto_const_nhds.mul ht).pow 2 |>.const_mul 2
      have h3 : ∀ᶠ r in atTop, 2 * (C * (1 + r) ^ δ) ^ 2 < δ' :=
        h2.eventually (gt_mem_nhds (by simpa using hδ'))
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 h3
      refine ⟨R₁, fun y hy => ?_⟩
      have hfy : fsq Y ν y < δ' := by
        have := hdecay y
        have := inner_eq_half_fsq Y ν y
        have := hR₁ _ hy
        linarith
      have hd := hcl (x := fsq Y ν y) (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (fsq_nonneg Y ν y)]; exact hfy)
      rw [Real.dist_eq, abs_lt] at hd
      simp only [zero_add] at hd
      rw [← hρ κ hκ] at hd
      linarith [hd.2]
    · intro y hy
      have hB : ∀ u v w : TangentSpace 𝓘₄ y,
          ‖(CovariantDerivative.leviCivitaConnection 𝓘₄ Y.ah.Y).curvatureTensor y u v w‖ ≤
            (Cr * Y.ah.r y ^ (-3 : ℝ)) * ‖u‖ * ‖v‖ * ‖w‖ := by
        intro u v w
        have h1 := Y.curv_le y (le_trans hR₀' hy) u v w
        have h2 : Y.Crm * Y.ah.r y ^ (-3 : ℝ) ≤ Cr * Y.ah.r y ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Y.ah.r_nonneg y) _)
        have h3 : 0 ≤ ‖u‖ * ‖v‖ * ‖w‖ := by positivity
        calc _ ≤ Y.Crm * Y.ah.r y ^ (-3 : ℝ) * ‖u‖ * ‖v‖ * ‖w‖ := h1
          _ = (Y.Crm * Y.ah.r y ^ (-3 : ℝ)) * (‖u‖ * ‖v‖ * ‖w‖) := by ring
          _ ≤ (Cr * Y.ah.r y ^ (-3 : ℝ)) * (‖u‖ * ‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_right h2 h3
          _ = _ := by ring
      have hs := hsub ν hclosed hcoclosed hasd κ hκ y _ hB
      have hlap : TauCeti.Manifold.laplaceBeltrami 𝓘₄
          (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) y =
          TauCeti.Manifold.laplaceBeltrami 𝓘₄ (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ)) y := by
        have e : (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) =
            (fun y => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ)) + (fun _ => -κ ^ (1 / 2 : ℝ)) := by
          funext y; simp [sub_eq_add_neg]
        rw [e, TauCeti.Manifold.laplaceBeltrami_add 𝓘₄ ((hsmooth κ hκ).of_le (by norm_num))
          contMDiff_const, TauCeti.Manifold.laplaceBeltrami_const, add_zero]
      rw [hlap]
      have e2 : -K * Y.ah.r y ^ (-3 : ℝ) * ((fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) =
          -K' * (Cr * Y.ah.r y ^ (-3 : ℝ)) * ((fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ)) := by
        rw [hK]; ring
      rw [e2]
      exact hs
    · calc K * M = (K * M / (c * R ^ (1 - β))) * (c * R ^ (1 - β)) := by field_simp
        _ ≤ A * (c * R ^ (1 - β)) := by
            apply mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
        _ = A * c * R ^ (1 - β) := by ring
    · calc M = (M * R ^ β) * R ^ (-β) := by
            rw [mul_assoc, ← Real.rpow_add hR0]; simp
        _ ≤ A * R ^ (-β) := by
            apply mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  refine ⟨R, A ^ 2, hR1, fun y hy => ?_⟩
  have hf0 := fsq_nonneg Y ν y
  have hr0 : 0 < Y.ah.r y := by linarith
  have hlim : Tendsto (fun κ : ℝ => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ) - κ ^ (1 / 2 : ℝ))
      (nhdsWithin 0 (Ioi 0)) (nhds ((fsq Y ν y) ^ (1 / 4 : ℝ))) := by
    have h1 : ContinuousAt (fun κ : ℝ => (fsq Y ν y + κ ^ 2) ^ (1 / 4 : ℝ)) 0 :=
      (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).comp
        (continuous_const.add (continuous_pow 2)).continuousAt
    have h2 : ContinuousAt (fun κ : ℝ => κ ^ (1 / 2 : ℝ)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have h3 := (h1.sub h2).tendsto
    norm_num [Real.zero_rpow] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  have hle : (fsq Y ν y) ^ (1 / 4 : ℝ) ≤ A * Y.ah.r y ^ (-β) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with κ hκ
    exact key κ hκ.1 hκ.2.le y hy
  have hq0 : 0 ≤ (fsq Y ν y) ^ (1 / 4 : ℝ) := by positivity
  have hsq : Real.sqrt (fsq Y ν y) = ((fsq Y ν y) ^ (1 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hf0]
    norm_num
  rw [hsq]
  calc ((fsq Y ν y) ^ (1 / 4 : ℝ)) ^ 2 ≤ (A * Y.ah.r y ^ (-β)) ^ 2 := pow_le_pow_left₀ hq0 hle 2
    _ = A ^ 2 * Y.ah.r y ^ (-2 * β) := by
        rw [mul_pow, ← Real.rpow_natCast (Y.ah.r y ^ (-β)), ← Real.rpow_mul hr0.le]
        congr 2; push_cast; ring


/-- **Lemma (Step 4 → 5).** The decay of `asd_decay` gives `|ν|² ∈ L¹`.
Proof: `alternatingFormInner (ν y) (ν y) = fsq ν y / 2` (frame expansion of the inner product of
2-forms; any positive constant suffices), `CoreY.integrable_sq_of_decay` with `f = √fsq`
(measurable: continuous), bounded on `{r < R}` (compact, `isCompact_r_le`). -/
theorem asd_integrable (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2)
    {R A β : ℝ} (hR : 1 ≤ R) (hβ : 3 < 4 * β)
    (hdec : ∀ y, R ≤ Y.ah.r y → Real.sqrt (fsq Y ν y) ≤ A * Y.ah.r y ^ (-2 * β)) :
    MeasureTheory.Integrable
      (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y))
      (TauCeti.riemannianVolume 𝓘₄ Y.ah.Y) := by
  have hc : Continuous (fun y => Real.sqrt (fsq Y ν y)) := (fsq_continuous Y ν).sqrt
  obtain ⟨B, hB⟩ := (isCompact_r_le Y R).exists_bound_of_continuousOn hc.continuousOn
  have hint := integrable_sq_of_decay Y (f := fun y => Real.sqrt (fsq Y ν y)) hc.measurable hR hβ
    (A := A) (B := B) (R := R)
    (fun y hy => by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact hdec y hy)
    (fun y hy => by
      have := hB y (le_of_lt hy)
      simpa [abs_of_nonneg (Real.sqrt_nonneg _)] using this)
  have hf0 : ∀ y, 0 ≤ fsq Y ν y := fun y => by unfold fsq; positivity
  have : (fun y ↦ TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y)) =
      fun y => (1/2 : ℝ) * (Real.sqrt (fsq Y ν y)) ^ 2 := by
    ext y; rw [inner_eq_half_fsq, Real.sq_sqrt (hf0 y)]; ring
  rw [this]
  exact hint.const_mul _

/-- `asd_liouville` from the lemmas of this file. -/
theorem asd_liouville' (ν : TauCeti.SmoothForm 𝓘₄ Y.ah.Y ℝ 2)
    (hclosed : TauCeti.mextDerivₗ 𝓘₄ 2 ν = 0)
    (hcoclosed : TauCeti.SmoothForm.codifferential Y.ah.orientation
      (show 1 + 1 + 2 = 4 by norm_num) ν = 0)
    (hasd : TauCeti.SmoothForm.hodgeStar Y.ah.orientation (show 2 + 2 = 4 by norm_num) ν = -ν)
    {C δ : ℝ} (hδ : δ < 0)
    (hdecay : ∀ y, TauCeti.alternatingFormInner (TangentSpace 𝓘₄ y) 2 (ν.val y) (ν.val y) ≤
      (C * (1 + Y.ah.r y) ^ δ) ^ 2) :
    ν = 0 := by
  obtain ⟨R, A, hR, hdec⟩ := asd_decay Y ν hclosed hcoclosed hasd hδ hdecay
    (β := 7 / 8) ⟨by norm_num, by norm_num⟩
  exact Y.ah.noL2Harmonic ν hclosed hcoclosed
    (asd_integrable Y ν hR (by norm_num) hdec)

end CoreAsd
end Existence
end EinsteinSmallDiameter
