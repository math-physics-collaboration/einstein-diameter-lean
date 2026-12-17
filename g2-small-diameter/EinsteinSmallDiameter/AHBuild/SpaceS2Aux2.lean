import EinsteinSmallDiameter.AHBuild.Metric
import EinsteinSmallDiameter.AHBuild.Stereo
import EinsteinSmallDiameter.AHBuild.MuSmooth
import EinsteinSmallDiameter.AHBuild.Landen
import EinsteinSmallDiameter.AHBuild.Equivariance
import EinsteinSmallDiameter.AHBuild.Frame
import EinsteinSmallDiameter.AHClassical.ModelLeaves
import EinsteinSmallDiameter.AHClassical.CoeffLeaves
import EinsteinSmallDiameter.AHClassical.CoeffC4Aux1
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lemma S2, part 2: the radial function on `E4`, the cut-off `ρ = χ ∘ r`, and its differential

Everything here is stated for functions on `E4` (`rE4 = rOfMu ∘ muOfS ∘ Sinv`, the radial function of
`Fields.lean` read on `E4`; `paramE4`; `gField`), so that it can be imported by `Space.lean`.

* `hcut t = smoothTransition (t − 4) · t`: smooth, `0` for `t ≤ 4`, `t` for `t ≥ 5`, bounded derivative;
* `rhoE4 = hcut ∘ rE4` is `C^∞` at every point of `Yset` (constant `0` near the bolt `{μ = 0}`, where
  `r = π`; a composition of smooth maps where `μ > 0`);
* `rhoE4_fderiv_sq_le`: `(dρ_y v)² ≤ K g_y(v, v)` on `Yset`, from the E4-level facts on the parametrization
  (surjectivity onto `{r > π}`, surjective differential, `param^* g = gT`) and `b²/t² ≥ 1 − π/4` for `t ≥ 4`.
-/

open scoped ContDiff Manifold Topology
open Filter EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel
  EinsteinSmallDiameter.AHClassical

namespace EinsteinSmallDiameter.AHBuild.SpaceS2Aux2

/-! ### The radial function on `E4` and the parametrization (copies of `FieldsPAux1`) -/

/-- The radial function read on `E4`: `rE4 y = rOfMu (μ (Sinv y))` (`rY y = rE4 (toE4 y)` by definition). -/
noncomputable def rE4 (y : E4) : ℝ := rOfMu (muOfS (Sinv y))

/-- Membership in `Yset` is the determinant inequality. -/
theorem mem_Yset_iff {y : E4} : y ∈ Yset ↔ -1 / (3 * Real.sqrt 6) < mdet (Sinv y) := Iff.rfl

/-- `μ (Sinv y) ∈ [0, 1)` on `Yset`. -/
theorem mu_mem {y : E4} (hy : y ∈ Yset) : muOfS (Sinv y) ∈ Set.Ico 0 1 :=
  muOfS_mem_Ico (onS4_Sinv y).1 (onS4_Sinv y).2.1 (onS4_Sinv y).2.2 hy

/-- `R(z)` as an element of `SO(3)` for `z ≠ 0`. -/
noncomputable def rzSO3 {z : C2} (hz : 0 < sqNorm z) : SO3 :=
  ⟨Rz z, EinsteinSmallDiameter.AHClassical.ModelLeaves.Rz_mem hz⟩

theorem ofSO3_rzSO3 {z : C2} (hz : 0 < sqNorm z) : ofSO3 (rzSO3 hz) = RzM z := rfl

theorem PhiZ_eq_cjg (z : C2) : PhiZ z = cjg (RzM z) (LamK1 (k1OfT (sqNorm z))) := by
  unfold PhiZ cjg
  rfl

theorem k1_sq_lt_one {z : C2} (hz : Real.pi < sqNorm z) : k1OfT (sqNorm z) ^ 2 < 1 := by
  obtain ⟨h0, h1⟩ := k1OfT_mem hz
  nlinarith

theorem onS4_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : OnS4 (PhiZ z) := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  have h := onS4_conj (rzSO3 hz0) (onS4_LamK1 (k1 := k1OfT (sqNorm z))
    (le_of_lt (lt_trans (k1_sq_lt_one hz) (by norm_num))))
  rw [ofSO3_rzSO3] at h
  rw [PhiZ_eq_cjg]
  exact h

theorem mdet_PhiZ {z : C2} (hz : Real.pi < sqNorm z) :
    mdet (PhiZ z) = lamTop (k1OfT (sqNorm z) ^ 2) ^ 3 - lamTop (k1OfT (sqNorm z) ^ 2) / 2 := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  rw [PhiZ_eq_cjg, ← ofSO3_rzSO3 hz0, mdet_cjg (isOrth_ofSO3 _), mdet_LamK1]

/-- `x³ − x/2 > −1/(3√6)` for `x > 1/√6`. -/
theorem cubic_gt {x : ℝ} (hx : 1 / Real.sqrt 6 < x) : -1 / (3 * Real.sqrt 6) < x ^ 3 - x / 2 := by
  have h6 : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  set s := 1 / Real.sqrt 6 with hsdef
  have hs0 : 0 < s := by positivity
  have hs2 : s ^ 2 = 1 / 6 := by
    rw [hsdef, div_pow, hs]; norm_num
  have hb : -1 / (3 * Real.sqrt 6) = -(2 * s ^ 3) := by
    rw [hsdef]; field_simp; nlinarith [hs]
  rw [hb]
  have : x ^ 3 - x / 2 + 2 * s ^ 3 = (x - s) ^ 2 * (x + 2 * s) := by
    have : x / 2 = 3 * s ^ 2 * x := by rw [hs2]; ring
    rw [this]; ring
  have hp : 0 < (x - s) ^ 2 * (x + 2 * s) := by
    apply mul_pos
    · exact pow_pos (by linarith) 2
    · linarith
  linarith

theorem mdet_PhiZ_gt {z : C2} (hz : Real.pi < sqNorm z) :
    -1 / (3 * Real.sqrt 6) < mdet (PhiZ z) := by
  rw [mdet_PhiZ hz]
  exact cubic_gt (lamTop_gt (k1_sq_lt_one hz))

theorem Sinv_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : Sinv (paramE4 z) = PhiZ z := by
  unfold paramE4
  exact Sinv_stereo_of_mdet_ne (onS4_PhiZ hz) (ne_of_gt (mdet_PhiZ_gt hz))

/-- `paramE4 z ∈ Yset` for `|z|² > π` (lemma F0b, E4 form). -/
theorem paramE4_mem' {z : C2} (hz : Real.pi < sqNorm z) : paramE4 z ∈ Yset := by
  rw [mem_Yset_iff, Sinv_paramE4 hz]
  exact mdet_PhiZ_gt hz

theorem muOfS_PhiZ {z : C2} (hz : Real.pi < sqNorm z) : muOfS (PhiZ z) = k1OfT (sqNorm z) ^ 2 := by
  have hz0 : 0 < sqNorm z := lt_trans Real.pi_pos hz
  rw [PhiZ_eq_cjg, ← ofSO3_rzSO3 hz0, muOfS_cjg (isOrth_ofSO3 _), muOfS_LamK1 (k1_sq_lt_one hz)]

/-- `r ∘ param = |z|²` on `E4` (lemma P3, E4 form). -/
theorem rE4_paramE4 {z : C2} (hz : Real.pi < sqNorm z) : rE4 (paramE4 z) = sqNorm z := by
  unfold rE4
  rw [Sinv_paramE4 hz, muOfS_PhiZ hz]
  exact rOfMu_k1OfT_sq hz

/-! ### Regularity of `rE4` -/

theorem rOfMu_eq : rOfMu = fun μ => 2 * (1 + Real.sqrt μ) * Kmu μ := by
  funext μ
  unfold rOfMu
  rfl

theorem rOfMu_continuousAt {μ : ℝ} (h : μ < 1) : ContinuousAt rOfMu μ := by
  rw [rOfMu_eq]
  have hK : ContinuousAt Kmu μ := (Kmu_contDiffOn.continuousOn).continuousAt (Iio_mem_nhds h)
  exact (continuousAt_const.mul (continuousAt_const.add Real.continuous_sqrt.continuousAt)).mul hK

theorem rOfMu_contDiffAt {μ : ℝ} (h0 : 0 < μ) (h : μ < 1) : ContDiffAt ℝ ∞ rOfMu μ := by
  rw [rOfMu_eq]
  have hK : ContDiffAt ℝ ∞ Kmu μ := Kmu_contDiffOn.contDiffAt (Iio_mem_nhds h)
  exact (contDiffAt_const.mul (contDiffAt_const.add (Real.contDiffAt_sqrt h0.ne'))).mul hK

theorem muSinv_contDiffAt {y : E4} (hy : y ∈ Yset) :
    ContDiffAt ℝ ∞ (fun y' => muOfS (Sinv y')) y :=
  (muOfS_contDiffAt hy).comp y contDiff_Sinv.contDiffAt

theorem rE4_continuousAt {y : E4} (hy : y ∈ Yset) : ContinuousAt rE4 y :=
  ContinuousAt.comp (g := rOfMu) (f := fun y' => muOfS (Sinv y'))
    (rOfMu_continuousAt (mu_mem hy).2) (muSinv_contDiffAt hy).continuousAt

theorem rE4_contDiffAt {y : E4} (hy : y ∈ Yset) (h0 : 0 < muOfS (Sinv y)) : ContDiffAt ℝ ∞ rE4 y :=
  (rOfMu_contDiffAt h0 (mu_mem hy).2).comp y (muSinv_contDiffAt hy)

/-- On `Yset`, `r ≥ π`, with `μ > 0` as soon as `r ≠ π`... in the form used: `μ = 0` gives `r = π`. -/
theorem rE4_of_mu_zero {y : E4} (h : muOfS (Sinv y) = 0) : rE4 y = Real.pi := by
  unfold rE4
  rw [h, rOfMu_zero]

/-! ### The cut-off `hcut` -/

/-- `hcut t = smoothTransition (t − 4) · t`. -/
noncomputable def hcut (t : ℝ) : ℝ := Real.smoothTransition (t - 4) * t

theorem hcut_contDiff : ContDiff ℝ ∞ hcut :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_id.sub contDiff_const)).mul contDiff_id

theorem hcut_eq_zero {t : ℝ} (ht : t ≤ 4) : hcut t = 0 := by
  simp [hcut, Real.smoothTransition.zero_of_nonpos (by linarith : t - 4 ≤ 0)]

theorem hcut_eq_self {t : ℝ} (ht : 5 ≤ t) : hcut t = t := by
  simp [hcut, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t - 4)]

theorem hcut_deriv_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, |deriv hcut t| ≤ B := by
  have hc : Continuous (deriv hcut) := hcut_contDiff.continuous_deriv (by simp)
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc : IsCompact (Set.Icc (3 : ℝ) 6)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B₀ 1, le_max_of_le_right zero_le_one, fun t => ?_⟩
  rcases lt_or_ge t 3 with h | h
  · have he : hcut =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds (show t < 4 by linarith)] with s hs using hcut_eq_zero hs.le
    rw [he.deriv_eq, deriv_const, abs_zero]
    exact le_max_of_le_right zero_le_one
  rcases le_or_gt t 6 with h' | h'
  · have := hB₀ t ⟨h, h'⟩
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · have he : hcut =ᶠ[𝓝 t] id := by
      filter_upwards [Ioi_mem_nhds (show (5 : ℝ) < t by linarith)] with s hs using hcut_eq_self hs.le
    rw [he.deriv_eq, deriv_id, abs_one]
    exact le_max_right _ _

theorem hcut_tendsto : Tendsto hcut atTop atTop :=
  tendsto_id.congr' ((eventually_ge_atTop 5).mono fun _ ht => (hcut_eq_self ht).symm)

/-! ### `ρ = hcut ∘ r` on `E4` -/

/-- `ρ = hcut ∘ rE4`. -/
noncomputable def rhoE4 (y : E4) : ℝ := hcut (rE4 y)

/-- Near a point with `r < 4`, `ρ` vanishes. -/
theorem rhoE4_eventually_zero {y : E4} (hy : y ∈ Yset) (h4 : rE4 y < 4) :
    rhoE4 =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
  filter_upwards [(rE4_continuousAt hy).eventually (Iio_mem_nhds h4)] with y' hy'
  exact hcut_eq_zero (le_of_lt hy')

theorem rhoE4_contDiffAt {y : E4} (hy : y ∈ Yset) : ContDiffAt ℝ ∞ rhoE4 y := by
  rcases (mu_mem hy).1.eq_or_lt with h | h
  · have h4 : rE4 y < 4 := by
      rw [rE4_of_mu_zero h.symm]; linarith [Real.pi_lt_d2]
    exact contDiffAt_const.congr_of_eventuallyEq (rhoE4_eventually_zero hy h4)
  · exact hcut_contDiff.contDiffAt.comp y (rE4_contDiffAt hy h)

/-! ### The bound `dt² ≤ C g` for `t ≥ 4` (copy of `AHL2.GeomLeavesE2Aux1`) -/

theorem basic {t : ℝ} (ht : 4 ≤ t) :
    0 < Eof t ∧ Eof t ≤ Real.pi / 2 ∧ 1 / 2 ≤ t - 2 * Eof t ∧ 0 < qOf t ∧
      1 / 2 ≤ 2 * Eof t - qOf t * t := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hq, -, hE, -, -⟩ := CoeffLeaves.coeff_ineq hp
  have h1 := coeffC4_Eof_le t
  have h2 := ET_sub_qT_ge_quarter (t := t) ht
  change 1 / 4 ≤ Eof t - qOf t * t / 2 at h2
  refine ⟨hE, h1, ?_, hq, by linarith⟩
  linarith [Real.pi_lt_d2]

theorem bSq_lower {t : ℝ} (ht : 4 ≤ t) : (1 - Real.pi / 4) * t ^ 2 ≤ bSqT t := by
  have hp : Real.pi < t := by linarith [Real.pi_lt_d2]
  obtain ⟨hE, hE2, h3, hq, h5⟩ := basic ht
  obtain ⟨-, -, -, -, h6⟩ := CoeffLeaves.coeff_ineq hp
  have h6' : 0 < 2 * Eof t - qOf t * t := by linarith
  have hqt : 0 < qOf t * t := by positivity
  unfold bSqT bSq
  rw [le_div_iff₀ h6']
  have h7 : 0 < t - 2 * Eof t := by linarith
  have : (1 - Real.pi / 4) * t ^ 2 ≤ t * (t - 2 * Eof t) := by
    have e1 : t * (t - Real.pi) ≤ t * (t - 2 * Eof t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : 0 ≤ Real.pi * t * (t - 4) := by
      have := Real.pi_pos
      exact mul_nonneg (by positivity) (by linarith)
    nlinarith
  calc (1 - Real.pi / 4) * t ^ 2 * (2 * Eof t - qOf t * t)
      ≤ t * (t - 2 * Eof t) * (2 * Eof t) := by
        apply mul_le_mul this (by linarith) h6'.le (by positivity)
    _ = _ := by ring

/-- `dt(v)² ≤ C₀ gT(v, v)` for `|z|² ≥ 4`, `C₀ = 1/(1 − π/4)`. -/
theorem dtF_sq_le {z : C2} (hz : 4 ≤ sqNorm z) (v : C2) :
    dtF z v ^ 2 ≤ 1 / (1 - Real.pi / 4) * gT z v v := by
  have hpi := Real.pi_lt_d2
  have hpos : 0 < 1 - Real.pi / 4 := by linarith
  have hz0 : 0 < sqNorm z := by linarith
  have hp : Real.pi < sqNorm z := by linarith
  obtain ⟨ha0, hb0, hc0, -⟩ := CoeffLeaves.coeff_products hp
  have hb := bSq_lower hz
  have h : bSqT (sqNorm z) / sqNorm z ^ 2 * (dtF z v * dtF z v) ≤ gT z v v := by
    simp only [gT, classicalMetric]
    change _ ≤ bSqT (sqNorm z) / sqNorm z ^ 2 * (dtF z v * dtF z v) +
      aSqT (sqNorm z) * (sigma1 z v * sigma1 z v) +
      bSqT (sqNorm z) * (sigma2 z v * sigma2 z v) + cSqT (sqNorm z) * (sigma3 z v * sigma3 z v)
    nlinarith [mul_self_nonneg (sigma1 z v), mul_self_nonneg (sigma2 z v),
      mul_self_nonneg (sigma3 z v),
      mul_nonneg ha0.le (mul_self_nonneg (sigma1 z v)), mul_nonneg hb0.le (mul_self_nonneg (sigma2 z v)),
      mul_nonneg hc0.le (mul_self_nonneg (sigma3 z v))]
  have h2 : (1 - Real.pi / 4) ≤ bSqT (sqNorm z) / sqNorm z ^ 2 := by
    rw [le_div_iff₀ (by positivity)]; exact hb
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos]
  nlinarith [mul_self_nonneg (dtF z v), mul_le_mul_of_nonneg_right h2 (mul_self_nonneg (dtF z v))]

/-! ### The differential bound on `E4` -/

/-- `gField y v v ≥ 0` on `Yset` (lemma M3). -/
theorem gField_nonneg {y : E4} (hy : y ∈ Yset) (v : E4) : 0 ≤ gField y v v := by
  by_cases hv : v = 0
  · subst hv; simp
  · exact (bilY_pos (show AHY from (⟨y, hy⟩ : ↥Yset)) v hv).le

/-- The derivative of `ρ ∘ param` at a principal `z`: `d(ρ ∘ param)_z = hcut'(|z|²) dt`. -/
theorem fderiv_rhoE4_paramE4 {z : C2} (hz : Real.pi < sqNorm z)
    (hdiff : DifferentiableAt ℝ paramE4 z) (w : C2) :
    fderiv ℝ rhoE4 (paramE4 z) (fderiv ℝ paramE4 z w) = deriv hcut (sqNorm z) * dtF z w := by
  have hρ : DifferentiableAt ℝ rhoE4 (paramE4 z) :=
    (rhoE4_contDiffAt (paramE4_mem' hz)).differentiableAt (by simp)
  have h1 : HasFDerivAt (rhoE4 ∘ paramE4) ((fderiv ℝ rhoE4 (paramE4 z)).comp (fderiv ℝ paramE4 z)) z :=
    hρ.hasFDerivAt.comp z hdiff.hasFDerivAt
  obtain ⟨hs, hs'⟩ := hasFDerivAt_sqNorm' z
  have hh : HasDerivAt hcut (deriv hcut (sqNorm z)) (sqNorm z) :=
    (hcut_contDiff.differentiable (by simp) _).hasDerivAt
  have h2 : HasFDerivAt (hcut ∘ sqNorm) (deriv hcut (sqNorm z) • fderiv ℝ sqNorm z) z :=
    hh.comp_hasFDerivAt z hs
  have hU : {z' : C2 | Real.pi < sqNorm z'} ∈ 𝓝 z :=
    (isOpen_lt continuous_const AHEndAux.sqNorm_cont).mem_nhds hz
  have heq : rhoE4 ∘ paramE4 =ᶠ[𝓝 z] hcut ∘ sqNorm := by
    filter_upwards [hU] with z' hz'
    simp only [Function.comp_apply, rhoE4, rE4_paramE4 hz']
  have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
  have := congrArg (fun L => L w) h3
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at this
  rw [this, hs' w]

/-- **The differential bound on `E4`.** Given the E4-level facts on the parametrization, there is `K ≥ 0`
with `(dρ_y v)² ≤ K g_y(v, v)` for all `y ∈ Yset`, `v ∈ E4`. -/
theorem rhoE4_fderiv_sq_le
    (hsurj : ∀ y ∈ Yset, Real.pi < rE4 y → ∃ z, Real.pi < sqNorm z ∧ paramE4 z = y)
    (hdiff : ∀ z, Real.pi < sqNorm z → DifferentiableAt ℝ paramE4 z)
    (hD : ∀ z, Real.pi < sqNorm z → Function.Surjective (fderiv ℝ paramE4 z))
    (hmet : ∀ z, Real.pi < sqNorm z → ∀ w,
      gField (paramE4 z) (fderiv ℝ paramE4 z w) (fderiv ℝ paramE4 z w) = gT z w w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ Yset, ∀ v : E4, (fderiv ℝ rhoE4 y v) ^ 2 ≤ K * gField y v v := by
  obtain ⟨B, hB0, hB⟩ := hcut_deriv_bound
  have hpi := Real.pi_lt_d2
  have hC0 : 0 < 1 / (1 - Real.pi / 4) := by
    have : 0 < 1 - Real.pi / 4 := by linarith
    positivity
  refine ⟨B ^ 2 * (1 / (1 - Real.pi / 4)), by positivity, fun y hy v => ?_⟩
  rcases lt_or_ge (rE4 y) 4 with h4 | h4
  · rw [(rhoE4_eventually_zero hy h4).fderiv_eq]
    simp only [fderiv_const_apply, zero_apply, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (by positivity) (gField_nonneg hy v)
  · obtain ⟨z, hz, rfl⟩ := hsurj y hy (by linarith)
    obtain ⟨w, rfl⟩ := hD z hz v
    have ht : 4 ≤ sqNorm z := by rw [← rE4_paramE4 hz]; exact h4
    rw [fderiv_rhoE4_paramE4 hz (hdiff z hz), hmet z hz]
    have hd := dtF_sq_le ht w
    have hb : deriv hcut (sqNorm z) ^ 2 ≤ B ^ 2 := by
      have := hB (sqNorm z)
      nlinarith [abs_nonneg (deriv hcut (sqNorm z)), sq_abs (deriv hcut (sqNorm z))]
    rw [mul_pow]
    calc deriv hcut (sqNorm z) ^ 2 * dtF z w ^ 2
        ≤ B ^ 2 * (1 / (1 - Real.pi / 4) * gT z w w) :=
          mul_le_mul hb hd (sq_nonneg _) (sq_nonneg _)
      _ = B ^ 2 * (1 / (1 - Real.pi / 4)) * gT z w w := by ring

end EinsteinSmallDiameter.AHBuild.SpaceS2Aux2
