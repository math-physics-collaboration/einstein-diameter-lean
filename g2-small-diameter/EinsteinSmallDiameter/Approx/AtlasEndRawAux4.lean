import EinsteinSmallDiameter.Approx.AtlasEndRawAux3
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd2

/-!
# Phi1RefReadingEnd3: exact identities along the unwrapped chart and the metric lower bound
Along `ghF` (`x = x₀ + κ ghX3 w`, `ψ = ψ₀ + κ w⁰`): `dx_j(D ghF u) = κ (ghX3 u)_j` and
`θ(D ghF u) = κ u⁰ + γ`, `|γ| ≤ C κ ‖ghX3 u‖` (the circle direction has `θ`-speed exactly `κ`).
Then `g_TN(D ghF u, D ghF u) ≥ c κ² ‖u‖²` on the whole chart ball and, with the exponential closeness `P ≈ g_TN` and
a compactness argument for the bounded part of the end, `end_metric_lowerG`:
`‖D fEndG(w) u‖² ≥ m κ² ‖u‖²` with `m` depending only on `AH`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- the circle direction `e₀ = (1,0,0,0)` of `E4`. -/
noncomputable def e0G : E4 := EuclideanSpace.single 0 1

theorem e0_ofLp0G : e0G.ofLp 0 = 1 := by simp [e0G]

theorem ghX3_e0G : ghX3 e0G = 0 := by
  ext i; fin_cases i <;> simp [ghX3, e0G, PiLp.single_apply] <;> rfl

theorem ghF_lineG (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (w : E4) (t : ℝ) :
    ghF P north x₀ ψ₀ s (w + t • e0G) =
      Complex.exp (Complex.I * ((ghκ P s * t / 4 : ℝ) : ℂ)) • ghF P north x₀ ψ₀ s w := by
  have h3 : ghX3 (w + t • e0G) = ghX3 w := by rw [map_add, map_smul, ghX3_e0G]; simp
  have h0 : (w + t • e0G).ofLp 0 = w.ofLp 0 + t := by
    rw [u1_E4_addG, prc_E4_smul, e0_ofLp0G]; ring
  unfold ghF ghZ
  rw [h3, h0, ← mul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem ghF_dpsiG (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ) (w : E4)
    (hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w) :
    _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w e0G =
      (Complex.I * ((ghκ P s / 4 : ℝ) : ℂ)) • ghF P north x₀ ψ₀ s w := by
  set κ := ghκ P s
  set z := ghF P north x₀ ψ₀ s w
  have hf : HasDerivAt (fun t : ℝ ↦ Complex.I * ((κ * t / 4 : ℝ) : ℂ)) (Complex.I * ((κ / 4 : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ κ * t / 4) (κ * 1 / 4) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul κ).div_const 4
    have h2 := h1.ofReal_comp
    have h3 := h2.const_mul Complex.I
    simpa using h3
  have hc := hf.cexp
  have hg := hc.smul_const z
  have hl : HasDerivAt (fun t : ℝ ↦ w + t • e0G) e0G 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e0G).const_add w
  have hFd : HasFDerivAt (ghF P north x₀ ψ₀ s) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w) (w + (0 : ℝ) • e0G) := by
    simpa using hF.hasFDerivAt
  have hcomp := hFd.comp_hasDerivAt (0 : ℝ) hl
  have hfun : (ghF P north x₀ ψ₀ s ∘ fun t : ℝ ↦ w + t • e0G) =
      fun t : ℝ ↦ Complex.exp (Complex.I * ((κ * t / 4 : ℝ) : ℂ)) • z := by
    funext t; exact ghF_lineG P north x₀ ψ₀ s w t
  rw [hfun] at hcomp
  have := hcomp.unique hg
  rw [this]
  simp

theorem ghF_nhds_xhG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) :
    ∀ᶠ w' in 𝓝 w, ∀ j : Fin 3, xh (ghF P north x₀ ψ₀ s w') j = (x₀ + ghκ P s • ghX3 w') j := by
  have h1 : ∀ᶠ w' in 𝓝 w, w' ∈ ball (0 : E4) 1 := isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw)
  have : ∀ᶠ w' in 𝓝 w, ‖w'‖ < 1 := h1.mono fun w' hw' ↦ by simpa using hw'
  filter_upwards [this] with w' hw' j
  exact u1_ghF_xhG P AH north x₀ ψ₀ s hi h w' hw'.le j

theorem ghF_dxG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (u : E4) (j : Fin 3) :
    dx j (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u) = ghκ P s * (ghX3 u) j := by
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w :=
    ((u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h w hw.le).differentiableAt (by simp))
  have h1 : HasFDerivAt (fun z : C2 => xh z j) (dx j (ghF P north x₀ ψ₀ s w)) (ghF P north x₀ ψ₀ s w) :=
    ((u1_contDiff_xhG j).differentiable (by simp) _).hasFDerivAt
  have h2 := h1.comp w hF.hasFDerivAt
  have h3 : HasFDerivAt (fun w' : E4 => x₀ j + ghκ P s * (ghX3 w') j)
      (ghκ P s • ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3)) w := by
    have := (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3).hasFDerivAt (x := w)).const_smul (ghκ P s)
    exact this.const_add (x₀ j)
  have heq : (fun w' : E4 => x₀ j + ghκ P s * (ghX3 w') j) =ᶠ[𝓝 w]
      ((fun z : C2 => xh z j) ∘ ghF P north x₀ ψ₀ s) := by
    filter_upwards [ghF_nhds_xhG P AH north x₀ ψ₀ s hi h hw] with w' hw'
    simp only [Function.comp, hw' j, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h4 := h2.unique (h3.congr_of_eventuallyEq heq.symm)
  have h5 := congrArg (fun L => L u) h4
  simpa using h5

/-- `θ` is additive and real-homogeneous in the vector. -/
theorem theta_add'G (z v w : C2) : theta z (v + w) = theta z v + theta z w := by
  rw [theta_expand z (v + w), theta_expand z v, theta_expand z w, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← ucoordCLM_apply, ← ucoordCLM_apply, ← ucoordCLM_apply, map_add]
  ring

theorem theta_smul'G (z v : C2) (c : ℝ) : theta z (c • v) = c * theta z v := by
  rw [theta_expand z (c • v), theta_expand z v, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← ucoordCLM_apply, ← ucoordCLM_apply, map_smul]
  simp only [smul_eq_mul]
  ring

theorem theta_circleG (z : C2) (hz : 0 < sqNorm z) (c : ℝ) :
    theta z ((Complex.I * (c : ℂ)) • z) = 4 * c := by
  unfold theta
  have h0 : sqNorm z ≠ 0 := hz.ne'
  rw [div_eq_iff h0]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, sqNorm, Complex.normSq_apply] at *
  ring

theorem theta_sq_leG (z v : C2) (hz : 0 < sqNorm z) : theta z v ^ 2 ≤ 32 * ‖v‖ ^ 2 / sqNorm z := by
  unfold theta
  have h0 : 0 < sqNorm z := hz
  rw [div_pow, div_le_div_iff₀ (by positivity) h0]
  have e1 : ‖v.1‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have e2 : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  set A := (conj z.1 * v.1 + conj z.2 * v.2).im with hA
  have hA1 : |A| ≤ ‖z.1‖ * ‖v‖ + ‖z.2‖ * ‖v‖ := by
    have h1 : |A| ≤ ‖conj z.1 * v.1 + conj z.2 * v.2‖ := Complex.abs_im_le_norm _
    refine h1.trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
    gcongr
  have hz1 : ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 = sqNorm z := by
    simp [sqNorm, Complex.sq_norm]
  have hA2 : A ^ 2 ≤ 2 * sqNorm z * ‖v‖ ^ 2 := by
    have : A ^ 2 = |A| ^ 2 := (sq_abs A).symm
    rw [this]
    calc |A| ^ 2 ≤ ((‖z.1‖ + ‖z.2‖) * ‖v‖) ^ 2 := by
          apply pow_le_pow_left₀ (abs_nonneg _); linarith
      _ = (‖z.1‖ + ‖z.2‖) ^ 2 * ‖v‖ ^ 2 := by ring
      _ ≤ 2 * sqNorm z * ‖v‖ ^ 2 := by
          gcongr; rw [← hz1]; nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
  have hv : 0 ≤ ‖v‖ ^ 2 := by positivity
  nlinarith [mul_nonneg hv h0.le, sq_nonneg A]

theorem ghF_sqNorm_boundsG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ ≤ 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s w) ∧ sqNorm (ghF P north x₀ ψ₀ s w) ≤ 9 / 8 * ‖x₀‖ := by
  have hd := u1_ball_ptG P AH north x₀ ψ₀ s hi h w hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have hc := u1_hcG P AH north x₀ s hi h w hw
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * w.ofLp 0) hc).1
  unfold ghF
  rw [this]
  exact ⟨r1, r2⟩

theorem ghF_theta_exG : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ w : E4, ‖w‖ < 1 → ∀ u : E4, ∃ γ : ℝ,
      theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u) = ghκ P s * u.ofLp 0 + γ ∧
        γ ^ 2 ≤ C₂ ^ 2 * (ghκ P s * ‖ghX3 u‖) ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := ghF_iteratedFDeriv_apply_leG
  refine ⟨7 * C, by positivity, fun P AH north x₀ ψ₀ s hi h w hw u ↦ ?_⟩
  have hF : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) w :=
    ((u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h w hw.le).differentiableAt (by simp))
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hκ := ghκ_posG P h.1
  set κ := ghκ P s with hκdef
  set z := ghF P north x₀ ψ₀ s w with hz
  set u' : E4 := u - u.ofLp 0 • e0G with hu'
  have hudec : u = u.ofLp 0 • e0G + u' := by rw [hu']; abel
  have hlin : _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u =
      u.ofLp 0 • ((Complex.I * ((κ / 4 : ℝ) : ℂ)) • z) + _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u' := by
    conv_lhs => rw [hudec]
    rw [map_add, map_smul, ghF_dpsiG P north x₀ ψ₀ s w hF]
  have hzpos : 0 < sqNorm z := by
    have := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw.le).1; linarith
  refine ⟨theta z (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u'), ?_, ?_⟩
  · rw [hlin, theta_add'G, theta_smul'G, theta_circleG z hzpos]
    ring
  · have hth := theta_sq_leG z (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u') hzpos
    have hu'0 : u'.ofLp 0 = 0 := by
      rw [hu']
      show u.ofLp 0 - (u.ofLp 0 • e0G).ofLp 0 = 0
      rw [prc_E4_smul, e0_ofLp0G]; ring
    have hu'3 : ghX3 u' = ghX3 u := by rw [hu', map_sub, map_smul, ghX3_e0G]; simp
    have hb := hC P AH north x₀ ψ₀ s hi h 1 (by norm_num) w hw.le ![u']
    rw [iteratedFDeriv_one_apply] at hb
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero, hu'0, hu'3, abs_zero, zero_add] at hb
    set e' := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u' with he'
    have ht := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw.le).1
    have hsq : (‖x₀‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖x₀‖ := by
      rw [← Real.sqrt_eq_rpow]; exact Real.sq_sqrt hr0.le
    have hn2 : ‖e'‖ ^ 2 ≤ (C * κ ^ 1 * ‖x₀‖ ^ (1 / 2 : ℝ) * (‖ghX3 u‖ / ‖x₀‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    have hn3 : (C * κ ^ 1 * ‖x₀‖ ^ (1 / 2 : ℝ) * (‖ghX3 u‖ / ‖x₀‖)) ^ 2 =
        C ^ 2 * (κ * ‖ghX3 u‖) ^ 2 / ‖x₀‖ := by
      rw [mul_pow, mul_pow, mul_pow, hsq, div_pow]
      field_simp
    set Q := C ^ 2 * (κ * ‖ghX3 u‖) ^ 2 with hQ
    have hQ0 : 0 ≤ Q := by positivity
    have hn4 : ‖e'‖ ^ 2 ≤ Q := by
      refine hn2.trans ?_
      rw [hn3]
      exact div_le_self hQ0 hr1
    have ht' : 7 / 8 ≤ sqNorm z := by linarith
    calc theta z e' ^ 2 ≤ 32 * ‖e'‖ ^ 2 / sqNorm z := hth
      _ ≤ 32 * Q / (7 / 8) := by
          apply div_le_div₀ (by positivity) (by nlinarith) (by norm_num) ht'
      _ ≤ (7 * C) ^ 2 * (κ * ‖ghX3 u‖) ^ 2 := by
          rw [mul_pow, mul_assoc, ← hQ]
          nlinarith [hQ0]

theorem quad_lbG (V a b γ C₂ : ℝ) (hV1 : 1 / 12 ≤ V) (hV2 : V ≤ 1) (hγ : γ ^ 2 ≤ C₂ ^ 2 * a ^ 2) :
    (a ^ 2 + b ^ 2) / (24 * (1 + C₂ ^ 2)) ≤ V * a ^ 2 + V⁻¹ * (b + γ) ^ 2 := by
  have hV0 : 0 < V := by linarith
  have hVi : 1 ≤ V⁻¹ := one_le_inv_iff₀.2 ⟨hV0, hV2⟩
  have hT : (1 / 12) * a ^ 2 + (b + γ) ^ 2 ≤ V * a ^ 2 + V⁻¹ * (b + γ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hV1 (sq_nonneg a), mul_le_mul_of_nonneg_right hVi (sq_nonneg (b + γ))]
  set T := (1 / 12) * a ^ 2 + (b + γ) ^ 2 with hTdef
  have h1 : (b + γ) ^ 2 ≤ T := by nlinarith [sq_nonneg a]
  have h2 : a ^ 2 ≤ 12 * T := by nlinarith [sq_nonneg (b + γ)]
  have h3 : b ^ 2 ≤ 2 * (b + γ) ^ 2 + 2 * γ ^ 2 := by nlinarith [sq_nonneg (b + 2 * γ)]
  have hC2 : 0 ≤ C₂ ^ 2 := sq_nonneg _
  have hT0 : 0 ≤ T := by positivity
  have h4 : a ^ 2 + b ^ 2 ≤ 24 * (1 + C₂ ^ 2) * T := by
    have : C₂ ^ 2 * a ^ 2 ≤ C₂ ^ 2 * (12 * T) := mul_le_mul_of_nonneg_left h2 hC2
    nlinarith [mul_nonneg hC2 hT0]
  have hpos : 0 < 24 * (1 + C₂ ^ 2) := by positivity
  rw [div_le_iff₀ hpos]
  have : T * (24 * (1 + C₂ ^ 2)) ≤ (V * a ^ 2 + V⁻¹ * (b + γ) ^ 2) * (24 * (1 + C₂ ^ 2)) :=
    mul_le_mul_of_nonneg_right hT hpos.le
  nlinarith

theorem Vfun_boundsG (z : C2) (ht : 35 / 16 ≤ sqNorm z) : 1 / 12 ≤ Vfun z ∧ Vfun z ≤ 1 := by
  have hz : 0 < sqNorm z := by linarith
  unfold Vfun
  have h1 : 2 / sqNorm z ≤ 32 / 35 := by
    rw [div_le_div_iff₀ hz (by norm_num)]; linarith
  have h2 : 0 ≤ 2 / sqNorm z := by positivity
  constructor <;> linarith

theorem sfun_le_twelveG (z : C2) (hz : 35 / 16 ≤ sqNorm z) (k : Fin 4) : sfun k z ≤ 12 := by
  have ht : 0 < sqNorm z := by linarith
  obtain ⟨hV1, hV2⟩ := Vfun_boundsG z hz
  unfold sfun
  split_ifs
  · rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  · linarith

theorem QG_upperG (z : C2) (hz : 35 / 16 ≤ sqNorm z) (x : Fin 4 → ℝ) :
    normSqP GTN z x ≤ 192 * sqNorm z * AHEndAux.eNorm x := by
  have ht : 0 < sqNorm z := by linarith
  rw [QG_eq z ht]
  have hp := parseval z ht x
  set r := fun k : Fin 4 ↦ (∑ a, jacTm z k a * x a) with hr
  have hwP : ∀ k, 0 < wP z k := fun k ↦ by unfold wP; split_ifs <;> positivity
  have hterm : ∀ k, wP z k * r k ^ 2 ≤ AHEndAux.eNorm x := fun k ↦ by
    rw [hp]
    exact Finset.single_le_sum (f := fun k ↦ wP z k * r k ^ 2) (fun j _ ↦ mul_nonneg (hwP j).le (sq_nonneg _))
      (Finset.mem_univ k)
  have hb : ∀ k, r k ^ 2 ≤ 4 * sqNorm z * AHEndAux.eNorm x := fun k ↦ by
    have h1 := hterm k
    have hw : 1 / (4 * sqNorm z) ≤ wP z k := by
      unfold wP
      split_ifs
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      · rw [one_div]
    have h2 : 1 / (4 * sqNorm z) * r k ^ 2 ≤ AHEndAux.eNorm x :=
      (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans h1
    have h3 : r k ^ 2 ≤ 4 * sqNorm z * AHEndAux.eNorm x := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)] at h2
      linarith
    exact h3
  calc ∑ k, sfun k z * (∑ a, jacTm z k a * x a) ^ 2 = ∑ k, sfun k z * r k ^ 2 := rfl
    _ ≤ ∑ k : Fin 4, 12 * (4 * sqNorm z * AHEndAux.eNorm x) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        exact mul_le_mul (sfun_le_twelveG z hz k) (hb k) (sq_nonneg _) (by norm_num)
    _ = 192 * sqNorm z * AHEndAux.eNorm x := by simp; ring

theorem norm_sq_E4G (u : E4) : ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + ‖ghX3 u‖ ^ 2 := by
  rw [prc_E4_norm_sq, u1_normsqG]
  have e0' : (ghX3 u).ofLp 0 = u.ofLp 1 := rfl
  have e1 : (ghX3 u).ofLp 1 = u.ofLp 2 := rfl
  have e2 : (ghX3 u).ofLp 2 = u.ofLp 3 := rfl
  show _ = _ + ((ghX3 u) 0 ^ 2 + (ghX3 u) 1 ^ 2 + (ghX3 u) 2 ^ 2)
  rw [show (ghX3 u) 0 = u.ofLp 1 from e0', show (ghX3 u) 1 = u.ofLp 2 from e1,
    show (ghX3 u) 2 = u.ofLp 3 from e2]
  ring

/-- the model metric along the unwrapped chart: `g_TN(D ghF u, D ghF u) ≥ κ²‖u‖²/(5(1+C₂²))`. -/
theorem end_gtn_lowerG {C₂ : ℝ} (hC₂ : ∀ (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3)
    (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi → ∀ w : E4, ‖w‖ < 1 → ∀ u : E4, ∃ γ : ℝ,
      theta (ghF P north x₀ ψ₀ s w) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u) = ghκ P s * u.ofLp 0 + γ ∧
        γ ^ 2 ≤ C₂ ^ 2 * (ghκ P s * ‖ghX3 u‖) ^ 2)
    (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {w : E4} (hw : ‖w‖ < 1) (u : E4) :
    ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2)) ≤
      normSqP GTN (ghF P north x₀ ψ₀ s w)
        (fun a ↦ ucoord a (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) w u)) := by
  have hR := AH.two_lt_R₁
  have hr4 : 5 / 2 < ‖x₀‖ := by have := h.2.1; linarith
  have ht := (ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw.le).1
  have ht' : 35 / 16 ≤ sqNorm (ghF P north x₀ ψ₀ s w) := by linarith
  have hzpos : 0 < sqNorm (ghF P north x₀ ψ₀ s w) := by linarith
  obtain ⟨γ, hγ1, hγ2⟩ := hC₂ P AH north x₀ ψ₀ s hi h w hw u
  rw [gtn_quad_eq _ hzpos, hγ1, ghF_dxG P AH north x₀ ψ₀ s hi h hw u 0, ghF_dxG P AH north x₀ ψ₀ s hi h hw u 1,
    ghF_dxG P AH north x₀ ψ₀ s hi h hw u 2]
  obtain ⟨hV1, hV2⟩ := Vfun_boundsG _ ht'
  have hq := quad_lbG (Vfun (ghF P north x₀ ψ₀ s w)) (ghκ P s * ‖ghX3 u‖) (ghκ P s * u.ofLp 0) γ C₂ hV1 hV2 hγ2
  have e1 : (ghκ P s * ‖ghX3 u‖) ^ 2 + (ghκ P s * u.ofLp 0) ^ 2 = ghκ P s ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sq_E4G u]; ring
  rw [e1] at hq
  refine hq.trans (le_of_eq ?_)
  have e2 : (ghκ P s * ‖ghX3 u‖) ^ 2 = ghκ P s ^ 2 * ((ghX3 u) 0 ^ 2 + (ghX3 u) 1 ^ 2 + (ghX3 u) 2 ^ 2) := by
    rw [mul_pow, ← u1_normsqG]
  rw [e2]
  ring

theorem exists_t1G (C0 c : ℝ) (hc : 0 < c) : ∃ t₁ : ℝ, 4 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ t → max C0 0 * Real.exp (-c * t) * t ≤ 1 := by
  refine ⟨max 4 (2 * max C0 0 / c ^ 2 + 1), le_max_left _ _, fun t ht ↦ ?_⟩
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht
  have ht2 : 2 * max C0 0 / c ^ 2 + 1 ≤ t := (le_max_right _ _).trans ht
  have tpos : 0 < t := by linarith
  have hct : 0 ≤ c * t := by positivity
  have hexp := Real.quadratic_le_exp_of_nonneg hct
  have hmax : 0 ≤ max C0 0 := le_max_right _ _
  have h1 : Real.exp (-c * t) * ((c * t) ^ 2 / 2) ≤ 1 := by
    have : Real.exp (-c * t) * Real.exp (c * t) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-c * t) * ((c * t) ^ 2 / 2) ≤ Real.exp (-c * t) * Real.exp (c * t) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          nlinarith [sq_nonneg (c * t)]
      _ = 1 := this
  have h2 : 2 * max C0 0 ≤ c ^ 2 * t := by
    have := mul_le_mul_of_nonneg_left (show 2 * max C0 0 / c ^ 2 ≤ t from by linarith) (sq_nonneg c)
    rw [mul_div_cancel₀ _ (by positivity)] at this
    exact this
  have hE : Real.exp (-c * t) * t ^ 2 * c ^ 2 ≤ 2 := by nlinarith [h1]
  calc max C0 0 * Real.exp (-c * t) * t = (max C0 0 * Real.exp (-c * t) * t ^ 2) / t := by field_simp
    _ ≤ 1 := by
        rw [div_le_one tpos]
        have h5 : max C0 0 * (Real.exp (-c * t) * t ^ 2) * c ^ 2 ≤ max C0 0 * 2 := by
          have := mul_le_mul_of_nonneg_left hE hmax
          nlinarith
        have h6 : (max C0 0 * Real.exp (-c * t) * t ^ 2) * c ^ 2 ≤ t * c ^ 2 := by nlinarith
        exact le_of_mul_le_mul_right h6 (by positivity)

theorem end_metric_lowerG (AH : AtiyahHitchinData) :
    ∃ m : ℝ, 0 < m ∧ ∀ (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ), GHPtG P AH north x₀ s hi →
      ∀ p ∈ ball (0 : E7) 1, ∀ u : E4,
        m * ghκ P s ^ 2 * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p)) u‖ ^ 2 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := ghF_theta_exG
  obtain ⟨t₁, ht₁4, ht₁⟩ := exists_t1G (AH.C 0) AH.c AH.c_pos
  have hR := AH.two_lt_R₁
  obtain ⟨l, hl, hlow⟩ := pullMetric_lower_compact AH (35 * AH.R₁ / 32) t₁ (by linarith)
  have hK : 0 < 24 * (1 + C₂ ^ 2) := by positivity
  set m := min (1 / (48 * (1 + C₂ ^ 2))) (l / (4608 * t₁ * (1 + C₂ ^ 2))) with hm
  have ht1pos' : 0 < t₁ := by linarith
  have hm0 : 0 < m := lt_min (by positivity) (by positivity)
  refine ⟨m, hm0, fun P north x₀ ψ₀ s hi h p hp u ↦ ?_⟩
  have hv1 : ‖p‖ < 1 := by simpa using hp
  have hw : ‖wProj p‖ < 1 := lt_of_le_of_lt (prc_wProj_norm_le p) hv1
  have hnorm : ‖(mfderiv 𝓘₄ 𝓘₄ (fEndG P AH north x₀ ψ₀ s) (wProj p)) u‖ ^ 2 =
      normSqP (pullMetric AH.endMap) (ghF P north x₀ ψ₀ s (wProj p))
        (fun a ↦ ucoord a (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p) u)) := by
    rw [fEnd_mfderivG P AH north x₀ ψ₀ s hi h hp]
    exact endMap_norm_sq AH (ghF P north x₀ ψ₀ s (wProj p)) (_root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p) u)
  rw [hnorm]
  set z := ghF P north x₀ ψ₀ s (wProj p) with hz
  set e : C2 := _root_.fderiv ℝ (ghF P north x₀ ψ₀ s) (wProj p) u with he
  have hG := end_gtn_lowerG hC₂ P AH north x₀ ψ₀ s hi h hw u
  rw [← hz, ← he] at hG
  have hbd := ghF_sqNorm_boundsG P AH north x₀ ψ₀ s hi h hw.le
  rw [← hz] at hbd
  have hr2 := h.2.1
  have ht4 : 35 * AH.R₁ / 32 ≤ sqNorm z := by linarith [hbd.1]
  have htpos : 0 < sqNorm z := by linarith
  have hκ2 : 0 ≤ ghκ P s ^ 2 * ‖u‖ ^ 2 := by positivity
  by_cases hbig : t₁ ≤ sqNorm z
  · -- exponentially close to the model
    have hz4 : 4 ≤ sqNorm z := ht₁4.trans hbig
    have hclose := AH.metric_close 0 z (by linarith)
    rw [norm_iteratedFDeriv_zero] at hclose
    have hent : ∀ a b, |pullMetric AH.endMap z a b - GTN z a b| ≤ AH.C 0 * Real.exp (-AH.c * sqNorm z) := by
      intro a b
      have := (norm_le_pi_norm ((pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a) b).trans
        (norm_le_pi_norm (pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)) a)
      have h2 : |pullMetric AH.endMap z a b - GTN z a b| ≤
          ‖pullMetric AH.endMap z - fun a b ↦ gTN z (basis a) (basis b)‖ := by
        simpa [GTN] using this
      exact h2.trans hclose
    have hεt : AH.C 0 * Real.exp (-AH.c * sqNorm z) * sqNorm z ≤ 1 :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left (AH.C 0) 0) (Real.exp_pos _).le)
        htpos.le).trans (ht₁ _ hbig)
    have hhalf := metric_ge_half (GTN z) (pullMetric AH.endMap z) (sqNorm z) hz4
      (fun x ↦ QG_lower z hz4 x) _ hent hεt (fun a ↦ ucoord a e)
    have hQ : QF (GTN z) (fun a ↦ ucoord a e) = normSqP GTN z (fun a ↦ ucoord a e) := rfl
    have hQP : QF (pullMetric AH.endMap z) (fun a ↦ ucoord a e) =
        normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := rfl
    rw [hQ, hQP] at hhalf
    have hm1 : m ≤ 1 / (48 * (1 + C₂ ^ 2)) := min_le_left _ _
    calc m * ghκ P s ^ 2 * ‖u‖ ^ 2 = m * (ghκ P s ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ 1 / (48 * (1 + C₂ ^ 2)) * (ghκ P s ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hm1 hκ2
      _ = (ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2))) / 2 := by field_simp; ring
      _ ≤ normSqP GTN z (fun a ↦ ucoord a e) / 2 := by linarith
      _ ≤ _ := hhalf
  · push Not at hbig
    have hz3 : 35 / 16 ≤ sqNorm z := by
      have : 35 * AH.R₁ / 32 ≥ 35 / 16 := by linarith
      linarith
    have hP := hlow z ht4 hbig.le (fun a ↦ ucoord a e)
    have hU := QG_upperG z hz3 (fun a ↦ ucoord a e)
    have ht1pos : 0 < t₁ := by linarith
    have hm2 : m ≤ l / (4608 * t₁ * (1 + C₂ ^ 2)) := min_le_right _ _
    have hGt : normSqP GTN z (fun a ↦ ucoord a e) ≤ 192 * t₁ * AHEndAux.eNorm (fun a ↦ ucoord a e) := by
      refine hU.trans ?_
      have := eNorm_nonneg (fun a ↦ ucoord a e)
      nlinarith
    have hlg : l * normSqP GTN z (fun a ↦ ucoord a e) ≤
        192 * t₁ * normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
      have h1 := mul_le_mul_of_nonneg_left hP (show 0 ≤ 192 * t₁ by positivity)
      have h2 := mul_le_mul_of_nonneg_left hGt hl.le
      nlinarith
    have hlg' : l / (192 * t₁) * normSqP GTN z (fun a ↦ ucoord a e) ≤
        normSqP (pullMetric AH.endMap) z (fun a ↦ ucoord a e) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    calc m * ghκ P s ^ 2 * ‖u‖ ^ 2 = m * (ghκ P s ^ 2 * ‖u‖ ^ 2) := by ring
      _ ≤ l / (4608 * t₁ * (1 + C₂ ^ 2)) * (ghκ P s ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_right hm2 hκ2
      _ = l / (192 * t₁) * (ghκ P s ^ 2 * ‖u‖ ^ 2 / (24 * (1 + C₂ ^ 2))) := by field_simp; ring
      _ ≤ l / (192 * t₁) * normSqP GTN z (fun a ↦ ucoord a e) := by
          apply mul_le_mul_of_nonneg_left hG (by positivity)
      _ ≤ _ := hlg'

end Phi1RR2
end Approx
end EinsteinSmallDiameter
