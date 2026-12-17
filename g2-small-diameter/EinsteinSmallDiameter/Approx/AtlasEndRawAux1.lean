import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# Lemmas of the unwrapped end chart

`endChartU_propsG`, `norm_ghX0G`, `ghZ_centreG` (split off `PointRefCharts.lean` to avoid an import cycle: the definitions are in
`PointRefChartsBase.lean`, the proofs are developed in `PointRefChartsAux*.lean`).
-/

open scoped ContDiff Manifold
open Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel
open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- (A2′) The atlas variant of `GHPt`: `R₁ < (7/8)·(5/4)R₁` is all that is used of the lower radius; the Dirac margin is
`|x₀| ± x₀³ ≥ |x₀|/2` as in `AEndPt`. -/
def GHPtG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ) : Prop :=
  0 < s ∧ 5 / 4 * AH.R₁ < ‖x₀‖ ∧ s ≤ P.gs * ‖x₀‖ ∧ P.gs * ‖x₀‖ ≤ hi ∧
    ‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2)



theorem u1_normsqG (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_three]

theorem u1_abs_leG (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have := EuclideanSpace.norm_eq x
  simpa using (EuclideanSpace.norm_eq x ▸ (PiLp.norm_apply_le x i))

theorem u1_x2_leG (x : E3) : |x 2| ≤ ‖x‖ := u1_abs_leG x 2

theorem u1_div_reG (u v a : ℝ) (ha : a ≠ 0) :
    (((⟨u, v⟩ : ℂ) / (2 * (a : ℂ))).re = u / (2 * a)) ∧ (((⟨u, v⟩ : ℂ) / (2 * (a : ℂ))).im = v / (2 * a)) := by
  have h : (2 * (a : ℂ)) = ((2 * a : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  constructor
  · rw [Complex.div_ofReal_re]
  · rw [Complex.div_ofReal_im]

theorem u1_hopfN_specG (x : E3) (h : 0 < ‖x‖ + x 2) :
    sqNorm (ghHopf true x) = ‖x‖ ∧ xh (ghHopf true x) 0 = x 0 ∧ xh (ghHopf true x) 1 = x 1 ∧
      xh (ghHopf true x) 2 = x 2 := by
  have hn := u1_normsqG x
  set a := Real.sqrt ((‖x‖ + x 2) / 2) with ha
  have ha2 : a ^ 2 = (‖x‖ + x 2) / 2 := Real.sq_sqrt (by linarith)
  have hapos : 0 < a := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hre, him⟩ := u1_div_reG (x 0) (x 1) a hapos.ne'
  have hxy : x 0 ^ 2 + x 1 ^ 2 = 2 * a ^ 2 * (‖x‖ - x 2) := by rw [ha2]; nlinarith
  have hnorm2 : Complex.normSq ((⟨x 0, x 1⟩ : ℂ) / (2 * (a : ℂ))) = (‖x‖ - x 2) / 2 := by
    rw [Complex.normSq_apply, hre, him]
    field_simp
    nlinarith
  simp only [ghHopf, if_true, sqNorm, xh, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.normSq_ofReal,
    hnorm2, ← ha]
  set z2 : ℂ := (⟨x 0, x 1⟩ : ℂ) / (2 * (a : ℂ)) with hz2
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hre, him]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hre, him]
    field_simp
    ring
  · change a * a - (‖x‖ - x 2) / 2 = x 2
    nlinarith

theorem u1_hopfS_specG (x : E3) (h : 0 < ‖x‖ - x 2) :
    sqNorm (ghHopf false x) = ‖x‖ ∧ xh (ghHopf false x) 0 = x 0 ∧ xh (ghHopf false x) 1 = x 1 ∧
      xh (ghHopf false x) 2 = x 2 := by
  have hn := u1_normsqG x
  set a := Real.sqrt ((‖x‖ - x 2) / 2) with ha
  have ha2 : a ^ 2 = (‖x‖ - x 2) / 2 := Real.sq_sqrt (by linarith)
  have hapos : 0 < a := Real.sqrt_pos.2 (by linarith)
  obtain ⟨hre, him⟩ := u1_div_reG (x 0) (-x 1) a hapos.ne'
  have hxy : x 0 ^ 2 + x 1 ^ 2 = 2 * a ^ 2 * (‖x‖ + x 2) := by rw [ha2]; nlinarith
  have hnorm2 : Complex.normSq ((⟨x 0, -x 1⟩ : ℂ) / (2 * (a : ℂ))) = (‖x‖ + x 2) / 2 := by
    rw [Complex.normSq_apply, hre, him]
    field_simp
    nlinarith
  simp only [ghHopf, Bool.false_eq_true, if_false, sqNorm, xh, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.normSq_ofReal, hnorm2, ← ha]
  set z1 : ℂ := (⟨x 0, -x 1⟩ : ℂ) / (2 * (a : ℂ)) with hz1
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hre, him]
    field_simp
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, hre, him]
    field_simp
    ring
  · change (‖x‖ + x 2) / 2 - a * a = x 2
    nlinarith

theorem u1_phase_normSqG (α : ℝ) : Complex.normSq (Complex.exp (α * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

theorem u1_xh_phaseG (α : ℝ) (z : C2) : xh (Complex.exp (α * Complex.I) • z) = xh z := by
  have hu := u1_phase_normSqG α
  ext i
  fin_cases i
  · simp [xh]
    linear_combination (z.1.re * z.2.re + z.1.im * z.2.im) * Real.cos_sq_add_sin_sq α
  · simp [xh]
    linear_combination (-(z.1.re * z.2.im) + z.1.im * z.2.re) * Real.cos_sq_add_sin_sq α
  · simp [xh, Complex.normSq_mul, hu]

theorem u1_sqNorm_phaseG (α : ℝ) (z : C2) : sqNorm (Complex.exp (α * Complex.I) • z) = sqNorm z := by
  simp [sqNorm, Complex.normSq_mul, u1_phase_normSqG]

theorem u1_sqNorm_nonnegG (z : C2) : 0 ≤ sqNorm z :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem u1_ghZ_specG (north : Bool) (x : E3) (ψ : ℝ)
    (h : if north then 0 < ‖x‖ + x 2 else 0 < ‖x‖ - x 2) :
    sqNorm (ghZ north x ψ) = ‖x‖ ∧ ghX0 (ghZ north x ψ) = x := by
  have e1 : ghZ north x ψ = Complex.exp (((ψ / 4 : ℝ) : ℂ) * Complex.I) • ghHopf north x := by
    unfold ghZ; rw [mul_comm]
  have hsp : sqNorm (ghHopf north x) = ‖x‖ ∧ xh (ghHopf north x) 0 = x 0 ∧ xh (ghHopf north x) 1 = x 1 ∧
      xh (ghHopf north x) 2 = x 2 := by
    cases north
    · exact u1_hopfS_specG x (by simpa using h)
    · exact u1_hopfN_specG x (by simpa using h)
  rw [e1, u1_sqNorm_phaseG]
  refine ⟨hsp.1, ?_⟩
  unfold ghX0
  rw [u1_xh_phaseG]
  ext i
  fin_cases i
  · exact hsp.2.1
  · exact hsp.2.2.1
  · exact hsp.2.2.2

theorem u1_norm_ghX0G (z : C2) : ‖ghX0 z‖ = sqNorm z := by
  have h1 := u1_normsqG (ghX0 z)
  have h2 : ‖ghX0 z‖ ^ 2 = sqNorm z ^ 2 := by
    rw [h1]
    simp only [ghX0, sqNorm, xh, Complex.normSq_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (u1_sqNorm_nonnegG z) two_ne_zero).1 h2

theorem u1_exp_mul_conjG (α : ℝ) : Complex.exp (α * Complex.I) * (starRingEnd ℂ) (Complex.exp (α * Complex.I)) = 1 := by
  rw [Complex.mul_conj, u1_phase_normSqG]; simp

theorem u1_exists_northG (z : C2) (x : E3) (h0 : xh z 0 = x 0) (h1 : xh z 1 = x 1) (h2 : xh z 2 = x 2)
    (hs : sqNorm z = ‖x‖) (h : 0 < ‖x‖ + x 2) :
    ∃ α : ℝ, z = Complex.exp (α * Complex.I) • ghHopf true x := by
  set a := Real.sqrt ((‖x‖ + x 2) / 2) with ha
  have ha2 : a ^ 2 = (‖x‖ + x 2) / 2 := Real.sq_sqrt (by linarith)
  have hapos : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hx2 : Complex.normSq z.1 - Complex.normSq z.2 = x 2 := by simpa [xh] using h2
  have hp2 : Complex.normSq z.1 = a ^ 2 := by
    unfold sqNorm at hs; rw [ha2]; linarith
  have hpn : ‖z.1‖ = a := by
    have : ‖z.1‖ ^ 2 = a ^ 2 := by rw [← Complex.normSq_eq_norm_sq]; exact hp2
    exact (pow_left_inj₀ (norm_nonneg _) hapos.le two_ne_zero).1 this
  set u : ℂ := Complex.exp (((Complex.arg z.1 : ℝ) : ℂ) * Complex.I) with hu
  have hp : z.1 = (a : ℂ) * u := by
    have := Complex.norm_mul_exp_arg_mul_I z.1
    rw [hpn] at this; exact this.symm
  have hq : z.2 * (starRingEnd ℂ) z.1 = (⟨x 0, x 1⟩ : ℂ) / 2 := by
    apply Complex.ext
    · simp [Complex.mul_re] ; simp [xh, Complex.mul_re] at h0; linarith
    · simp [Complex.mul_im] ; simp [xh, Complex.mul_im] at h1; linarith
  have hcu : (starRingEnd ℂ) z.1 * u = (a : ℂ) := by
    rw [hp]; simp only [map_mul, Complex.conj_ofReal]
    have := u1_exp_mul_conjG (Complex.arg z.1)
    rw [← hu] at this
    calc (a : ℂ) * (starRingEnd ℂ) u * u = a * (u * (starRingEnd ℂ) u) := by ring
      _ = a := by rw [this, mul_one]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  refine ⟨Complex.arg z.1, ?_⟩
  have hH : ghHopf true x = ((a : ℂ), (⟨x 0, x 1⟩ : ℂ) / (2 * (a : ℂ))) := by
    simp [ghHopf, ha]
  rw [hH]
  simp only [Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp only; rw [mul_comm]; exact hp
  · simp only
    have : z.2 * a = (⟨x 0, x 1⟩ : ℂ) / 2 * u := by
      rw [← hcu, ← mul_assoc, hq]
    field_simp
    linear_combination 2 * this

theorem u1_exists_southG (z : C2) (x : E3) (h0 : xh z 0 = x 0) (h1 : xh z 1 = x 1) (h2 : xh z 2 = x 2)
    (hs : sqNorm z = ‖x‖) (h : 0 < ‖x‖ - x 2) :
    ∃ α : ℝ, z = Complex.exp (α * Complex.I) • ghHopf false x := by
  set a := Real.sqrt ((‖x‖ - x 2) / 2) with ha
  have ha2 : a ^ 2 = (‖x‖ - x 2) / 2 := Real.sq_sqrt (by linarith)
  have hapos : 0 < a := Real.sqrt_pos.2 (by linarith)
  have hx2 : Complex.normSq z.1 - Complex.normSq z.2 = x 2 := by simpa [xh] using h2
  have hp2 : Complex.normSq z.2 = a ^ 2 := by
    unfold sqNorm at hs; rw [ha2]; linarith
  have hpn : ‖z.2‖ = a := by
    have : ‖z.2‖ ^ 2 = a ^ 2 := by rw [← Complex.normSq_eq_norm_sq]; exact hp2
    exact (pow_left_inj₀ (norm_nonneg _) hapos.le two_ne_zero).1 this
  set u : ℂ := Complex.exp (((Complex.arg z.2 : ℝ) : ℂ) * Complex.I) with hu
  have hp : z.2 = (a : ℂ) * u := by
    have := Complex.norm_mul_exp_arg_mul_I z.2
    rw [hpn] at this; exact this.symm
  have hq : z.1 * (starRingEnd ℂ) z.2 = (⟨x 0, -x 1⟩ : ℂ) / 2 := by
    apply Complex.ext
    · simp [Complex.mul_re] ; simp [xh, Complex.mul_re] at h0; linarith
    · simp [Complex.mul_im] ; simp [xh, Complex.mul_im] at h1; linarith
  have hcu : (starRingEnd ℂ) z.2 * u = (a : ℂ) := by
    rw [hp]; simp only [map_mul, Complex.conj_ofReal]
    have := u1_exp_mul_conjG (Complex.arg z.2)
    rw [← hu] at this
    calc (a : ℂ) * (starRingEnd ℂ) u * u = a * (u * (starRingEnd ℂ) u) := by ring
      _ = a := by rw [this, mul_one]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast hapos.ne'
  refine ⟨Complex.arg z.2, ?_⟩
  have hH : ghHopf false x = ((⟨x 0, -x 1⟩ : ℂ) / (2 * (a : ℂ)), (a : ℂ)) := by
    simp [ghHopf, ha]
  rw [hH]
  simp only [Prod.smul_mk, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · simp only
    have : z.1 * a = (⟨x 0, -x 1⟩ : ℂ) / 2 * u := by
      rw [← hcu, ← mul_assoc, hq]
    field_simp
    linear_combination 2 * this
  · simp only; rw [mul_comm]; exact hp

theorem u1_ghZ_centreG (z : C2) (hz : 0 < sqNorm z) : ghZ (ghN0 z) (ghX0 z) (ghψ0 z) = z := by
  have hx : 0 < ‖ghX0 z‖ := by rw [u1_norm_ghX0G]; exact hz
  have hs : sqNorm z = ‖ghX0 z‖ := (u1_norm_ghX0G z).symm
  have hex : ∃ ψ : ℝ, ghZ (ghN0 z) (ghX0 z) ψ = z := by
    have e : ∀ (n : Bool) (α : ℝ), ghZ n (ghX0 z) (4 * α) = Complex.exp (α * Complex.I) • ghHopf n (ghX0 z) := by
      intro n α; unfold ghZ
      congr 2
      push_cast; ring
    have hn := ghN0_spec z
    by_cases hb : ghN0 z = true
    · rw [hb] at hn ⊢
      simp only [if_true] at hn
      obtain ⟨α, hα⟩ := u1_exists_northG z (ghX0 z) rfl rfl rfl hs (by linarith)
      exact ⟨4 * α, by rw [e]; exact hα.symm⟩
    · have hb' : ghN0 z = false := by simpa using hb
      rw [hb'] at hn ⊢
      simp only [Bool.false_eq_true, if_false] at hn
      obtain ⟨α, hα⟩ := u1_exists_southG z (ghX0 z) rfl rfl rfl hs (by linarith)
      exact ⟨4 * α, by rw [e]; exact hα.symm⟩
  unfold ghψ0
  rw [dif_pos hex]
  exact hex.choose_spec



theorem u1_ghX3_norm_leG (w : E4) : ‖ghX3 w‖ ≤ ‖w‖ := by
  have h1 := prc_E4_norm_sq w
  have h2 := u1_normsqG (ghX3 w)
  have e0G : (ghX3 w).ofLp 0 = w.ofLp 1 := rfl
  have e1 : (ghX3 w).ofLp 1 = w.ofLp 2 := rfl
  have e2 : (ghX3 w).ofLp 2 = w.ofLp 3 := rfl
  rw [e0G, e1, e2] at h2
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [h2, h1]
  simp [Fin.sum_univ_four]
  nlinarith [sq_nonneg (w.ofLp 0)]

theorem u1_regionG (north : Bool) (x₀ x : E3) (hx0 : ‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2))
    (hd : ‖x - x₀‖ ≤ ‖x₀‖ / 8) :
    7 / 8 * ‖x₀‖ ≤ ‖x‖ ∧ ‖x‖ ≤ 9 / 8 * ‖x₀‖ ∧
      (if north then 1 / 4 * ‖x₀‖ ≤ ‖x‖ + x 2 else 1 / 4 * ‖x₀‖ ≤ ‖x‖ - x 2) := by
  have h1 : ‖x₀‖ - ‖x‖ ≤ ‖x - x₀‖ := by
    have := norm_sub_norm_le x₀ x
    rwa [norm_sub_rev] at this
  have h2 : ‖x‖ - ‖x₀‖ ≤ ‖x - x₀‖ := norm_sub_norm_le x x₀
  have h3 : |x 2 - x₀ 2| ≤ ‖x - x₀‖ := by
    have := u1_abs_leG (x - x₀) 2
    simpa using this
  refine ⟨by linarith, by linarith, ?_⟩
  have h4 := abs_le.1 h3
  split_ifs at hx0 ⊢ <;> linarith [h4.1, h4.2]

theorem u1_ball_ptG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) :
    ‖(x₀ + ghκ P s • ghX3 w) - x₀‖ ≤ ‖x₀‖ / 8 := by
  obtain ⟨hs, -, hsle, -, -⟩ := h
  have hg := P.gs_pos
  have hκ : ghκ P s ≤ ‖x₀‖ / 8 := by
    unfold ghκ
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hκ0 : 0 ≤ ghκ P s := by unfold ghκ; positivity
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hκ0]
  calc ghκ P s * ‖ghX3 w‖ ≤ ghκ P s * 1 := by
        apply mul_le_mul_of_nonneg_left _ hκ0
        exact (u1_ghX3_norm_leG w).trans hw
    _ ≤ ‖x₀‖ / 8 := by linarith

theorem u1_gh_ballG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (v : E7) (hv : v ∈ Metric.ball (0 : E7) 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ∧ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ≤ 9 / 8 * ‖x₀‖ := by
  have hv1 : ‖v‖ < 1 := by simpa using hv
  have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
  have hd := u1_ball_ptG P AH north x₀ ψ₀ s hi h (wProj v) hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have hc : if north then 0 < ‖x₀ + ghκ P s • ghX3 (wProj v)‖ + (x₀ + ghκ P s • ghX3 (wProj v)) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 (wProj v)‖ - (x₀ + ghκ P s • ghX3 (wProj v)) 2 := by
    have : 0 < ‖x₀‖ := by have := h.2.1; have := AH.two_lt_R₁; linarith
    split_ifs at r3 ⊢ <;> linarith
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * (wProj v).ofLp 0) hc).1
  unfold ghF
  rw [this]
  exact ⟨r1, r2⟩



theorem u1_mk_eqG (a b : ℝ) : (⟨a, b⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
  apply Complex.ext <;> simp

theorem u1_contDiff_coordG (i : Fin 3) : ContDiff ℝ ∞ (fun x : E3 => x i) :=
  (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).contDiff

theorem u1_contDiffAt_hopfG (north : Bool) (x : E3)
    (h : if north then 0 < ‖x‖ + x 2 else 0 < ‖x‖ - x 2) : ContDiffAt ℝ ∞ (ghHopf north) x := by
  have hx : x ≠ 0 := by
    intro h0; subst h0; split_ifs at h <;> simp at h
  have hn : ContDiffAt ℝ ∞ (fun y : E3 => ‖y‖) x := contDiffAt_norm ℝ hx
  have c0 := (u1_contDiff_coordG 0).contDiffAt (x := x)
  have c1 := (u1_contDiff_coordG 1).contDiffAt (x := x)
  have c2 := (u1_contDiff_coordG 2).contDiffAt (x := x)
  have ofR : ∀ f : E3 → ℝ, ContDiffAt ℝ ∞ f x → ContDiffAt ℝ ∞ (fun y => ((f y : ℝ) : ℂ)) x :=
    fun f hf => Complex.ofRealCLM.contDiff.contDiffAt.comp x hf
  have mk : ContDiffAt ℝ ∞ (fun y : E3 => (⟨y 0, y 1⟩ : ℂ)) x := by
    simp only [u1_mk_eqG]
    exact (ofR _ c0).add ((ofR _ c1).mul contDiffAt_const)
  have mk' : ContDiffAt ℝ ∞ (fun y : E3 => (⟨y 0, -y 1⟩ : ℂ)) x := by
    simp only [u1_mk_eqG]
    exact (ofR _ c0).add ((ofR _ c1.neg).mul contDiffAt_const)
  cases north
  · simp only [Bool.false_eq_true, if_false] at h
    have hg : ContDiffAt ℝ ∞ (fun y : E3 => Real.sqrt ((‖y‖ - y 2) / 2)) x :=
      ((hn.sub c2).div_const 2).sqrt (by have := h; positivity)
    have hgc := ofR _ hg
    have hne : (2 * (Real.sqrt ((‖x‖ - x 2) / 2) : ℂ)) ≠ 0 := by
      have : 0 < Real.sqrt ((‖x‖ - x 2) / 2) := Real.sqrt_pos.2 (by linarith)
      exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    unfold ghHopf
    simp only [Bool.false_eq_true, if_false]
    refine ContDiffAt.prodMk ?_ hgc
    simp only [div_eq_mul_inv]
    exact mk'.mul ((contDiffAt_const.mul hgc).inv hne)
  · simp only [if_true] at h
    have hg : ContDiffAt ℝ ∞ (fun y : E3 => Real.sqrt ((‖y‖ + y 2) / 2)) x :=
      ((hn.add c2).div_const 2).sqrt (by have := h; positivity)
    have hgc := ofR _ hg
    have hne : (2 * (Real.sqrt ((‖x‖ + x 2) / 2) : ℂ)) ≠ 0 := by
      have : 0 < Real.sqrt ((‖x‖ + x 2) / 2) := Real.sqrt_pos.2 (by linarith)
      exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
    unfold ghHopf
    simp only [if_true]
    refine ContDiffAt.prodMk hgc ?_
    simp only [div_eq_mul_inv]
    exact mk.mul ((contDiffAt_const.mul hgc).inv hne)

theorem u1_contDiff_coord4G (i : Fin 4) : ContDiff ℝ ∞ (fun w : E4 => w.ofLp i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff

theorem u1_contDiffAt_ghFG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) :
    ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) w := by
  have hd := u1_ball_ptG P AH north x₀ ψ₀ s hi h w hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have hc : if north then 0 < ‖x₀ + ghκ P s • ghX3 w‖ + (x₀ + ghκ P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 w‖ - (x₀ + ghκ P s • ghX3 w) 2 := by
    have : 0 < ‖x₀‖ := by have := h.2.1; have := AH.two_lt_R₁; linarith
    split_ifs at r3 ⊢ <;> linarith
  have hH : ContDiffAt ℝ ∞ (fun w : E4 => ghHopf north (x₀ + ghκ P s • ghX3 w)) w :=
    (u1_contDiffAt_hopfG north _ hc).comp w
      ((contDiffAt_const.add ((ghX3.contDiff.const_smul (ghκ P s)).contDiffAt)))
  have hp : ContDiff ℝ ∞ (fun w : E4 => Complex.exp (Complex.I * (((ψ₀ + ghκ P s * w.ofLp 0) / 4 : ℝ) : ℂ))) := by
    apply Complex.contDiff_exp.comp
    apply contDiff_const.mul
    apply Complex.ofRealCLM.contDiff.comp
    exact (contDiff_const.add (contDiff_const.mul (u1_contDiff_coord4G 0))).div_const 4
  exact hp.contDiffAt.smul hH




theorem u1_contDiff_xhG (j : Fin 3) : ContDiff ℝ ∞ (fun z : C2 => xh z j) := by
  have h1 : ContDiff ℝ ∞ (fun z : C2 => z.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun z : C2 => z.2) := contDiff_snd
  have c2 : ContDiff ℝ ∞ (fun z : C2 => (starRingEnd ℂ) z.2) := Complex.conjCLE.contDiff.comp h2
  have n1 : ∀ w : C2 → ℂ, ContDiff ℝ ∞ w → ContDiff ℝ ∞ (fun z => Complex.normSq (w z)) := by
    intro w hw
    have : (fun z => Complex.normSq (w z)) = fun z => (w z).re * (w z).re + (w z).im * (w z).im := by
      funext z; simp [Complex.normSq_apply]
    rw [this]
    exact ((Complex.reCLM.contDiff.comp hw).mul (Complex.reCLM.contDiff.comp hw)).add
      ((Complex.imCLM.contDiff.comp hw).mul (Complex.imCLM.contDiff.comp hw))
  fin_cases j
  · simp only [xh]; show ContDiff ℝ ∞ (fun z : C2 => 2 * (z.1 * (starRingEnd ℂ) z.2).re)
    exact contDiff_const.mul (Complex.reCLM.contDiff.comp (h1.mul c2))
  · simp only [xh]; show ContDiff ℝ ∞ (fun z : C2 => -2 * (z.1 * (starRingEnd ℂ) z.2).im)
    exact contDiff_const.mul (Complex.imCLM.contDiff.comp (h1.mul c2))
  · simp only [xh]; show ContDiff ℝ ∞ (fun z : C2 => Complex.normSq z.1 - Complex.normSq z.2)
    exact (n1 _ h1).sub (n1 _ h2)

theorem u1_ghX0_applyG (z : C2) (j : Fin 3) : ghX0 z j = xh z j := by
  fin_cases j <;> rfl

theorem u1_hcG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) :
    if north then 0 < ‖x₀ + ghκ P s • ghX3 w‖ + (x₀ + ghκ P s • ghX3 w) 2
      else 0 < ‖x₀ + ghκ P s • ghX3 w‖ - (x₀ + ghκ P s • ghX3 w) 2 := by
  have hd := u1_ball_ptG P AH north x₀ 0 s hi h w hw
  obtain ⟨r1, r2, r3⟩ := u1_regionG north x₀ _ h.2.2.2.2 hd
  have : 0 < ‖x₀‖ := by have := h.2.1; have := AH.two_lt_R₁; linarith
  split_ifs at r3 ⊢ <;> linarith

theorem u1_ghF_xhG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (w : E4) (hw : ‖w‖ ≤ 1) (j : Fin 3) :
    xh (ghF P north x₀ ψ₀ s w) j = (x₀ + ghκ P s • ghX3 w) j := by
  have := (u1_ghZ_specG north _ (ψ₀ + ghκ P s * w.ofLp 0) (u1_hcG P AH north x₀ s hi h w hw)).2
  rw [← u1_ghX0_applyG]
  unfold ghF
  rw [this]

theorem u1_ghF_neG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) : ghHopf north x₀ ≠ 0 := by
  intro h0
  have hc := u1_hcG P AH north x₀ s hi h 0 (by simp)
  simp only [map_zero, smul_zero, add_zero] at hc
  have := (u1_ghZ_specG north x₀ ψ₀ hc).1
  have e : ghZ north x₀ ψ₀ = 0 := by unfold ghZ; rw [h0]; simp
  rw [e] at this
  have h2 : 0 < ‖x₀‖ := by have := h.2.1; have := AH.two_lt_R₁; linarith
  simp [sqNorm] at this
  linarith

theorem u1_injDerivG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) : Function.Injective (fderiv ℝ (ghF P north x₀ ψ₀ s) 0) := by
  have hF : ContDiffAt ℝ ∞ (ghF P north x₀ ψ₀ s) 0 := u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h 0 (by simp)
  have hFd : DifferentiableAt ℝ (ghF P north x₀ ψ₀ s) 0 := hF.differentiableAt (by simp)
  have hκ : 0 < ghκ P s := by
    have := P.gs_pos; have := h.1; unfold ghκ; positivity
  rw [injective_iff_map_eq_zero]
  intro w hw
  -- step 1
  have hx3 : ∀ j : Fin 3, (ghX3 w) j = 0 := by
    intro j
    have heq : (fun w' => xh (ghF P north x₀ ψ₀ s w') j) =ᶠ[nhds (0 : E4)]
        (fun w' => x₀ j + ghκ P s * (ghX3 w') j) := by
      filter_upwards [Metric.ball_mem_nhds (0 : E4) one_pos] with w' hw'
      have hw'1 : ‖w'‖ ≤ 1 := by simpa using hw'.out.le
      rw [u1_ghF_xhG P AH north x₀ ψ₀ s hi h w' hw'1 j]
      simp
    have h1 : HasFDerivAt (fun w' => xh (ghF P north x₀ ψ₀ s w') j)
        ((fderiv ℝ (fun z : C2 => xh z j) (ghF P north x₀ ψ₀ s 0)).comp (fderiv ℝ (ghF P north x₀ ψ₀ s) 0)) 0 :=
      ((u1_contDiff_xhG j).differentiable (by simp) _).hasFDerivAt.comp (0 : E4) hFd.hasFDerivAt
    have h2 : HasFDerivAt (fun w' : E4 => x₀ j + ghκ P s * (ghX3 w') j)
        (ghκ P s • ((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3)) 0 := by
      have := (((EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp ghX3).hasFDerivAt (x := (0 : E4))).const_smul (ghκ P s)
      exact this.const_add (x₀ j)
    have h3 := h1.unique (h2.congr_of_eventuallyEq heq)
    have h4 := congrArg (fun L => L w) h3
    simp only [ContinuousLinearMap.comp_apply, hw, map_zero, ContinuousLinearMap.smul_apply,
      smul_eq_mul] at h4
    have h5 : ghκ P s * (ghX3 w) j = 0 := by simpa using h4.symm
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact absurd h6 hκ.ne'
    · exact h6
  -- step 2
  have hx3' : ghX3 w = 0 := by ext j; exact hx3 j
  have hline : ∀ t : ℝ, ghF P north x₀ ψ₀ s (t • w) =
      Complex.exp (Complex.I * (((ψ₀ + ghκ P s * (t * w.ofLp 0)) / 4 : ℝ) : ℂ)) • ghHopf north x₀ := by
    intro t
    unfold ghF ghZ
    rw [prc_E4_smul]
    simp only [map_smul, hx3', smul_zero, add_zero]
  have h1 : HasDerivAt (fun t : ℝ => ghF P north x₀ ψ₀ s (t • w)) (fderiv ℝ (ghF P north x₀ ψ₀ s) 0 w) 0 := by
    have := hFd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) ((hasDerivAt_id (0 : ℝ)).smul_const w) (by simp)
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => ghF P north x₀ ψ₀ s (t • w))
      ((Complex.exp (Complex.I * (((ψ₀ + ghκ P s * (0 * w.ofLp 0)) / 4 : ℝ) : ℂ))
        * (Complex.I * ((ghκ P s * w.ofLp 0 / 4 : ℝ) : ℂ))) • ghHopf north x₀) 0 := by
    have hr : HasDerivAt (fun t : ℝ => (ψ₀ + ghκ P s * (t * w.ofLp 0)) / 4) (ghκ P s * w.ofLp 0 / 4) 0 := by
      have := ((((hasDerivAt_id (0 : ℝ)).mul_const (w.ofLp 0)).const_mul (ghκ P s)).const_add ψ₀).div_const 4
      simpa using this
    have hc := (hr.ofReal_comp.const_mul Complex.I).cexp
    have := hc.smul_const (ghHopf north x₀)
    simp only [hline]
    exact this
  have h3 := h1.unique h2
  rw [hw] at h3
  have h0 := h3.symm
  rcases smul_eq_zero.1 h0 with h6 | h6
  · rcases mul_eq_zero.1 h6 with h7 | h7
    · exact absurd h7 (Complex.exp_ne_zero _)
    · rcases mul_eq_zero.1 h7 with h8 | h8
      · exact absurd h8 Complex.I_ne_zero
      · have h9 : ghκ P s * w.ofLp 0 / 4 = 0 := by exact_mod_cast h8
        have : w.ofLp 0 = 0 := by
          rcases mul_eq_zero.1 (by linarith : ghκ P s * w.ofLp 0 = 0) with h10 | h10
          · exact absurd h10 hκ.ne'
          · exact h10
        refine PiLp.ext (p := 2) (fun i => ?_)
        fin_cases i
        · exact this
        · exact hx3 0
        · exact hx3 1
        · exact hx3 2
  · exact absurd h6 (u1_ghF_neG P AH north x₀ ψ₀ s hi h)




theorem u1_end_R1G (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (v : E7) (hv : v ∈ Metric.ball (0 : E7) 1) :
    AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (wProj v)) := by
  have := (u1_gh_ballG P AH north x₀ ψ₀ s hi h v hv).1
  have h1 := h.2.1
  have h2 := AH.two_lt_R₁
  linarith

theorem u1_endChartU_propsG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ : ℝ)
    {s : ℝ} (h : GHPtG P AH north x₀ s (P.gs * ‖x₀‖)) :
    endChartU P AH n₀ north x₀ ψ₀ s 0 = (n₀, AH.endMap (ghZ north x₀ ψ₀)) ∧
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ (endChartU P AH n₀ north x₀ ψ₀ s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (endChartU P AH n₀ north x₀ ψ₀ s) 0).IsInvertible := by
  have hF : ∀ w : E4, ‖w‖ ≤ 1 → ContMDiffAt 𝓘₄ 𝓘(ℝ, C2) ∞ (ghF P north x₀ ψ₀ s) w := fun w hw =>
    (u1_contDiffAt_ghFG P AH north x₀ ψ₀ s _ h w hw).contMDiffAt
  have hcomp : ∀ v ∈ Metric.ball (0 : E7) 1,
      ContMDiffAt 𝓘₄ 𝓘₄ ∞ (fun w => AH.endMap (ghF P north x₀ ψ₀ s w)) (wProj v) := by
    intro v hv
    have hv1 : ‖v‖ < 1 := by simpa using hv
    have hw : ‖wProj v‖ ≤ 1 := (prc_wProj_norm_le v).trans hv1.le
    exact (endMap_contMDiffAt' AH (u1_end_R1G P AH north x₀ ψ₀ s _ h v hv)).comp (wProj v) (hF _ hw)
  have hz0 : (0 : E4).ofLp 0 = 0 := rfl
  refine ⟨by simp [endChartU, rawChart, ghF, hz0], ?_, ?_⟩
  · intro v hv
    exact (rawChart_contMDiffAt AH n₀ (chartT P n₀ s) _ v (hcomp v hv)).contMDiffWithinAt
  · have h0 : (0 : E7) ∈ Metric.ball (0 : E7) 1 := Metric.mem_ball_self one_pos
    have hz1 := u1_end_R1G P AH north x₀ ψ₀ s _ h 0 h0
    have hs : 0 < s := h.1
    refine rawChart_isInvertible AH n₀ (chartT P n₀ s) _ 0 (hcomp 0 h0) (chartT_inj P n₀ hs.ne') ?_
    have hw0 : wProj (0 : E7) = 0 := map_zero _
    have hz1' : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s (0 : E4)) := by rw [hw0] at hz1; exact hz1
    refine prc_isInvertible_of_injective (E := E4) _ ?_
    rw [hw0]
    have hFd : MDifferentiableAt 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) 0 := (hF 0 (by simp)).mdifferentiableAt (by simp)
    have hcomp' := mfderiv_comp (I := 𝓘₄) (I' := 𝓘(ℝ, C2)) (I'' := 𝓘₄) (0 : E4)
      ((endMap_contMDiffAt' AH hz1').mdifferentiableAt (by simp)) hFd
    have hd : mfderiv 𝓘₄ 𝓘(ℝ, C2) (ghF P north x₀ ψ₀ s) 0 = fderiv ℝ (ghF P north x₀ ψ₀ s) 0 := mfderiv_eq_fderiv
    have h3 : (mfderiv 𝓘₄ 𝓘₄ (fun w => AH.endMap (ghF P north x₀ ψ₀ s w)) 0 : E4 →L[ℝ] E4) =
        (mfderiv 𝓘(ℝ, C2) 𝓘₄ AH.endMap (ghF P north x₀ ψ₀ s 0)).comp (fderiv ℝ (ghF P north x₀ ψ₀ s) 0) := by
      rw [hd] at hcomp'; exact hcomp'
    rw [h3]
    exact (endMap_injDeriv AH hz1').comp (u1_injDerivG P AH north x₀ ψ₀ s _ h)


/-- **Lemma.** The unwrapped end chart is centred, smooth on the unit ball, with invertible
differential at `0`. Proof: on the ball `|x − x₀| ≤ κ ≤ |x₀|/8`, so `|x| ≥ 7|x₀|/8 > R₁` (`sqNorm (ghZ x ψ) = |x|`) and
`|x| ± x³ ≥ 3|x₀|/4 > 0` (the square roots of `ghHopf` are smooth there); `endMap` smooth on `{R₁ < |z|²}` (`endMap_contMDiffAt'`);
`rawChart_contMDiffAt`, `rawChart_isInvertible` with `chartT_inj` and injectivity of `D ghF 0` (the four vectors
`∂_{x^a} hopf`, `i hopf/4` are independent: `dxh ∘ D hopf = id`, `θ(i z/4) = 1`, `θ ∘ D hopf = connection form`) composed with
`endMap_injDeriv`. -/
theorem endChartU_propsG (P : Params) (AH : AtiyahHitchinData) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ : ℝ) {s : ℝ}
    (h : GHPtG P AH north x₀ s (P.gs * ‖x₀‖)) :
    endChartU P AH n₀ north x₀ ψ₀ s 0 = (n₀, AH.endMap (ghZ north x₀ ψ₀)) ∧
      ContMDiffOn 𝓘₇ 𝓘₇ ∞ (endChartU P AH n₀ north x₀ ψ₀ s) (Metric.ball 0 1) ∧
      (mfderiv 𝓘₇ 𝓘₇ (endChartU P AH n₀ north x₀ ψ₀ s) 0).IsInvertible :=
  u1_endChartU_propsG P AH n₀ north x₀ ψ₀ h

/-- **Lemma (algebra).** `|x(z)| = |z|²`. -/
theorem norm_ghX0G (z : C2) : ‖ghX0 z‖ = sqNorm z := u1_norm_ghX0G z

/-- Every `z ≠ 0` is `ghZ` of its own `x` and angle: the fibres of `xh` on `ℂ² ∖ 0` are the circles
`e^{iα}z`, and `xh (ghHopf n x) = x` where the section is defined (`|x| + x³ > 0` for north, `|x| − x³ > 0` for south;
for `x³ ≥ 0`, `|x| + x³ > 0` since `x ≠ 0`; for `x³ < 0` likewise). -/
theorem ghZ_centreG (z : C2) (hz : 0 < sqNorm z) : ghZ (ghN0 z) (ghX0 z) (ghψ0 z) = z :=
  u1_ghZ_centreG z hz



/-- **R1 (`ghZ_spec`).** `ghZ` lands at radius `|x|` over `x`: `sqNorm (ghZ n x ψ) = |x|`,
`x(ghZ n x ψ) = x`, where the section is defined. (`ExtGammaLeaves.ghZ_spec` is the same statement.) -/
theorem ghZ_spec_UG (north : Bool) (x : E3) (ψ : ℝ) (h : if north then 0 < ‖x‖ + x 2 else 0 < ‖x‖ - x 2) :
    sqNorm (ghZ north x ψ) = ‖x‖ ∧ ghX0 (ghZ north x ψ) = x := u1_ghZ_specG north x ψ h

/-- **R2 (`gh_ball`).** On the unit ball of an end chart, `7|x₀|/8 ≤ |z|² ≤ 9|x₀|/8`.
(`ExtGammaLeaves.gh_ball` is the same statement.) -/
theorem gh_ball_UG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) (v : E7) (hv : v ∈ Metric.ball (0 : E7) 1) :
    7 / 8 * ‖x₀‖ ≤ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ∧ sqNorm (ghF P north x₀ ψ₀ s (wProj v)) ≤ 9 / 8 * ‖x₀‖ :=
  u1_gh_ballG P AH north x₀ ψ₀ s hi h v hv

end Approx
end EinsteinSmallDiameter
