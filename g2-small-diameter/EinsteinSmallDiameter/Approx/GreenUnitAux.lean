import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Convergence

open Real InnerProductSpace Filter Topology Complex Laplacian
open scoped ContDiff

/-!
# Green function of the square lattice `ℤ + iℤ` in `ℂ` (auxiliary file for `exists_green_unit'`)

`GG z = s z + Σ_m (s(z+i(m+1)) + s(z-i(m+1)) - 2π(m+1)) - π (Im z)²` with
`s w = log |2 sin (π w)|`. Proved: periodicity in `1` and `i`, `ΔGG = -2π` off `ℤ + iℤ`,
analyticity off the lattice, and the local form `GG = log|z| + g` on `B(0,1)` with `g` analytic
and `|D^k g| ≤ C` on `B(0,1/2)` (`k ≤ 6`).
-/

namespace GreenUnitC

/-- `s w = log |2 sin (π w)|`. -/
noncomputable def s (w : ℂ) : ℝ := Real.log ‖2 * Complex.sin (π * w)‖

lemma s_neg (w : ℂ) : s (-w) = s w := by
  simp [s, mul_neg, Complex.sin_neg]

lemma s_add_one (w : ℂ) : s (w + 1) = s w := by
  unfold s
  rw [mul_add, mul_one, Complex.sin_add_pi]
  simp

lemma norm_two_sin (w : ℂ) :
    ‖2 * Complex.sin (π * w)‖ = Real.exp (π * w.im) * ‖1 - Complex.exp (2 * π * w * Complex.I)‖ := by
  have hc : Complex.exp (-(π * w) * Complex.I) * Complex.exp (2 * π * w * Complex.I)
      = Complex.exp ((π * w) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  have h : 2 * Complex.sin (π * w) = Complex.exp (-(π * w) * Complex.I) * (1 - Complex.exp (2 * π * w * Complex.I)) * Complex.I := by
    rw [Complex.sin]
    linear_combination Complex.I * hc
  rw [h, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im]

lemma norm_exp_two (w : ℂ) : ‖Complex.exp (2 * π * w * Complex.I)‖ = Real.exp (-(2 * π * w.im)) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im]


lemma s_sub_le_pos (w : ℂ) (h : 1 ≤ w.im) :
    abs (s w - π * w.im) ≤ 2 * Real.exp (-(2 * π * w.im)) := by
  set r := Real.exp (-(2 * π * w.im)) with hr
  have hr2 : r ≤ 1 / 2 := by
    have h1 : Real.exp (-(2 * π * w.im)) ≤ Real.exp (-2) := by
      apply Real.exp_le_exp.2
      nlinarith [Real.pi_gt_three]
    have h2 : Real.exp (-2) ≤ 1 / 2 := by
      have := Real.add_one_le_exp 2
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    exact h1.trans h2
  have hr0 : 0 < r := Real.exp_pos _
  set u := Complex.exp (2 * π * w * Complex.I)
  have hu : ‖u‖ = r := norm_exp_two w
  have h1 : 1 - r ≤ ‖1 - u‖ := by
    have := norm_sub_norm_le (1 : ℂ) u
    simp only [norm_one] at this; linarith
  have h2 : ‖1 - u‖ ≤ 1 + r := by
    have := norm_sub_le (1 : ℂ) u
    simp only [norm_one] at this; linarith
  have hpos : 0 < ‖1 - u‖ := by linarith
  have hs : s w = π * w.im + Real.log ‖1 - u‖ := by
    unfold s
    rw [norm_two_sin, Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp]
  rw [hs, add_sub_cancel_left, abs_le]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos hpos
    have h3 : 1 - (‖1 - u‖)⁻¹ ≥ -(2 * r) := by
      have : (‖1 - u‖)⁻¹ ≤ 1 + 2 * r := by
        rw [inv_le_comm₀ hpos (by positivity)]
        have : (1 + 2 * r) * (1 - r) ≥ 1 := by nlinarith
        rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

lemma s_sub_le (w : ℂ) (h : 1 ≤ |w.im|) :
    abs (s w - π * |w.im|) ≤ 2 * Real.exp (-(2 * π * |w.im|)) := by
  rcases le_abs'.1 h with h' | h'
  · have := s_sub_le_pos (-w) (by simp only [Complex.neg_im]; linarith)
    rw [s_neg, Complex.neg_im] at this
    rw [abs_of_nonpos (by linarith : w.im ≤ 0)]
    simpa using this
  · have := s_sub_le_pos w h'
    rw [abs_of_nonneg (by linarith : 0 ≤ w.im)]
    exact this


/-- Harmonicity of a shifted `s` away from the integer points. -/
lemma harmonicAt_s_shift (c z : ℂ) (hz : ∀ k : ℤ, z + c ≠ k) :
    HarmonicAt (fun z => s (z + c)) z := by
  have hf : AnalyticAt ℂ (fun z : ℂ => 2 * Complex.sin (π * (z + c))) z := by
    fun_prop
  have hne : 2 * Complex.sin (π * (z + c)) ≠ 0 := by
    intro h0
    have h1 : Complex.sin (π * (z + c)) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · norm_num at h
      · exact h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
    apply hz k
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    apply mul_left_cancel₀ hpi
    rw [hk]; ring
  exact hf.harmonicAt_log_norm hne

/-- The `m`-th correction term. -/
noncomputable def cc (m : ℕ) : ℂ := Complex.I * ((m : ℂ) + 1)

noncomputable def tt (m : ℕ) (z : ℂ) : ℝ :=
  s (z + cc m) + s (z + -cc m) - 2 * π * ((m : ℝ) + 1)

lemma cc_im (m : ℕ) : (cc m).im = (m : ℝ) + 1 := by simp [cc]

lemma tt_bound (R : ℝ) (z : ℂ) (hz : |z.im| ≤ R) (m : ℕ) (hm : R ≤ m) :
    |tt m z| ≤ 4 * Real.exp (-(2 * π * (((m : ℝ) + 1) - R))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR := (abs_le.1 hz)
  have h1 := s_sub_le (z + cc m) (by
    simp only [Complex.add_im, cc_im]; rw [abs_of_nonneg (by linarith)]; linarith)
  have h2 := s_sub_le (z + -cc m) (by
    simp only [Complex.add_im, Complex.neg_im, cc_im]; rw [abs_of_nonpos (by linarith)]
    linarith)
  simp only [Complex.add_im, Complex.neg_im, cc_im] at h1 h2
  rw [abs_of_nonneg (by linarith : 0 ≤ z.im + ((m:ℝ)+1))] at h1
  rw [abs_of_nonpos (by linarith : z.im + -((m:ℝ)+1) ≤ 0)] at h2
  have e1 : Real.exp (-(2 * π * (z.im + ((m:ℝ)+1)))) ≤ Real.exp (-(2 * π * (((m : ℝ) + 1) - R))) := by
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_pos]
  have e2 : Real.exp (-(2 * π * -(z.im + -((m:ℝ)+1)))) ≤ Real.exp (-(2 * π * (((m : ℝ) + 1) - R))) := by
    apply Real.exp_le_exp.2
    nlinarith [Real.pi_pos]
  have : tt m z = (s (z + cc m) - π * (z.im + ((m:ℝ)+1))) + (s (z + -cc m) - π * -(z.im + -((m:ℝ)+1))) := by
    unfold tt; ring
  rw [this]
  calc _ ≤ abs (s (z + cc m) - π * (z.im + ((m:ℝ)+1))) + abs (s (z + -cc m) - π * -(z.im + -((m:ℝ)+1))) := abs_add_le _ _
    _ ≤ _ := by linarith


lemma summable_bd (R : ℝ) :
    Summable fun m : ℕ => 4 * Real.exp (-(2 * π * (((m : ℝ) + 1) - R))) := by
  have hρ : Real.exp (-(2 * π)) < 1 := by
    rw [Real.exp_lt_one_iff]; have := Real.pi_pos; linarith
  have := (summable_geometric_of_lt_one (Real.exp_pos _).le hρ).mul_left
    (4 * Real.exp (2 * π * R) * Real.exp (-(2 * π)))
  refine this.congr fun m => ?_
  have e : Real.exp (-(2 * π * (((m : ℝ) + 1) - R))) =
      Real.exp (2 * π * R) * Real.exp (-(2 * π)) * Real.exp (-(2 * π)) ^ m := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [e]; ring


lemma summable_tt (z : ℂ) : Summable fun m => tt m z := by
  refine Summable.of_norm_bounded_eventually (summable_bd |z.im|) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (⌈|z.im|⌉₊)] with m hm
  have : |z.im| ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [Real.norm_eq_abs]
  exact tt_bound _ z le_rfl m this

lemma tendstoLocallyUniformlyOn_tt {U : Set ℂ} (hU : IsOpen U) :
    TendstoLocallyUniformlyOn (fun (F : Finset ℕ) (z : ℂ) => ∑ m ∈ F, tt m z)
      (fun z => ∑' m, tt m z) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K _ hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine tendstoUniformlyOn_tsum_of_cofinite_eventually (s := K) (summable_bd |R|) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop (⌈|R|⌉₊)] with m hm z hz
  have h1 : |z.im| ≤ |R| := by
    have := Complex.abs_im_le_norm z
    have h2 : ‖z‖ ≤ R := by simpa using hR hz
    exact this.trans (h2.trans (le_abs_self R))
  have : |R| ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [Real.norm_eq_abs]
  exact tt_bound _ z h1 m this

lemma harmonicOnNhd_tsum_tt {U : Set ℂ} (hU : IsOpen U)
    (hne : ∀ z ∈ U, ∀ m : ℕ, ∀ k : ℤ, z + cc m ≠ k ∧ z + -cc m ≠ k) :
    HarmonicOnNhd (fun z => ∑' m, tt m z) U := by
  refine TauCeti.harmonicOnNhd_of_tendstoLocallyUniformlyOn (p := (atTop : Filter (Finset ℕ))) hU
    (Filter.Eventually.of_forall fun F => ?_) (tendstoLocallyUniformlyOn_tt hU)
  intro z hz
  have : HarmonicAt (fun z => ∑ m ∈ F, tt m z) z := by
    refine HarmonicAt.sum (u := F) (f := fun m => tt m) (x := z) fun m _ => ?_
    have a := harmonicAt_s_shift (cc m) z (fun k => (hne z hz m k).1)
    have b := harmonicAt_s_shift (-cc m) z (fun k => (hne z hz m k).2)
    have c : HarmonicAt (fun _ : ℂ => 2 * π * ((m : ℝ) + 1)) z := harmonicAt_const _
    exact (a.add b).sub c
  exact this


/-- The partial sums. -/
noncomputable def PP (N : ℕ) (z : ℂ) : ℝ := s z + ∑ m ∈ Finset.range N, tt m z

lemma PP_diff (N : ℕ) (z : ℂ) :
    PP N (z + Complex.I) - PP N z = s (z + Complex.I * ((N : ℂ) + 1)) - s (z - Complex.I * N) := by
  induction N with
  | zero => simp [PP]
  | succ N ih =>
    have h : PP (N + 1) (z + Complex.I) - PP (N + 1) z =
        (PP N (z + Complex.I) - PP N z) + (tt N (z + Complex.I) - tt N z) := by
      simp only [PP, Finset.sum_range_succ]; ring
    rw [h, ih]
    unfold tt cc
    have e1 : z + Complex.I + Complex.I * ((N : ℂ) + 1) = z + Complex.I * (((N + 1 : ℕ) : ℂ) + 1) := by
      push_cast; ring
    have e2 : z + Complex.I + -(Complex.I * ((N : ℂ) + 1)) = z - Complex.I * N := by ring
    have e3 : z + -(Complex.I * ((N : ℂ) + 1)) = z - Complex.I * (((N + 1 : ℕ) : ℂ)) := by
      push_cast; ring
    rw [e1, e2, e3]
    push_cast
    ring

lemma tendsto_s_sub (f : ℕ → ℂ) (hf : Tendsto (fun n => |(f n).im|) atTop atTop) :
    Tendsto (fun n => s (f n) - π * |(f n).im|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => 2 * Real.exp (-(2 * π * |(f n).im|))) atTop (𝓝 0) := by
    have : Tendsto (fun n => -(2 * π * |(f n).im|)) atTop atBot := by
      apply tendsto_neg_atTop_atBot.comp
      exact (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * π)).comp hf
    simpa using (Real.tendsto_exp_atBot.comp this).const_mul 2
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [hf.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact s_sub_le (f n) hn

lemma tendsto_PP_diff (z : ℂ) :
    Tendsto (fun N : ℕ => s (z + Complex.I * ((N : ℂ) + 1)) - s (z - Complex.I * N)) atTop
      (𝓝 (π * (1 + 2 * z.im))) := by
  have hA : Tendsto (fun N : ℕ => |(z + Complex.I * ((N : ℂ) + 1)).im|) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (z.im) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (⌈-z.im⌉₊)] with n hn
    have : -z.im ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.natCast_im, Complex.one_im,
      add_zero, zero_add]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hB : Tendsto (fun N : ℕ => |(z - Complex.I * N).im|) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-z.im) tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop (⌈z.im⌉₊)] with n hn
    have : z.im ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    simp only [Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
      Complex.natCast_re, Complex.natCast_im, add_zero, zero_add]
    rw [abs_of_nonpos (by linarith)]
    linarith
  have a := tendsto_s_sub _ hA
  have b := tendsto_s_sub _ hB
  have := a.sub b
  rw [sub_zero] at this
  have h3 := this.add_const (π * (1 + 2 * z.im))
  rw [zero_add] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop (⌈|z.im|⌉₊)] with n hn
  have h4 : |z.im| ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have h5 := abs_le.1 h4
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
    one_mul, Complex.add_re, Complex.natCast_re, Complex.one_re, Complex.natCast_im, Complex.one_im,
    add_zero, zero_add]
  rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ z.im + (n + 1)), abs_of_nonpos (by linarith : z.im - (n:ℝ) ≤ 0)]
  ring


/-- The cylinder-regularised lattice sum. -/
noncomputable def SS (z : ℂ) : ℝ := s z + ∑' m, tt m z

/-- The Green function of the lattice `ℤ + iℤ` on `ℂ`. -/
noncomputable def GG (z : ℂ) : ℝ := SS z - π * z.im ^ 2

lemma tendsto_PP (z : ℂ) : Tendsto (fun N => PP N z) atTop (𝓝 (SS z)) := by
  have := (summable_tt z).hasSum.tendsto_sum_nat
  exact (tendsto_const_nhds (x := s z)).add this

lemma SS_add_I (z : ℂ) : SS (z + Complex.I) = SS z + π * (1 + 2 * z.im) := by
  have h1 := tendsto_PP (z + Complex.I)
  have h2 := (tendsto_PP z).add (tendsto_PP_diff z)
  have e : (fun N => PP N (z + Complex.I)) = fun N => PP N z +
      (s (z + Complex.I * ((N : ℂ) + 1)) - s (z - Complex.I * N)) := by
    funext N; rw [← PP_diff]; ring
  rw [e] at h1
  exact tendsto_nhds_unique h1 h2

lemma tt_add_one (m : ℕ) (z : ℂ) : tt m (z + 1) = tt m z := by
  unfold tt
  have e1 : z + 1 + cc m = (z + cc m) + 1 := by ring
  have e2 : z + 1 + -cc m = (z + -cc m) + 1 := by ring
  rw [e1, e2, s_add_one, s_add_one]

lemma GG_add_one (z : ℂ) : GG (z + 1) = GG z := by
  unfold GG SS
  simp [tt_add_one, s_add_one]

lemma GG_add_I (z : ℂ) : GG (z + Complex.I) = GG z := by
  unfold GG
  rw [SS_add_I]
  simp only [Complex.add_im, Complex.I_im]
  ring


lemma harmonicAt_s (z : ℂ) (hz : ∀ k : ℤ, z ≠ k) : HarmonicAt s z := by
  have := harmonicAt_s_shift 0 z (by simpa using hz)
  simpa using this

/-- The integer points `ℤ + iℤ` of the plane. -/
def Zl : Set ℂ := {z | (∃ a : ℤ, z.re = a) ∧ ∃ b : ℤ, z.im = b}

lemma isClosed_Zl : IsClosed Zl := by
  have h1 := Int.isClosedEmbedding_coe_real.isClosed_range
  have h2 : IsClosed ((fun z : ℂ => z.re) ⁻¹' Set.range ((↑) : ℤ → ℝ)) :=
    h1.preimage Complex.continuous_re
  have h3 : IsClosed ((fun z : ℂ => z.im) ⁻¹' Set.range ((↑) : ℤ → ℝ)) :=
    h1.preimage Complex.continuous_im
  convert h2.inter h3 using 1
  ext z
  simp [Zl, eq_comm]

lemma hne_of_not_mem {z : ℂ} (hz : z ∉ Zl) (m : ℕ) (k : ℤ) :
    z + cc m ≠ k ∧ z + -cc m ≠ k := by
  constructor
  · intro h
    apply hz
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [cc] at h1 h2
    exact ⟨⟨k, by linarith⟩, ⟨-(m+1 : ℤ), by push_cast; linarith⟩⟩
  · intro h
    apply hz
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [cc] at h1 h2
    exact ⟨⟨k, by linarith⟩, ⟨(m+1 : ℤ), by push_cast; linarith⟩⟩

lemma hne_ball {z : ℂ} (hz : ‖z‖ < 1) (m : ℕ) (k : ℤ) :
    z + cc m ≠ k ∧ z + -cc m ≠ k := by
  have hy := Complex.abs_im_le_norm z
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hy' := abs_lt.1 (lt_of_le_of_lt hy hz)
  constructor
  · intro h
    have h2 := congrArg Complex.im h
    simp [cc] at h2
    linarith
  · intro h
    have h2 := congrArg Complex.im h
    simp [cc] at h2
    linarith

lemma not_mem_Zl_int {z : ℂ} (hz : z ∉ Zl) (k : ℤ) : z ≠ k := by
  intro h; apply hz; subst h; exact ⟨⟨k, by simp⟩, ⟨0, by simp⟩⟩

lemma harmonicOnNhd_SS : HarmonicOnNhd SS Zlᶜ := by
  have hU : IsOpen Zlᶜ := isClosed_Zl.isOpen_compl
  have h := harmonicOnNhd_tsum_tt hU (fun z hz m k => hne_of_not_mem hz m k)
  intro z hz
  exact (harmonicAt_s z (not_mem_Zl_int hz)).add (h z hz)

lemma fderiv_im_sq : fderiv ℝ (fun z : ℂ => z.im ^ 2) = fun z => (2 * z.im) • Complex.imCLM := by
  funext z
  have h := (Complex.imCLM.hasFDerivAt (x := z)).pow 2
  simp at h
  exact h.fderiv

lemma laplacian_im_sq (z : ℂ) : Δ (fun z : ℂ => z.im ^ 2) z = 2 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, fderiv_im_sq]
  have h2 : HasFDerivAt (fun z : ℂ => (2 * z.im) • Complex.imCLM)
      (((2:ℝ) • Complex.imCLM).smulRight Complex.imCLM) z := by
    have := (Complex.imCLM.hasFDerivAt (x := z)).const_mul 2
    exact this.smul_const Complex.imCLM
  rw [h2.fderiv]
  simp

lemma laplacian_GG (z : ℂ) (hz : z ∉ Zl) : Δ GG z = -2 * π := by
  have h := harmonicOnNhd_SS z hz
  have h1 : ContDiffAt ℝ 2 SS z := h.1
  have h2 : ContDiffAt ℝ 2 (fun z : ℂ => z.im ^ 2) z :=
    (Complex.imCLM.contDiff.pow 2).contDiffAt
  have e : GG = SS - π • (fun z : ℂ => z.im ^ 2) := by
    funext w; simp [GG]
  rw [e]
  have h2' : ContDiffAt ℝ 2 (π • fun z : ℂ => z.im ^ 2) z := h2.const_smul π
  rw [h1.laplacian_sub h2', laplacian_smul π h2]
  simp [h.2.self_of_nhds, laplacian_im_sq]
  ring


/-- The entire function `2 sin (π z) / z` (value `2π` at `0`). -/
noncomputable def hh : ℂ → ℂ := dslope (fun z : ℂ => 2 * Complex.sin (π * z)) 0

lemma differentiable_hh : Differentiable ℂ hh := by
  have hf : Differentiable ℂ (fun z : ℂ => 2 * Complex.sin (π * z)) := by fun_prop
  have := (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem
    (f := fun z : ℂ => 2 * Complex.sin (π * z))).2 hf.differentiableOn
  exact differentiableOn_univ.1 this

lemma hh_mul (z : ℂ) : z * hh z = 2 * Complex.sin (π * z) := by
  have := sub_smul_dslope (fun z : ℂ => 2 * Complex.sin (π * z)) 0 z
  simpa [hh] using this

lemma hh_zero : hh 0 = 2 * π := by
  have : hh 0 = deriv (fun z : ℂ => 2 * Complex.sin (π * z)) 0 := by
    simp [hh]
  rw [this]
  have hd : HasDerivAt (fun z : ℂ => 2 * Complex.sin (π * z)) (2 * (Complex.cos (π * 0) * π)) 0 := by
    have h1 : HasDerivAt (fun z : ℂ => π * z) (π : ℂ) 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul (π : ℂ)
    exact (h1.csin).const_mul 2
  rw [hd.deriv]; simp

lemma hh_ne_zero {z : ℂ} (hz : ‖z‖ < 1) : hh z ≠ 0 := by
  by_cases h0 : z = 0
  · subst h0; rw [hh_zero]; have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π) ≠ 0)
  · intro h
    have h1 := hh_mul z
    rw [h, mul_zero] at h1
    have h2 : Complex.sin (π * z) = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · norm_num at h
      · exact h
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h2
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hzk : z = k := by
      apply mul_left_cancel₀ hpi; rw [hk]; ring
    apply h0
    rw [hzk] at hz ⊢
    have : |(k : ℝ)| < 1 := by simpa using hz
    have : k = 0 := by
      have h5 : |k| < 1 := by exact_mod_cast this
      have h6 := abs_lt.1 h5
      omega
    simp [this]

lemma harmonicOnNhd_log_hh : HarmonicOnNhd (fun z => Real.log ‖hh z‖) (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  exact (differentiable_hh.analyticAt z).harmonicAt_log_norm (hh_ne_zero (by simpa using hz))

lemma s_eq_log_add {z : ℂ} (hz : ‖z‖ < 1) (h0 : z ≠ 0) : s z = Real.log ‖z‖ + Real.log ‖hh z‖ := by
  unfold s
  rw [← hh_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 h0) (norm_ne_zero_iff.2 (hh_ne_zero hz))]


lemma local_form :
    ∃ (g : ℂ → ℝ) (C : ℝ), ContDiffOn ℝ ∞ g (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z ≠ 0 → GG z = Real.log ‖z‖ + g z) ∧
      ∀ k ≤ 6, ∀ z ∈ Metric.ball (0 : ℂ) (1 / 2), ‖iteratedFDeriv ℝ k g z‖ ≤ C := by
  set g : ℂ → ℝ := fun z => Real.log ‖hh z‖ + ∑' m, tt m z - π * z.im ^ 2 with hg
  have hA : AnalyticOnNhd ℝ g (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have h1 := HarmonicAt.analyticAt (harmonicOnNhd_log_hh z hz)
    have h2 := HarmonicAt.analyticAt ((harmonicOnNhd_tsum_tt (U := Metric.ball (0 : ℂ) 1) Metric.isOpen_ball
      (fun z hz m k => hne_ball (by simpa using hz) m k)) z hz)
    have h3 : AnalyticAt ℝ (fun z : ℂ => π * z.im ^ 2) z :=
      analyticAt_const.mul (((Complex.imCLM.analyticAt z : AnalyticAt ℝ (fun z : ℂ => z.im) z)).pow 2)
    exact (h1.add h2).sub h3
  refine ⟨g, ?_⟩
  have hK : IsCompact (Metric.closedBall (0 : ℂ) (1 / 2)) := isCompact_closedBall _ _
  have hKsub : Metric.closedBall (0 : ℂ) (1 / 2) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  have hC : ∀ k : ℕ, ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖iteratedFDeriv ℝ k g x‖ ≤ C :=
    fun k => hK.exists_bound_of_continuousOn
      (((hA.iteratedFDeriv_of_isOpen Metric.isOpen_ball k).continuousOn).mono hKsub)
  choose Cf hCf using hC
  refine ⟨∑ k ∈ Finset.range 7, |Cf k|, ?_, ?_, ?_⟩
  · exact ((hA.contDiffOn Metric.isOpen_ball.uniqueDiffOn)).of_le le_top
  · intro z hz h0
    have hz' : ‖z‖ < 1 := by simpa using hz
    have := s_eq_log_add hz' h0
    simp only [GG, SS, hg]
    linarith
  · intro k hk z hz
    have h1 := hCf k z (Metric.ball_subset_closedBall hz)
    refine h1.trans ((le_abs_self _).trans ?_)
    exact Finset.single_le_sum (f := fun k => |Cf k|) (fun i _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))


lemma contDiffOn_GG : ContDiffOn ℝ ∞ GG Zlᶜ := by
  have hU : IsOpen Zlᶜ := isClosed_Zl.isOpen_compl
  have hA : AnalyticOnNhd ℝ GG Zlᶜ := by
    intro z hz
    have h1 := HarmonicAt.analyticAt (harmonicOnNhd_SS z hz)
    have h3 : AnalyticAt ℝ (fun z : ℂ => π * z.im ^ 2) z :=
      analyticAt_const.mul (((Complex.imCLM.analyticAt z : AnalyticAt ℝ (fun z : ℂ => z.im) z)).pow 2)
    exact h1.sub h3
  exact (hA.contDiffOn hU.uniqueDiffOn).of_le le_top

end GreenUnitC
