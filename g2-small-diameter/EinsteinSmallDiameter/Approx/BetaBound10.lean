import EinsteinSmallDiameter.Approx.CurvatureEquivAux1
import EinsteinSmallDiameter.Approx.BetaBound5

/-!
# `bt_beta_bound`, part 10: z-primitives of periodic mean-zero functions

`PerZ g T`: `g` smooth off the axis, `T`-periodic in `z`, with zero mean over a period at every axis-free `(x,y)`.
`PerZ` is stable under all coordinate derivatives. `Ipr g (Y) = ∫₀^{Y²} g(Y⁰,Y¹,t)dt` is smooth off the axis,
`∂_z Ipr g = g`, `∂_i Ipr g = Ipr (∂_i g)` for `i = x⁴,x⁵`, and `|Ipr g| ≤ T sup|g|`.
This is the calculus behind the primitives `A, B` of `𝖺` (`aInt P v = Ipr (∂_v H^ch)`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CE Assembly.Potentials

/-- Periodic in `z` with period `T`, smooth off the axis, zero mean over a period. -/
structure PerZ (g : E3a → ℝ) (T : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ g {Z : E3a | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0}
  per : ∀ Z, g (Z + T • ev3 2) = g Z
  mean : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≠ 0 → ∫ t in (0 : ℝ)..T, g (mk3 x y t) = 0

/-- Primitive in `z` from `0`. -/
noncomputable def Ipr (g : E3a → ℝ) (Y : E3a) : ℝ := ∫ t in (0 : ℝ)..(Y 2), g (mk3 (Y 0) (Y 1) t)

theorem contDiffAt_of_PerZ {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) {Z : E3a} (hZ : Z 0 ^ 2 + Z 1 ^ 2 ≠ 0) :
    ContDiffAt ℝ ∞ g Z :=
  hg.smooth.contDiffAt (isOpen_axisFree.mem_nhds hZ)

theorem continuous_line_of_PerZ {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    Continuous (fun t => g (mk3 a b t)) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  exact (contDiffAt_of_PerZ hg (axisFree_mk3 h t)).continuousAt.comp (continuous_mk3_line a b).continuousAt

theorem PerZ.deriv {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) (a : Fin 3) :
    PerZ (fun Z => fderiv ℝ g Z (ev3 a)) T := by
  have hsm : ContDiffOn ℝ ∞ (fun Z => fderiv ℝ g Z (ev3 a)) {Z : E3a | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} :=
    (hg.smooth.fderiv_of_isOpen isOpen_axisFree (m := ∞) le_rfl).clm_apply contDiffOn_const
  have hper : ∀ Z, fderiv ℝ g (Z + T • ev3 2) = fderiv ℝ g Z := by
    intro Z
    have hfun : (fun Z => g (Z + T • ev3 2)) = g := funext hg.per
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := g) (T • ev3 2) (x := Z)
    rw [hfun] at this
    exact this.symm
  refine ⟨hsm, fun Z => by simp only [hper], fun x y hxy => ?_⟩
  by_cases ha : a = 2
  · subst ha
    have hd : ∀ t, HasDerivAt (fun t => g (mk3 x y t)) (fderiv ℝ g (mk3 x y t) (ev3 2)) t := fun t =>
      ((contDiffAt_of_PerZ hg (axisFree_mk3 hxy t)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_mk3 x y t)
    have hc : Continuous (fun t => fderiv ℝ g (mk3 x y t) (ev3 2)) := by
      refine continuous_iff_continuousAt.2 fun t => ?_
      have hF := contDiffAt_of_PerZ hg (axisFree_mk3 hxy t)
      have h1 : ContinuousAt (fderiv ℝ g) (mk3 x y t) := (hF.fderiv_right (m := 0) (by simp)).continuousAt
      exact (h1.clm_apply continuousAt_const).comp (continuous_mk3_line x y).continuousAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
    have : mk3 x y T = mk3 x y 0 + T • ev3 2 := mk3_eq_add x y T
    rw [this, hg.per]
    ring
  · have hi : a ≠ 2 := ha
    set Y : E3a := mk3 x y 0 with hY
    have hY0 : Y 0 = x := by simp [hY, mk3]
    have hY1 : Y 1 = y := by simp [hY, mk3]
    set f : ℝ → ℝ → ℝ := fun s t => g (mk3 x y t + s • ev3 a) with hf
    set u : Set ℝ := {s : ℝ | ((Y + s • ev3 a) 0) ^ 2 + ((Y + s • ev3 a) 1) ^ 2 ≠ 0} with hu
    have hu_open : IsOpen u := by
      refine isOpen_ne_fun ?_ continuous_const
      fun_prop
    have hu0 : u ∈ nhds (0 : ℝ) := hu_open.mem_nhds (by simpa [hu, hY0, hY1] using hxy)
    have hmean : ∀ s ∈ u, ∫ t in (0 : ℝ)..T, f s t = 0 := by
      intro s hs
      have e : ∀ t, f s t = g (mk3 ((Y + s • ev3 a) 0) ((Y + s • ev3 a) 1) t) := by
        intro t; simp only [hf]; rw [mk3_add_smul Y a hi, hY0, hY1]
      simp only [e]
      exact hg.mean _ _ hs
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk3 x y p.2 + p.1 • ev3 a) := by
      have : (fun p : ℝ × ℝ => mk3 x y p.2 + p.1 • ev3 a) =
          fun p : ℝ × ℝ => mk3 x y 0 + p.2 • ev3 2 + p.1 • ev3 a :=
        funext fun p => by rw [mk3_eq_add x y p.2]
      rw [this]; fun_prop
    have hcd : ContDiffOn ℝ 1 (Function.uncurry f) (u ×ˢ Set.uIcc (0 : ℝ) T) := by
      have h := hg.smooth.comp hmap.contDiffOn (s := u ×ˢ Set.uIcc (0 : ℝ) T) (fun p hp => by
          have := hp.1
          simp only [hu, Set.mem_setOf_eq] at this
          have e := mk3_add_smul Y a hi p.1 p.2
          rw [hY0, hY1] at e
          show (mk3 x y p.2 + p.1 • ev3 a) 0 ^ 2 + (mk3 x y p.2 + p.1 • ev3 a) 1 ^ 2 ≠ 0
          rw [← e]
          exact axisFree_mk3 this p.2)
      exact h.of_le (by exact_mod_cast le_top)
    have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) hu0 hcd
    have hgd : ∀ t, fderiv ℝ (fun s => f s t) 0 =
        (fderiv ℝ g (mk3 x y t) (ev3 a)) • (1 : ℝ →L[ℝ] ℝ) := by
      intro t
      have hZ := axisFree_mk3 hxy t
      have hd : DifferentiableAt ℝ g (mk3 x y t) := (contDiffAt_of_PerZ hg hZ).differentiableAt (by simp)
      have hd2 : HasFDerivAt g (fderiv ℝ g (mk3 x y t)) (mk3 x y t + (0 : ℝ) • ev3 a) := by
        simpa using hd.hasFDerivAt
      have h1 := hd2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line (mk3 x y t) a)
      have h2 : HasDerivAt (fun s => f s t) (fderiv ℝ g (mk3 x y t) (ev3 a)) 0 := h1
      rw [h2.hasFDerivAt.fderiv]
      ext; simp
    have hzero : HasFDerivAt (fun s => ∫ t in (0 : ℝ)..T, f s t) (0 : ℝ →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [hu0] with s hs using hmean s hs)
    have h3 := hF.unique hzero
    simp only [hgd] at h3
    rw [intervalIntegral.integral_smul_const] at h3
    have h4 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) h3
    simpa using h4

/-! ### The primitive `Ipr` -/

theorem Ipr_eq (g : E3a → ℝ) (Y : E3a) :
    Ipr g Y = Y 2 * ∫ s in (0 : ℝ)..1, g (mk3 (Y 0) (Y 1) (Y 2 * s)) := by
  unfold Ipr
  by_cases h : Y 2 = 0
  · simp [h]
  · have := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
      (fun t => g (mk3 (Y 0) (Y 1) t)) h
    rw [this]
    simp only [mul_zero, mul_one, smul_eq_mul]
    field_simp

theorem contDiffOn_Ipr {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) :
    ContDiffOn ℝ ∞ (Ipr g) {Z : E3a | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} := by
  have hfun : Ipr g = fun Y => Y 2 * ∫ s in (0 : ℝ)..1, g (mk3 (Y 0) (Y 1) (Y 2 * s)) := funext (Ipr_eq g)
  rw [hfun]
  refine ContDiffOn.mul (contDiff_coord3 2).contDiffOn ?_
  suffices hf : ContDiffOn ℝ ∞ (Function.uncurry (fun (Y : E3a) (s : ℝ) =>
      g (mk3 (Y 0) (Y 1) (Y 2 * s))))
      ({Z : E3a | Z 0 ^ 2 + Z 1 ^ 2 ≠ 0} ×ˢ Set.uIcc (0:ℝ) 1) by
    exact ContDiffOn.parametric_intervalIntegral (μ := MeasureTheory.volume)
      (f := fun (Y : E3a) (s : ℝ) => g (mk3 (Y 0) (Y 1) (Y 2 * s)))
      isOpen_axisFree hf
  have hφ : ContDiff ℝ ∞ (fun p : E3a × ℝ => mk3 (p.1 0) (p.1 1) (p.1 2 * p.2)) :=
    contDiff_mk3 ((contDiff_coord3 0).comp contDiff_fst) ((contDiff_coord3 1).comp contDiff_fst)
      (((contDiff_coord3 2).comp contDiff_fst).mul contDiff_snd)
  refine hg.smooth.comp hφ.contDiffOn ?_
  rintro ⟨Y, s⟩ ⟨hY, -⟩
  simpa [mk3] using hY

theorem differentiableAt_Ipr {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) :
    DifferentiableAt ℝ (Ipr g) Y :=
  ((contDiffOn_Ipr hg).contDiffAt (isOpen_axisFree.mem_nhds hY)).differentiableAt (by simp)

theorem fderiv_Ipr_z {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) :
    fderiv ℝ (Ipr g) Y (ev3 2) = g Y := by
  refine fderiv_eq_of_hasDerivAt_line (differentiableAt_Ipr hg hY) 2 ?_
  have hc := continuous_line_of_PerZ hg hY
  have h1 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, g (mk3 (Y 0) (Y 1) t))
      (g (mk3 (Y 0) (Y 1) (Y 2))) (Y 2) :=
    (hc.integral_hasStrictDerivAt 0 (Y 2)).hasDerivAt
  have h1' : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, g (mk3 (Y 0) (Y 1) t))
      (g (mk3 (Y 0) (Y 1) (Y 2))) (Y 2 + 0) := by simpa using h1
  have h2 := h1'.comp_const_add (Y 2) 0
  rw [mk3_self] at h2
  convert h2 using 1
  funext s
  simp [Ipr]

theorem fderiv_Ipr_xy {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) {Y : E3a} (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0)
    (i : Fin 3) (hi : i ≠ 2) :
    fderiv ℝ (Ipr g) Y (ev3 i) = Ipr (fun Z => fderiv ℝ g Z (ev3 i)) Y := by
  refine fderiv_eq_of_hasDerivAt_line (differentiableAt_Ipr hg hY) i ?_
  set f : ℝ → ℝ → ℝ := fun s t => g (mk3 (Y 0) (Y 1) t + s • ev3 i) with hf
  have hfun : (fun s : ℝ => Ipr g (Y + s • ev3 i)) = fun s => ∫ t in (0 : ℝ)..(Y 2), f s t := by
    funext s
    simp only [Ipr, add_smul_two Y i hi, hf, mk3_add_smul Y i hi]
  rw [hfun]
  set u : Set ℝ := {s : ℝ | ((Y + s • ev3 i) 0) ^ 2 + ((Y + s • ev3 i) 1) ^ 2 ≠ 0} with hu
  have hu_open : IsOpen u := by
    refine isOpen_ne_fun ?_ continuous_const
    fun_prop
  have hu0 : u ∈ nhds (0 : ℝ) := hu_open.mem_nhds (by simpa [hu] using hY)
  have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) := by
    have : (fun p : ℝ × ℝ => mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) =
        fun p : ℝ × ℝ => mk3 (Y 0) (Y 1) 0 + p.2 • ev3 2 + p.1 • ev3 i :=
      funext fun p => by rw [mk3_eq_add (Y 0) (Y 1) p.2]
    rw [this]
    fun_prop
  have hcd : ContDiffOn ℝ 1 (Function.uncurry f) (u ×ˢ Set.uIcc (0 : ℝ) (Y 2)) := by
    have h := hg.smooth.comp hmap.contDiffOn
      (s := u ×ˢ Set.uIcc (0 : ℝ) (Y 2))
      (fun p hp => by
        have := hp.1
        simp only [hu, Set.mem_setOf_eq] at this
        have e := mk3_add_smul Y i hi p.1 p.2
        show (mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) 0 ^ 2 + (mk3 (Y 0) (Y 1) p.2 + p.1 • ev3 i) 1 ^ 2 ≠ 0
        rw [← e]
        exact axisFree_mk3 this p.2)
    exact (h.of_le (by exact_mod_cast le_top))
  have hF := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume) hu0 hcd
  have hgd : ∀ t, fderiv ℝ (fun s => f s t) 0 =
      (fderiv ℝ g (mk3 (Y 0) (Y 1) t) (ev3 i)) • (1 : ℝ →L[ℝ] ℝ) := by
    intro t
    have hZ := axisFree_mk3 hY t
    have hd : DifferentiableAt ℝ g (mk3 (Y 0) (Y 1) t) := (contDiffAt_of_PerZ hg hZ).differentiableAt (by simp)
    have hd2 : HasFDerivAt g (fderiv ℝ g (mk3 (Y 0) (Y 1) t)) (mk3 (Y 0) (Y 1) t + (0 : ℝ) • ev3 i) := by
      simpa using hd.hasFDerivAt
    have h1 := hd2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line (mk3 (Y 0) (Y 1) t) i)
    have h2 : HasDerivAt (fun s => f s t) (fderiv ℝ g (mk3 (Y 0) (Y 1) t) (ev3 i)) 0 := h1
    rw [h2.hasFDerivAt.fderiv]
    ext; simp
  have hd := hF.hasDerivAt
  simp only [hgd] at hd
  rw [intervalIntegral.integral_smul_const] at hd
  simpa [Ipr] using hd

/-- `|Ipr g| ≤ T sup |g|` for a periodic mean-zero `g`. -/
theorem Ipr_abs_le {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) (hT : 0 < T) {Y : E3a}
    (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) (M : ℝ) (hM : ∀ t : ℝ, |g (mk3 (Y 0) (Y 1) t)| ≤ M) :
    |Ipr g Y| ≤ T * M := by
  set h : ℝ → ℝ := fun t => g (mk3 (Y 0) (Y 1) t) with hh
  have hc : Continuous h := continuous_line_of_PerZ hg hY
  have hp : Function.Periodic h T := fun t => by
    simp only [hh]
    have e : mk3 (Y 0) (Y 1) (t + T) = mk3 (Y 0) (Y 1) t + T • ev3 2 := by
      rw [mk3_eq_add (Y 0) (Y 1) (t + T), mk3_eq_add (Y 0) (Y 1) t, add_smul]; abel
    rw [e, hg.per]
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hmean : ∫ t in (0 : ℝ)..T, h t = 0 := hg.mean (Y 0) (Y 1) hY
  set n : ℤ := ⌊Y 2 / T⌋ with hn
  have hn1 : (n : ℝ) ≤ Y 2 / T := Int.floor_le _
  have hn2 : Y 2 / T < n + 1 := Int.lt_floor_add_one _
  have hn1' : (n : ℝ) * T ≤ Y 2 := by rwa [le_div_iff₀ hT] at hn1
  have hn2' : Y 2 < ((n : ℝ) + 1) * T := by rwa [div_lt_iff₀ hT] at hn2
  have hint : ∀ a b : ℝ, IntervalIntegrable h MeasureTheory.volume a b := fun a b => hc.intervalIntegrable a b
  have h1 : ∫ t in (0 : ℝ)..((n : ℝ) * T), h t = 0 := by
    have := hp.intervalIntegral_add_zsmul_eq n 0 (fun _ _ => hc.intervalIntegrable _ _)
    simp only [zero_add, zsmul_eq_mul] at this
    rw [this, hmean]; simp
  have h2 : ∫ t in ((n : ℝ) * T)..(Y 2), h t = ∫ t in (0 : ℝ)..(Y 2 - n * T), h t := by
    have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := Y 2 - n * T) h ((n : ℝ) * T)
    simp only [add_zero, add_sub_cancel] at this
    rw [← this]
    congr 1
    funext t
    have := (hp.int_mul n) t
    rw [add_comm]; exact this
  unfold Ipr
  show |∫ t in (0 : ℝ)..(Y 2), h t| ≤ T * M
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 ((n : ℝ) * T)) (hint ((n : ℝ) * T) (Y 2)), h1, h2,
    zero_add]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Y 2 - n * T) (f := h) (C := M)
    (fun t _ => by simpa [Real.norm_eq_abs] using hM t)
  rw [Real.norm_eq_abs] at this
  refine this.trans ?_
  rw [sub_zero, abs_of_nonneg (by linarith)]
  nlinarith

/-! ### Norms from coordinate derivatives -/

theorem clm_E3v {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E3a →L[ℝ] F) (V : E3a) :
    L V = V 0 • L (ev3 0) + V 1 • L (ev3 1) + V 2 • L (ev3 2) := by
  have hVd : V = V 0 • ev3 0 + V 1 • ev3 1 + V 2 • ev3 2 := by
    ext j; fin_cases j <;> simp [ev3]
  conv_lhs => rw [hVd]
  simp only [map_add, map_smul]

theorem norm_clm_E3_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E3a →L[ℝ] F) (B : ℝ)
    (h : ∀ a, ‖L (ev3 a)‖ ≤ B) : ‖L‖ ≤ 3 * B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h 0)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun m => ?_)
  rw [clm_E3v L m]
  have hm : ∀ a : Fin 3, ‖m a • L (ev3 a)‖ ≤ ‖m‖ * B := fun a => by
    rw [norm_smul]
    exact mul_le_mul (by simpa using PiLp.norm_apply_le m a) (h a) (norm_nonneg _) (norm_nonneg _)
  calc ‖m 0 • L (ev3 0) + m 1 • L (ev3 1) + m 2 • L (ev3 2)‖
      ≤ ‖m 0 • L (ev3 0)‖ + ‖m 1 • L (ev3 1)‖ + ‖m 2 • L (ev3 2)‖ := by
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ ‖m‖ * B + ‖m‖ * B + ‖m‖ * B := by gcongr <;> exact hm _
    _ = 3 * B * ‖m‖ := by ring

theorem norm_iter1_le (G : E3a → ℝ) (Y : E3a) (B : ℝ) (h : ∀ a, |fderiv ℝ G Y (ev3 a)| ≤ B) :
    ‖iteratedFDeriv ℝ 1 G Y‖ ≤ 3 * B := by
  rw [norm_iteratedFDeriv_one]
  exact norm_clm_E3_le _ B (fun a => by simpa [Real.norm_eq_abs] using h a)

theorem fderiv_fderiv_ev (G : E3a → ℝ) (Y : E3a) (hG : ContDiffAt ℝ ∞ G Y) (a b : Fin 3) :
    fderiv ℝ (fderiv ℝ G) Y (ev3 a) (ev3 b) = fderiv ℝ (fun Z => fderiv ℝ G Z (ev3 b)) Y (ev3 a) :=
  (fderiv_fderiv_apply hG (ev3 b) (ev3 a)).symm

theorem norm_iter2_le (G : E3a → ℝ) (Y : E3a) (hG : ContDiffAt ℝ ∞ G Y) (B : ℝ)
    (h : ∀ a b, |fderiv ℝ (fun Z => fderiv ℝ G Z (ev3 b)) Y (ev3 a)| ≤ B) :
    ‖iteratedFDeriv ℝ 2 G Y‖ ≤ 9 * B := by
  have h1 : ‖iteratedFDeriv ℝ 1 (fderiv ℝ G) Y‖ = ‖iteratedFDeriv ℝ 2 G Y‖ := norm_iteratedFDeriv_fderiv
  rw [← h1, norm_iteratedFDeriv_one]
  have : ∀ a, ‖fderiv ℝ (fderiv ℝ G) Y (ev3 a)‖ ≤ 3 * B := fun a =>
    norm_clm_E3_le _ B (fun b => by rw [Real.norm_eq_abs, fderiv_fderiv_ev G Y hG a b]; exact h a b)
  have := norm_clm_E3_le _ (3 * B) this
  linarith

theorem norm_ev3 (a : Fin 3) : ‖ev3 a‖ = 1 := by simp [ev3]

theorem abs_fderiv1_le (g : E3a → ℝ) (Z : E3a) (a : Fin 3) :
    |fderiv ℝ g Z (ev3 a)| ≤ ‖iteratedFDeriv ℝ 1 g Z‖ := by
  rw [norm_iteratedFDeriv_one, ← Real.norm_eq_abs]
  calc ‖fderiv ℝ g Z (ev3 a)‖ ≤ ‖fderiv ℝ g Z‖ * ‖ev3 a‖ := (fderiv ℝ g Z).le_opNorm _
    _ = _ := by rw [norm_ev3, mul_one]

theorem abs_fderiv2_le (g : E3a → ℝ) (Z : E3a) (hZ : ContDiffAt ℝ ∞ g Z) (a b : Fin 3) :
    |fderiv ℝ (fun Z' => fderiv ℝ g Z' (ev3 b)) Z (ev3 a)| ≤ ‖iteratedFDeriv ℝ 2 g Z‖ := by
  rw [← fderiv_fderiv_ev g Z hZ a b, ← Real.norm_eq_abs]
  have := (iteratedFDeriv ℝ 2 g Z).le_opNorm ![ev3 a, ev3 b]
  rw [iteratedFDeriv_two_apply] at this
  simpa [Fin.prod_univ_two, norm_ev3] using this

/-- Derivative bounds (orders `≤ 2`) of the primitive of a periodic mean-zero function, from bounds of the
function and its first two derivatives along the vertical line through `Y`. -/
theorem Ipr_iter_bound {g : E3a → ℝ} {T : ℝ} (hg : PerZ g T) (hT : 0 < T) {Y : E3a}
    (hY : Y 0 ^ 2 + Y 1 ^ 2 ≠ 0) (B0 B1 B2 : ℝ)
    (hb0 : ∀ t, ‖iteratedFDeriv ℝ 0 g (mk3 (Y 0) (Y 1) t)‖ ≤ B0)
    (hb1 : ∀ t, ‖iteratedFDeriv ℝ 1 g (mk3 (Y 0) (Y 1) t)‖ ≤ B1)
    (hb2 : ∀ t, ‖iteratedFDeriv ℝ 2 g (mk3 (Y 0) (Y 1) t)‖ ≤ B2) :
    ‖iteratedFDeriv ℝ 0 (Ipr g) Y‖ ≤ T * B0 ∧ ‖iteratedFDeriv ℝ 1 (Ipr g) Y‖ ≤ 3 * (B0 + T * B1) ∧
      ‖iteratedFDeriv ℝ 2 (Ipr g) Y‖ ≤ 9 * (B1 + T * B2) := by
  have hB0 : 0 ≤ B0 := (norm_nonneg _).trans (hb0 0)
  have hB1 : 0 ≤ B1 := (norm_nonneg _).trans (hb1 0)
  have hB2 : 0 ≤ B2 := (norm_nonneg _).trans (hb2 0)
  have hdg : ∀ a, PerZ (fun Z => fderiv ℝ g Z (ev3 a)) T := fun a => hg.deriv a
  have hgY : |g Y| ≤ B0 := by
    have := hb0 (Y 2)
    rw [mk3_self, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
    exact this
  have hdY : ∀ a, |fderiv ℝ g Y (ev3 a)| ≤ B1 := fun a => by
    have := hb1 (Y 2)
    rw [mk3_self] at this
    exact (abs_fderiv1_le g Y a).trans this
  have hd1 : ∀ a (t : ℝ), |fderiv ℝ g (mk3 (Y 0) (Y 1) t) (ev3 a)| ≤ B1 := fun a t =>
    (abs_fderiv1_le g _ a).trans (hb1 t)
  have hd2 : ∀ a b (t : ℝ), |fderiv ℝ (fun Z' => fderiv ℝ g Z' (ev3 b)) (mk3 (Y 0) (Y 1) t) (ev3 a)| ≤ B2 :=
    fun a b t => (abs_fderiv2_le g _ (contDiffAt_of_PerZ hg (axisFree_mk3 hY t)) a b).trans (hb2 t)
  -- order 0
  have h0 : |Ipr g Y| ≤ T * B0 := Ipr_abs_le hg hT hY B0 (fun t => by
    have := hb0 t
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this)
  -- first derivatives
  have e1 : ∀ a : Fin 3, |fderiv ℝ (Ipr g) Y (ev3 a)| ≤ B0 + T * B1 := fun a => by
    by_cases ha : a = 2
    · subst ha
      rw [fderiv_Ipr_z hg hY]
      nlinarith [mul_nonneg hT.le hB1]
    · rw [fderiv_Ipr_xy hg hY a ha]
      have := Ipr_abs_le (hdg a) hT hY B1 (fun t => hd1 a t)
      nlinarith
  -- second derivatives
  have hfun : ∀ b : Fin 3, ∀ Z : E3a, Z 0 ^ 2 + Z 1 ^ 2 ≠ 0 →
      fderiv ℝ (Ipr g) Z (ev3 b) = (if b = 2 then g Z else Ipr (fun Z' => fderiv ℝ g Z' (ev3 b)) Z) := fun b Z hZ => by
    by_cases hb : b = 2
    · subst hb; simp [fderiv_Ipr_z hg hZ]
    · simp [hb, fderiv_Ipr_xy hg hZ b hb]
  have e2 : ∀ a b : Fin 3, |fderiv ℝ (fun Z => fderiv ℝ (Ipr g) Z (ev3 b)) Y (ev3 a)| ≤ B1 + T * B2 := fun a b => by
    have hev : (fun Z => fderiv ℝ (Ipr g) Z (ev3 b)) =ᶠ[nhds Y]
        (if b = 2 then g else fun Z' => Ipr (fun Z'' => fderiv ℝ g Z'' (ev3 b)) Z') := by
      filter_upwards [isOpen_axisFree.mem_nhds hY] with Z hZ
      rw [hfun b Z hZ]
      by_cases hb : b = 2 <;> simp [hb]
    rw [hev.fderiv_eq]
    by_cases hb : b = 2
    · simp only [hb, if_true]
      exact (hdY a).trans (by nlinarith [mul_nonneg hT.le hB2])
    · simp only [hb, if_false]
      by_cases ha : a = 2
      · subst ha
        rw [fderiv_Ipr_z (hdg b) hY]
        exact (hdY b).trans (by nlinarith [mul_nonneg hT.le hB2])
      · rw [fderiv_Ipr_xy (hdg b) hY a ha]
        have := Ipr_abs_le ((hdg b).deriv a) hT hY B2 (fun t => hd2 a b t)
        nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact h0
  · exact (norm_iter1_le _ _ _ e1)
  · exact norm_iter2_le _ Y ((contDiffOn_Ipr hg).contDiffAt (isOpen_axisFree.mem_nhds hY)) _ e2

end EinsteinSmallDiameter.Approx.BulkTorsion
