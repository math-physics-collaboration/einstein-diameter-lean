import EinsteinSmallDiameter.Approx.CFBoundAux9

/-!
# The parallel gradients `(dh_F)_∥`: calculus and the array term (helper of `bt_par_bound`)

* `Dop_append`, `DIter_append`, `DIter_zero`: iterated frame derivatives of `l ++ l'`;
* `cfb_prod_bound`: derivative bound of a product of two functions with `s`-weighted bounds;
* `Aarr_iter_nolog`: for `1 ≤ k ≤ 3`, `‖D^k Aarr‖ ≤ Cε(L_T + ρ_X)^{-k}` (NO logarithm: the log growth of `arrayPot` is `z`-independent);
* `cpar`: the coefficient of `∂_z` in `E_a`, `a ∈ {1,2,3}` (`E₁ = 0`, `E₂ = −2m̃X⁵∂_z`, `E₃ = −2m̃X⁴∂_z`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

section Append

variable {C : Type*} [NormedAddCommGroup C] [NormedSpace ℝ C]

theorem Dop_append (W : Fin 6 → C → C) (l l' : List (Fin 6)) (g : C → ℝ) :
    Dop W (l ++ l') g = Dop W l (Dop W l' g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext c
    show fderiv ℝ (Dop W (l ++ l') g) c (W a c) = fderiv ℝ (Dop W l (Dop W l' g)) c (W a c)
    rw [ih]

theorem DIter_append (P : Params) (l l' : List (Fin 6)) (g : E6 → ℝ) :
    DIter P (l ++ l') g = DIter P l (DIter P l' g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    show fderiv ℝ (DIter P (l ++ l') g) z (Xf P a z) = fderiv ℝ (DIter P l (DIter P l' g)) z (Xf P a z)
    rw [ih]

theorem DIter_zero (P : Params) (l : List (Fin 6)) : DIter P l (fun _ : E6 => (0 : ℝ)) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    funext z
    show fderiv ℝ (DIter P l (fun _ : E6 => (0 : ℝ))) z (Xf P a z) = 0
    rw [ih]; simp

end Append

section Prod

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Product of two `s`-weighted functions: `‖D^n(fg)‖ ≤ 8 B_f B_g s^{-n}` (`n ≤ 3`). -/
theorem cfb_prod_bound (f g : E → ℝ) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (x : E) (hx : x ∈ U) (s Bf Bg : ℝ) (hs : 0 < s) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (n : ℕ) (hn : n ≤ 3) (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ Bf * s⁻¹ ^ i)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ Bg * s⁻¹ ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ 8 * Bf * Bg * s⁻¹ ^ n := by
  have key := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) hf hg hU.uniqueDiffOn (x := x) hx
    (n := n) (N := ∞) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hU hx] at key
  simp only [iteratedFDerivWithin_of_isOpen _ hU hx] at key
  have e : (fun y => f y * g y) = f * g := rfl
  rw [e]
  refine key.trans ?_
  have hsp : 0 ≤ s⁻¹ := inv_nonneg.2 hs.le
  have hterm : ∀ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ ≤
        (n.choose i : ℝ) * (Bf * Bg * s⁻¹ ^ n) := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hfb i (by omega)
    have h2 := hgb (n - i) (by omega)
    have e2 : s⁻¹ ^ i * s⁻¹ ^ (n - i) = s⁻¹ ^ n := by rw [← pow_add, show i + (n - i) = n by omega]
    calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
        ≤ (n.choose i : ℝ) * (Bf * s⁻¹ ^ i) * (Bg * s⁻¹ ^ (n - i)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2 (norm_nonneg _) (by positivity)
      _ = (n.choose i : ℝ) * (Bf * Bg * (s⁻¹ ^ i * s⁻¹ ^ (n - i))) := by ring
      _ = _ := by rw [e2]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, show (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = 2 ^ n by
    exact_mod_cast Nat.sum_range_choose n]
  have h8 : (2 : ℝ) ^ n ≤ 8 := by
    calc (2 : ℝ) ^ n ≤ 2 ^ 3 := pow_le_pow_right₀ (by norm_num) hn
      _ = 8 := by norm_num
  have : 0 ≤ Bf * Bg * s⁻¹ ^ n := by positivity
  nlinarith

end Prod

section ArrNoLog

/-- **No logarithm for derivatives of `Aarr`**: for `1 ≤ k ≤ 3` and `X` at distance `≥ L_T/64` from the charges,
`‖D^k Aarr‖ ≤ C ε (L_T + ρ_X)^{-k}` (copy of the `k > 0` branch of `Aarr_iter_bound`, keeping the sharp form). -/
theorem Aarr_iter_nolog : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
    ‖iteratedFDeriv ℝ k (Aarr P) X‖ ≤ C * Scales.ε P * (P.LT + rhoAx X)⁻¹ ^ k := by
  obtain ⟨Ca, hCa0, hCa⟩ := cfb_array_unit
  refine ⟨Ca, hCa0, fun P X hd k hkpos hk => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  set Y := κ • X with hY
  have hρY : rhoAx Y = κ * rhoAx X := fcC_rho_smul κ hκ0.le X
  have hdY : ∀ j : ℤ, 1 / 64 ≤ ‖Y - ((2 * j : ℝ)) • ez‖ := by
    intro j
    have e : Y - ((2 * j : ℝ)) • ez = κ • (X - ((2 * j : ℝ) * P.LT) • ez) := by
      simp only [hY, smul_sub, smul_smul]; congr 2; simp only [hκ]; field_simp
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos hκ0]
    have := hd j
    calc (1 : ℝ) / 64 = κ * (P.LT / 64) := by simp only [hκ]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hκ0.le
  obtain ⟨h0, hk'⟩ := hCa Y hdY
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hnc := notCharge_of_dist P X hd
  have hopen : IsOpen chargesᶜ := Assembly.Potentials.isClosed_charges.isOpen_compl
  have hcd : ContDiffOn ℝ ∞ arrayPot chargesᶜ := Assembly.Potentials.arrayPot_props.1.of_le (by exact_mod_cast le_top)
  let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMX : M X = Y := by simp [M, hY]
  have hcomp : ContDiffAt ℝ k (arrayPot ∘ M) X := by
    have h1 : ContDiffAt ℝ ∞ arrayPot (M X) := by
      rw [hMX]; exact hcd.contDiffAt (hopen.mem_nhds hnc)
    exact (h1.comp X M.contDiff.contDiffAt).of_le (by exact_mod_cast le_top)
  have e : Aarr P = (Scales.ε P • (arrayPot ∘ M)) + fun _ => -(2 * Scales.ε P * Real.eulerMascheroniConstant) := by
    funext X'; simp [Aarr, M, hκ]; ring
  have hsm : ContDiffAt ℝ k (Scales.ε P • (arrayPot ∘ M)) X := ContDiffAt.const_smul (Scales.ε P) hcomp
  rw [e, iteratedFDeriv_add_apply hsm contDiffAt_const, iteratedFDeriv_const_smul_apply hcomp,
    iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply, add_zero, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hε]
  have h1 := cfb_iter_comp_right arrayPot chargesᶜ hopen hcd M X (by rw [hMX]; exact hnc) k
  rw [hMX] at h1
  have h2 := hk' k hkpos hk
  have h3 : ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Ca * (1 + rhoAx Y)⁻¹ ^ k * κ ^ k :=
    h1.trans (mul_le_mul h2 (pow_le_pow_left₀ (norm_nonneg _) hM k) (by positivity)
      (mul_nonneg hCa0 (pow_nonneg (inv_nonneg.2 (by have : 0 ≤ rhoAx Y := Real.sqrt_nonneg _; linarith)) k)))
  have hσe : κ * (1 + rhoAx Y)⁻¹ = σ⁻¹ := by
    rw [hρY, hσ]; simp only [hκ]; field_simp
  have h4 : Ca * (1 + rhoAx Y)⁻¹ ^ k * κ ^ k = Ca * σ⁻¹ ^ k := by
    rw [← hσe, mul_pow]; ring
  rw [h4] at h3
  calc Scales.ε P * ‖iteratedFDeriv ℝ k (arrayPot ∘ M) X‖ ≤ Scales.ε P * (Ca * σ⁻¹ ^ k) :=
        mul_le_mul_of_nonneg_left h3 hε
    _ = _ := by ring

end ArrNoLog

section Coef

/-- Coefficient of `∂_z` in `E_a` on the array coordinates (`a = 0,1,2`): `E₁ = 0`, `E₂ = −2m̃X⁵∂_z`, `E₃ = −2m̃X⁴∂_z`. -/
noncomputable def cpar (P : Params) (a : Fin 6) (X : Assembly.Potentials.E3) : ℝ :=
  if a = 1 then -2 * Scales.mt P * X 1 else if a = 2 then -2 * Scales.mt P * X 0 else 0

theorem wArr_par (P : Params) (a : Fin 6) (ha : a.val < 3) (X : Assembly.Potentials.E3) :
    wArr P a X = cpar P a X • ez := by
  fin_cases a <;> simp [wArr, cpar, ez] at ha ⊢

theorem cpar_abs (P : Params) (a : Fin 6) (X : Assembly.Potentials.E3) :
    |cpar P a X| ≤ 2 * Scales.mt P * rhoAx X := by
  have hm : 0 < Scales.mt P := by unfold Scales.mt; have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  have hρ : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have h0 : |X 0| ≤ rhoAx X := by
    rw [rhoAx]; apply Real.abs_le_sqrt; nlinarith [sq_nonneg (X 1)]
  have h1 : |X 1| ≤ rhoAx X := by
    rw [rhoAx]; apply Real.abs_le_sqrt; nlinarith [sq_nonneg (X 0)]
  unfold cpar
  split_ifs
  · rw [abs_mul, abs_mul]; simp only [abs_neg, abs_two, abs_of_pos hm]
    nlinarith [mul_le_mul_of_nonneg_left h1 hm.le]
  · rw [abs_mul, abs_mul]; simp only [abs_neg, abs_two, abs_of_pos hm]
    nlinarith [mul_le_mul_of_nonneg_left h0 hm.le]
  · simp; positivity

theorem cpar_affine (P : Params) (a : Fin 6) : ∃ L : Assembly.Potentials.E3 →L[ℝ] ℝ,
    cpar P a = (fun X => L X + 0) ∧ ‖L‖ ≤ 2 * Scales.mt P := by
  have hm : 0 < Scales.mt P := by unfold Scales.mt; have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  have hLn : ∀ i : Fin 3, ‖((-2 * Scales.mt P) • (EuclideanSpace.proj i : Assembly.Potentials.E3 →L[ℝ] ℝ))‖
      ≤ 2 * Scales.mt P := by
    intro i
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun X => ?_)
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [abs_mul]
    have : |(EuclideanSpace.proj i : Assembly.Potentials.E3 →L[ℝ] ℝ) X| ≤ ‖X‖ := by
      simpa using PiLp.norm_apply_le X i
    have h2 : |-2 * Scales.mt P| = 2 * Scales.mt P := by rw [abs_mul, abs_neg]; simp [abs_of_pos hm]
    rw [h2]; nlinarith [mul_le_mul_of_nonneg_left this hm.le]
  by_cases h1 : a = 1
  · subst h1
    exact ⟨_, by funext X; simp [cpar], hLn 1⟩
  by_cases h2 : a = 2
  · subst h2
    exact ⟨_, by funext X; simp [cpar], hLn 0⟩
  exact ⟨0, by funext X; simp [cpar, h1, h2], by simp; positivity⟩

/-- Weighted derivative bounds of the coefficient: `‖D^i cpar‖ ≤ (2m̃σ)σ^{-i}`, `σ = L_T + ρ_X`. -/
theorem cpar_iter (P : Params) (a : Fin 6) (X : Assembly.Potentials.E3) :
    ∀ i ≤ 3, ‖iteratedFDeriv ℝ i (cpar P a) X‖ ≤ (2 * Scales.mt P * (P.LT + rhoAx X)) * (P.LT + rhoAx X)⁻¹ ^ i := by
  intro i hi
  have hLT := P.LT_pos
  have hm : 0 < Scales.mt P := by unfold Scales.mt; have := P.LT_pos; have := P.L2_pos; have := P.L3_pos; positivity
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hσ0 : 0 < P.LT + rhoAx X := by positivity
  obtain ⟨L, hL, hLn⟩ := cpar_affine P a
  rw [hL]
  obtain ⟨h1, h2⟩ := aff_iter L (0 : ℝ) X
  interval_cases i
  · simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    have := cpar_abs P a X
    rw [← Real.norm_eq_abs] at this
    rw [hL] at this
    refine this.trans ?_
    nlinarith [mul_pos hm hLT]
  · refine h1.trans (hLn.trans ?_)
    rw [pow_one]
    have : 2 * Scales.mt P * (P.LT + rhoAx X) * (P.LT + rhoAx X)⁻¹ = 2 * Scales.mt P := by field_simp
    rw [this]
  · rw [h2 0]; simp; positivity
  · rw [h2 1]; simp; positivity

end Coef

section Gpar

/-- `H(X) = ∂_z Aarr (X)`. -/
noncomputable def Hpar (P : Params) (X : Assembly.Potentials.E3) : ℝ := fderiv ℝ (Aarr P) X ez

theorem Hpar_iter : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → ∀ j ≤ 2,
    ‖iteratedFDeriv ℝ j (Hpar P) X‖ ≤ C * Scales.ε P * (P.LT + rhoAx X)⁻¹ ^ (j + 1) := by
  obtain ⟨Cn, hCn0, hCn⟩ := Aarr_iter_nolog
  refine ⟨Cn, hCn0, fun P X hd j hj => ?_⟩
  have hnc := notCharge_of_dist P X hd
  have hcd : ContDiffAt ℝ ∞ (fderiv ℝ (Aarr P)) X :=
    (contDiffAt_Aarr P X hnc).fderiv_right (m := ∞) (by simp)
  let L : (Assembly.Potentials.E3 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ez
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun u => ?_)
    have hne : ‖ez‖ = 1 := by simp [ez]
    have := u.le_opNorm ez
    simp only [L, ContinuousLinearMap.apply_apply]
    rw [hne] at this; linarith
  have hH : Hpar P = L ∘ fderiv ℝ (Aarr P) := rfl
  have hcd' : ContDiffAt ℝ (j : ℕ) (fderiv ℝ (Aarr P)) X := hcd.of_le (by exact_mod_cast le_top)
  have h1 := L.norm_iteratedFDeriv_comp_left hcd' (n := j) (by exact_mod_cast le_rfl)
  have h2 : ‖iteratedFDeriv ℝ j (fderiv ℝ (Aarr P)) X‖ = ‖iteratedFDeriv ℝ (j + 1) (Aarr P) X‖ :=
    norm_iteratedFDeriv_fderiv
  rw [hH]
  refine h1.trans ?_
  rw [h2]
  have h3 := hCn P X hd (j + 1) (by omega) (by omega)
  calc ‖L‖ * ‖iteratedFDeriv ℝ (j + 1) (Aarr P) X‖ ≤ 1 * ‖iteratedFDeriv ℝ (j + 1) (Aarr P) X‖ :=
        mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h3

theorem chi_ez (ρ0 : ℝ) (hρ0 : 0 < ρ0) (X : Assembly.Potentials.E3) :
    fderiv ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) X ez = 0 := by
  have hd : DifferentiableAt ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) X :=
    ((contDiff_chiX ρ0 hρ0).differentiable (by simp)) X
  have hline : HasDerivAt (fun t : ℝ => X + t • ez) ez 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const ez).const_add X
    simpa using this
  have h1 := (show HasFDerivAt (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) _ (X + (0 : ℝ) • ez) by
    simpa using hd.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hline
  have hconst : (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / ρ0)) ∘ (fun t : ℝ => X + t • ez) =
      fun _ => cutoff (rhoAx X / ρ0) := by
    funext t
    simp [Function.comp, rhoAx, ez]
  rw [hconst] at h1
  have h2 : HasDerivAt (fun _ : ℝ => cutoff (rhoAx X / ρ0)) 0 0 := hasDerivAt_const _ _
  have := h1.unique h2
  simpa using this

/-- `D_{W_a}Tarr` for `a = 0,1,2`. -/
noncomputable def Ga (P : Params) (a : Fin 6) (X : Assembly.Potentials.E3) : ℝ :=
  fderiv ℝ (Tarr P) X (wArr P a X)

theorem Ga_eq (P : Params) (a : Fin 6) (ha : a.val < 3) (X : Assembly.Potentials.E3)
    (hX : (1 / P.LT) • X ∉ charges) :
    Ga P a X = cpar P a X * (cutoff (rhoAx X / (P.L2 / 4)) * Hpar P X) := by
  have hρ0pos : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  have hdχ : DifferentiableAt ℝ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X :=
    ((contDiff_chiX _ hρ0pos).differentiable (by simp)) X
  have hdA : DifferentiableAt ℝ (Aarr P) X := ((contDiffAt_Aarr P X hX).differentiableAt (by simp))
  unfold Ga
  rw [wArr_par P a ha, map_smul, smul_eq_mul]
  have hT : Tarr P = fun y => cutoff (rhoAx y / (P.L2 / 4)) * Aarr P y := rfl
  have hT' : (fun y => cutoff (rhoAx y / (P.L2 / 4)) * Aarr P y) =
      (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) * Aarr P := rfl
  rw [hT, hT', fderiv_mul hdχ hdA]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [chi_ez _ hρ0pos, mul_zero, add_zero]
  rfl

theorem contDiffOn_Hpar (P : Params) :
    ContDiffOn ℝ ∞ (Hpar P) {X : Assembly.Potentials.E3 | (1 / P.LT) • X ∉ charges} := by
  have hUo : IsOpen {X : Assembly.Potentials.E3 | (1 / P.LT) • X ∉ charges} := by
    have hc : Continuous (fun X : Assembly.Potentials.E3 => (1 / P.LT) • X) := continuous_const_smul _
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hAU : ContDiffOn ℝ ∞ (Aarr P) {X : Assembly.Potentials.E3 | (1 / P.LT) • X ∉ charges} :=
    fun X' hX' => (contDiffAt_Aarr P X' hX').contDiffWithinAt
  have h1 := hAU.fderiv_of_isOpen hUo (m := ∞) (by simp)
  exact h1.clm_apply contDiffOn_const

theorem Ga_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (X : Assembly.Potentials.E3),
    (∀ j : ℤ, P.LT / 64 ≤ ‖X - ((2 * j : ℝ) * P.LT) • ez‖) → rhoAx X ≤ 3 * P.L2 / 4 →
    ∀ a : Fin 6, a.val < 3 → ∀ n ≤ 2,
    ‖iteratedFDeriv ℝ n (Ga P a) X‖ ≤ C * Scales.mt P * Scales.ε P * (P.LT + rhoAx X)⁻¹ ^ n := by
  obtain ⟨Cn, hCn0, hCn⟩ := Hpar_iter
  obtain ⟨Cχ, hCχ0, hCχ⟩ := chiX_bound
  refine ⟨8192 * Cχ * Cn, by positivity, fun P X hd hρb a ha n hn => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  have hm : 0 < Scales.mt P := by unfold Scales.mt; have := P.L3_pos; positivity
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  set σ := P.LT + rhoAx X with hσ
  have hσ0 : 0 < σ := by positivity
  have hσL : σ ≤ P.L2 := by have := P.L2_ge; linarith
  have hnc := notCharge_of_dist P X hd
  set U : Set Assembly.Potentials.E3 := {X | (1 / P.LT) • X ∉ charges} with hU
  have hUo : IsOpen U := by
    have hc : Continuous (fun X : Assembly.Potentials.E3 => (1 / P.LT) • X) := continuous_const_smul _
    exact (Assembly.Potentials.isClosed_charges.isOpen_compl).preimage hc
  have hρ0pos : 0 < P.L2 / 4 := by positivity
  have hχU : ContDiffOn ℝ ∞ (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) U :=
    (contDiff_chiX _ hρ0pos).contDiffOn
  have hHU := contDiffOn_Hpar P
  have hev : Ga P a =ᶠ[nhds X] fun X' => cpar P a X' * (cutoff (rhoAx X' / (P.L2 / 4)) * Hpar P X') :=
    Filter.eventually_of_mem (hUo.mem_nhds hnc) (fun X' hX' => Ga_eq P a ha X' hX')
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hev n).eq_of_nhds]
  have hσp : 0 ≤ σ⁻¹ := inv_nonneg.2 hσ0.le
  have hρ4 : (P.L2 / 4)⁻¹ ≤ 4 * σ⁻¹ := by
    rw [inv_div, show 4 * σ⁻¹ = 4 / σ by ring]
    exact div_le_div_of_nonneg_left (by norm_num) hσ0 hσL
  -- inner product `χ · H`
  have hχb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) X‖ ≤
      (64 * Cχ) * σ⁻¹ ^ i := by
    intro i hi
    have h1 := hCχ (P.L2 / 4) hρ0pos i (by omega) X
    have h3 : ((P.L2 / 4)⁻¹) ^ i ≤ (4 * σ⁻¹) ^ i := pow_le_pow_left₀ (by positivity) hρ4 i
    have h4 : (4 : ℝ) ^ i ≤ 64 := by
      calc (4 : ℝ) ^ i ≤ 4 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 64 := by norm_num
    calc _ ≤ Cχ * (P.L2 / 4)⁻¹ ^ i := h1
      _ ≤ Cχ * (4 * σ⁻¹) ^ i := mul_le_mul_of_nonneg_left h3 hCχ0
      _ = Cχ * (4 ^ i * σ⁻¹ ^ i) := by rw [mul_pow]
      _ ≤ Cχ * (64 * σ⁻¹ ^ i) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (pow_nonneg hσp i)) hCχ0
      _ = _ := by ring
  have hHb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (Hpar P) X‖ ≤ (Cn * Scales.ε P * σ⁻¹) * σ⁻¹ ^ i := by
    intro i hi
    have := hCn P X hd i (by omega)
    calc _ ≤ Cn * Scales.ε P * σ⁻¹ ^ (i + 1) := this
      _ = _ := by rw [pow_succ]; ring
  have hin := cfb_prod_bound (fun X : Assembly.Potentials.E3 => cutoff (rhoAx X / (P.L2 / 4))) (Hpar P) U hUo
    hχU hHU X hnc σ (64 * Cχ) (Cn * Scales.ε P * σ⁻¹) hσ0 (by positivity) (by positivity)
  have hcpar : ContDiff ℝ ∞ (cpar P a) := by
    obtain ⟨L, hL, -⟩ := cpar_affine P a
    rw [hL]; exact L.contDiff.add contDiff_const
  have hχHU : ContDiffOn ℝ ∞ (fun X => cutoff (rhoAx X / (P.L2 / 4)) * Hpar P X) U := hχU.mul hHU
  have hB2 : ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun X => cutoff (rhoAx X / (P.L2 / 4)) * Hpar P X) X‖ ≤
      (8 * (64 * Cχ) * (Cn * Scales.ε P * σ⁻¹)) * σ⁻¹ ^ i := fun i hi =>
    hin i (by omega) (fun j hj => hχb j (hj.trans hi)) (fun j hj => hHb j (hj.trans hi))
  have hout := cfb_prod_bound (cpar P a) (fun X => cutoff (rhoAx X / (P.L2 / 4)) * Hpar P X) U hUo
    hcpar.contDiffOn hχHU X hnc σ (2 * Scales.mt P * σ) (8 * (64 * Cχ) * (Cn * Scales.ε P * σ⁻¹)) hσ0
    (by positivity) (by positivity) n (by omega) (fun i hi => cpar_iter P a X i (by omega)) hB2
  refine hout.trans (le_of_eq ?_)
  have : σ * σ⁻¹ = 1 := by field_simp
  calc 8 * (2 * Scales.mt P * σ) * (8 * (64 * Cχ) * (Cn * Scales.ε P * σ⁻¹)) * σ⁻¹ ^ n
      = 8192 * Cχ * Cn * Scales.mt P * Scales.ε P * (σ * σ⁻¹) * σ⁻¹ ^ n := by ring
    _ = _ := by rw [this]; ring

end Gpar
