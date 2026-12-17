import EinsteinSmallDiameter.AHBuild.Defs

open scoped ContDiff
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Construction.AHEndModel

namespace EinsteinSmallDiameter.AHBuild

/-!
# G-stereo, part 1: the algebra of `Sinv` and `stereo` (helper file of `AHBuild/Stereo.lean`)

Explicit entries of `Sinv y`, `OnS4`, the pole, `stereo ∘ Sinv = id`, `Sinv ∘ stereo = id`. The announced
statements of this part live under their announced names in `AHBuild` (`Stereo.lean` imports this file).
-/

/-- The unit sphere `S⁴` of `Sym₀(3)`: symmetric, trace `0`, `tr(S²) = 1` (= Frobenius norm `1`). -/
def OnS4 (S : M3) : Prop := (∀ i j, S i j = S j i) ∧ mtr S = 0 ∧ mtr (mmul S S) = 1

theorem ycoord_apply (a : Fin 4) (y : E4) : ycoord a y = (show EuclideanSpace ℝ (Fin 4) from y) a := rfl

theorem norm_sq_E4 (y : E4) : ‖y‖ ^ 2 = ∑ a, ycoord a y ^ 2 := by
  have : ‖(show EuclideanSpace ℝ (Fin 4) from y)‖ ^ 2 = ∑ a, ‖(show EuclideanSpace ℝ (Fin 4) from y) a‖ ^ 2 :=
    EuclideanSpace.norm_sq_eq _
  refine this.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [Real.norm_eq_abs, sq_abs]
  rfl

theorem ebas_00 : ebas 0 0 0 = 1 / Real.sqrt 2 := by simp [ebas, mdiag]
theorem pole_00 : pole 0 0 = 1 / Real.sqrt 6 := by simp [pole, mdiag]

theorem Sinv_apply (y : E4) (i j : Fin 3) :
    Sinv y i j = (‖y‖ ^ 2 + 1)⁻¹ * (2 * ∑ a, ycoord a y * ebas a i j + (‖y‖ ^ 2 - 1) * pole i j) := by
  unfold Sinv
  simp [Finset.sum_apply, Finset.mul_sum]

theorem Sinv_00 (y : E4) : Sinv y 0 0 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 0 y * (1 / Real.sqrt 2)) + (‖y‖ ^ 2 - 1) * (1 / Real.sqrt 6)) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_11 (y : E4) : Sinv y 1 1 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 0 y * (-1 / Real.sqrt 2)) + (‖y‖ ^ 2 - 1) * (1 / Real.sqrt 6)) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_22 (y : E4) : Sinv y 2 2 = (‖y‖ ^ 2 + 1)⁻¹ * ((‖y‖ ^ 2 - 1) * (-2 / Real.sqrt 6)) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_01 (y : E4) : Sinv y 0 1 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 1 y * (1 / Real.sqrt 2))) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_10 (y : E4) : Sinv y 1 0 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 1 y * (1 / Real.sqrt 2))) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_02 (y : E4) : Sinv y 0 2 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 2 y * (1 / Real.sqrt 2))) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_20 (y : E4) : Sinv y 2 0 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 2 y * (1 / Real.sqrt 2))) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_12 (y : E4) : Sinv y 1 2 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 3 y * (1 / Real.sqrt 2))) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem Sinv_21 (y : E4) : Sinv y 2 1 = (‖y‖ ^ 2 + 1)⁻¹ * (2 * (ycoord 3 y * (1 / Real.sqrt 2))) := by
  rw [Sinv_apply]; simp [Fin.sum_univ_four, ebas, mdiag, symUnit, pole]

theorem norm_sq_four (y : E4) :
    ‖y‖ ^ 2 = ycoord 0 y ^ 2 + ycoord 1 y ^ 2 + ycoord 2 y ^ 2 + ycoord 3 y ^ 2 := by
  rw [norm_sq_E4, Fin.sum_univ_four]

theorem sqrt2_facts : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrt6_facts : (1 / Real.sqrt 6) ^ 2 = 1 / 6 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem Sinv_norm' (y : E4) : mtr (mmul (Sinv y) (Sinv y)) = 1 := by
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  have hp := sqrt2_facts
  have hq := sqrt6_facts
  have e1 : (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  have e2 : (-2 : ℝ) / Real.sqrt 6 = -2 * (1 / Real.sqrt 6) := by ring
  simp only [mtr, mmul, Fin.sum_univ_three, Sinv_00, Sinv_11, Sinv_22, Sinv_01, Sinv_10, Sinv_02,
    Sinv_20, Sinv_12, Sinv_21, e1, e2]
  generalize 1 / Real.sqrt 2 = p at *
  generalize 1 / Real.sqrt 6 = q at *
  have hN := norm_sq_four y
  generalize ‖y‖ ^ 2 = N at *
  generalize ycoord 0 y = y0 at *
  generalize ycoord 1 y = y1 at *
  generalize ycoord 2 y = y2 at *
  generalize ycoord 3 y = y3 at *
  have key : (2 * (y0 * p) + (N - 1) * q) * (2 * (y0 * p) + (N - 1) * q) +
      (2 * (y1 * p)) * (2 * (y1 * p)) + (2 * (y2 * p)) * (2 * (y2 * p)) +
      ((2 * (y1 * p)) * (2 * (y1 * p)) + (2 * (y0 * (-p)) + (N - 1) * q) * (2 * (y0 * (-p)) + (N - 1) * q) +
        (2 * (y3 * p)) * (2 * (y3 * p))) +
      ((2 * (y2 * p)) * (2 * (y2 * p)) + (2 * (y3 * p)) * (2 * (y3 * p)) +
        ((N - 1) * (-2 * q)) * ((N - 1) * (-2 * q))) = (N + 1) ^ 2 := by
    subst hN
    linear_combination (8 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2)) * hp +
      (6 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 - 1) ^ 2) * hq
  have hD' : N + 1 ≠ 0 := by rw [hN]; positivity
  field_simp
  linear_combination key

theorem mtr_pole_gen (S : M3) :
    mtr (mmul S pole) = 1 / Real.sqrt 6 * S 0 0 + 1 / Real.sqrt 6 * S 1 1 + (-2 / Real.sqrt 6) * S 2 2 := by
  simp [mtr, mmul, Fin.sum_univ_three, pole, mdiag]
  ring

theorem mtr_ebas0_gen (S : M3) :
    mtr (mmul S (ebas 0)) = 1 / Real.sqrt 2 * S 0 0 + (-1 / Real.sqrt 2) * S 1 1 := by
  simp [mtr, mmul, Fin.sum_univ_three, ebas, mdiag]
  ring

theorem mtr_ebas1_gen (S : M3) :
    mtr (mmul S (ebas 1)) = 1 / Real.sqrt 2 * (S 0 1 + S 1 0) := by
  simp [mtr, mmul, Fin.sum_univ_three, ebas, symUnit]
  ring

theorem mtr_ebas2_gen (S : M3) :
    mtr (mmul S (ebas 2)) = 1 / Real.sqrt 2 * (S 0 2 + S 2 0) := by
  simp [mtr, mmul, Fin.sum_univ_three, ebas, symUnit]
  ring

theorem mtr_ebas3_gen (S : M3) :
    mtr (mmul S (ebas 3)) = 1 / Real.sqrt 2 * (S 1 2 + S 2 1) := by
  simp [mtr, mmul, Fin.sum_univ_three, ebas, symUnit]
  ring

theorem onS4_sum_sq {S : M3} (hS : OnS4 S) :
    mtr (mmul S (ebas 0)) ^ 2 + mtr (mmul S (ebas 1)) ^ 2 + mtr (mmul S (ebas 2)) ^ 2 +
      mtr (mmul S (ebas 3)) ^ 2 + mtr (mmul S pole) ^ 2 = 1 := by
  obtain ⟨hsym, htr, hn⟩ := hS
  have hp := sqrt2_facts
  have hq := sqrt6_facts
  rw [mtr_ebas0_gen, mtr_ebas1_gen, mtr_ebas2_gen, mtr_ebas3_gen, mtr_pole_gen]
  simp only [mtr, mmul, Fin.sum_univ_three] at htr hn
  have e1 : (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  have e2 : (-2 : ℝ) / Real.sqrt 6 = -2 * (1 / Real.sqrt 6) := by ring
  rw [e1, e2]
  rw [hsym 1 0, hsym 2 0, hsym 2 1] at hn
  rw [hsym 1 0, hsym 2 0, hsym 2 1]
  generalize 1 / Real.sqrt 2 = p at *
  generalize 1 / Real.sqrt 6 = q at *
  have h22 : S 2 2 = -S 0 0 - S 1 1 := by linarith
  rw [h22] at hn ⊢
  linear_combination hn + (S 0 0 - S 1 1) ^ 2 * hp + (S 0 1 + S 0 1) ^ 2 * hp + (S 0 2 + S 0 2) ^ 2 * hp +
    (S 1 2 + S 1 2) ^ 2 * hp + (3 * S 0 0 + 3 * S 1 1) ^ 2 * hq

theorem onS4_pole : OnS4 pole := by
  have hq := sqrt6_facts
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [pole, mdiag]
  · simp only [mtr, Fin.sum_univ_three]
    simp [pole, mdiag]
    ring
  · simp only [mtr, mmul, Fin.sum_univ_three]
    simp [pole, mdiag]
    have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    have h0 : Real.sqrt 6 ≠ 0 := by positivity
    field_simp
    linarith

theorem mtr_pole_lt {S : M3} (hS : OnS4 S) (hne : S ≠ pole) : mtr (mmul S pole) < 1 := by
  by_contra hcon
  push_neg at hcon
  have hs := onS4_sum_sq hS
  obtain ⟨hsym, htr, hn⟩ := hS
  have hp := sqrt2_facts
  have hq := sqrt6_facts
  have hτ2 : 1 ≤ mtr (mmul S pole) ^ 2 := by nlinarith
  have h0 : mtr (mmul S (ebas 0)) = 0 := by
    have : mtr (mmul S (ebas 0)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (mtr (mmul S (ebas 0))), sq_nonneg (mtr (mmul S (ebas 1))),
        sq_nonneg (mtr (mmul S (ebas 2))), sq_nonneg (mtr (mmul S (ebas 3)))]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have h1 : mtr (mmul S (ebas 1)) = 0 := by
    have : mtr (mmul S (ebas 1)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (mtr (mmul S (ebas 0))), sq_nonneg (mtr (mmul S (ebas 1))),
        sq_nonneg (mtr (mmul S (ebas 2))), sq_nonneg (mtr (mmul S (ebas 3)))]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have h2 : mtr (mmul S (ebas 2)) = 0 := by
    have : mtr (mmul S (ebas 2)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (mtr (mmul S (ebas 0))), sq_nonneg (mtr (mmul S (ebas 1))),
        sq_nonneg (mtr (mmul S (ebas 2))), sq_nonneg (mtr (mmul S (ebas 3)))]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have h3 : mtr (mmul S (ebas 3)) = 0 := by
    have : mtr (mmul S (ebas 3)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (mtr (mmul S (ebas 0))), sq_nonneg (mtr (mmul S (ebas 1))),
        sq_nonneg (mtr (mmul S (ebas 2))), sq_nonneg (mtr (mmul S (ebas 3)))]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  have hτ : mtr (mmul S pole) = 1 := by nlinarith
  rw [mtr_ebas0_gen] at h0
  rw [mtr_ebas1_gen] at h1
  rw [mtr_ebas2_gen] at h2
  rw [mtr_ebas3_gen] at h3
  rw [mtr_pole_gen] at hτ
  simp only [mtr, Fin.sum_univ_three] at htr
  apply hne
  have e1 : (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  have e2 : (-2 : ℝ) / Real.sqrt 6 = -2 * (1 / Real.sqrt 6) := by ring
  rw [e1] at h0
  rw [e2] at hτ
  have pole_e : ∀ i j, pole i j = if i = j then ![1 / Real.sqrt 6, 1 / Real.sqrt 6, -2 * (1 / Real.sqrt 6)] i else 0 := by
    intro i j
    simp only [pole, mdiag]
    rw [e2]
  have hp0 : 1 / Real.sqrt 2 ≠ 0 := by positivity
  have hq0 : 1 / Real.sqrt 6 ≠ 0 := by positivity
  generalize 1 / Real.sqrt 2 = p at *
  generalize 1 / Real.sqrt 6 = q at *
  have s01 : S 0 1 = 0 := by
    have := (mul_eq_zero.mp h1).resolve_left hp0
    rw [hsym 1 0] at this; linarith
  have s02 : S 0 2 = 0 := by
    have := (mul_eq_zero.mp h2).resolve_left hp0
    rw [hsym 2 0] at this; linarith
  have s12 : S 1 2 = 0 := by
    have := (mul_eq_zero.mp h3).resolve_left hp0
    rw [hsym 2 1] at this; linarith
  have s11 : S 1 1 = S 0 0 := by
    have : p * (S 0 0 - S 1 1) = 0 := by linarith
    have := (mul_eq_zero.mp this).resolve_left hp0
    linarith
  have s22 : S 2 2 = -2 * S 0 0 := by linarith
  have s00 : S 0 0 = q := by
    have : q * (S 0 0 - q) = 0 := by
      rw [s11, s22] at hτ
      nlinarith
    have := (mul_eq_zero.mp this).resolve_left hq0
    linarith
  funext i j
  rw [pole_e]
  fin_cases i <;> fin_cases j <;> simp [s01, s02, s12, s11, s22, s00, hsym 1 0, hsym 2 0, hsym 2 1]

theorem mdet_pole : mdet pole = -1 / (3 * Real.sqrt 6) := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 6 ≠ 0 := by positivity
  simp [mdet, Matrix.det_fin_three, pole, mdiag]
  field_simp
  nlinarith

theorem mtr_pole_lt_of_mdet_ne {S : M3} (hS : OnS4 S) (hd : mdet S ≠ -1 / (3 * Real.sqrt 6)) :
    mtr (mmul S pole) < 1 := by
  apply mtr_pole_lt hS
  rintro rfl
  exact hd mdet_pole

theorem mtr_mmul_self_eq_sum {S : M3} (hS : ∀ i j, S i j = S j i) :
    mtr (mmul S S) = ∑ i, ∑ j, S i j ^ 2 := by
  simp only [mtr, mmul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hS j i]; ring

theorem Sinv_symm (y : E4) (i j : Fin 3) : Sinv y i j = Sinv y j i := by
  fin_cases i <;> fin_cases j <;> simp [Sinv_01, Sinv_10, Sinv_02, Sinv_20, Sinv_12, Sinv_21]

theorem Sinv_trace (y : E4) : mtr (Sinv y) = 0 := by
  have e2 : (-2 : ℝ) / Real.sqrt 6 = -2 * (1 / Real.sqrt 6) := by ring
  simp only [mtr, Fin.sum_univ_three, Sinv_00, Sinv_11, Sinv_22, e2]
  ring

theorem Sinv_norm (y : E4) : mtr (mmul (Sinv y) (Sinv y)) = 1 := Sinv_norm' y

theorem onS4_Sinv (y : E4) : OnS4 (Sinv y) := ⟨Sinv_symm y, Sinv_trace y, Sinv_norm y⟩

theorem Sinv_frobenius (y : E4) : ∑ i, ∑ j, Sinv y i j ^ 2 = 1 := by
  rw [← mtr_mmul_self_eq_sum (Sinv_symm y)]; exact Sinv_norm y

theorem Sinv_mtr_pole_eq (y : E4) :
    mtr (mmul (Sinv y) pole) = (‖y‖ ^ 2 - 1) / (‖y‖ ^ 2 + 1) := by
  have hq := sqrt6_facts
  have e2 : (-2 : ℝ) / Real.sqrt 6 = -2 * (1 / Real.sqrt 6) := by ring
  rw [mtr_pole_gen, Sinv_00, Sinv_11, Sinv_22]
  have e1 : (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  rw [e2, e1]
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  generalize 1 / Real.sqrt 6 = q at *
  generalize 1 / Real.sqrt 2 = p at *
  generalize ‖y‖ ^ 2 = N at *
  field_simp
  linear_combination (6 * (N - 1) * (1 : ℝ)) * hq

theorem Sinv_mtr_pole_lt (y : E4) : mtr (mmul (Sinv y) pole) < 1 := by
  rw [Sinv_mtr_pole_eq]
  have : 0 < ‖y‖ ^ 2 + 1 := by positivity
  rw [div_lt_one this]; linarith

theorem Sinv_ne_pole (y : E4) : Sinv y ≠ pole := by
  intro h
  have h1 := Sinv_mtr_pole_lt y
  rw [h] at h1
  have := onS4_pole.2.2
  linarith

theorem E4_ext {x y : E4} (h : ∀ a, ycoord a x = ycoord a y) : x = y := by
  have : (show EuclideanSpace ℝ (Fin 4) from x) = (show EuclideanSpace ℝ (Fin 4) from y) :=
    PiLp.ext fun a => h a
  exact this

theorem ycoord_stereo (S : M3) (a : Fin 4) :
    ycoord a (stereo S) = mtr (mmul S (ebas a)) / (1 - mtr (mmul S pole)) := by
  unfold stereo
  rfl

theorem Sinv_tebas0 (y : E4) :
    mtr (mmul (Sinv y) (ebas 0)) = 2 * ycoord 0 y / (‖y‖ ^ 2 + 1) := by
  have hp := sqrt2_facts
  have e1 : (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  rw [mtr_ebas0_gen, Sinv_00, Sinv_11, e1]
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  generalize 1 / Real.sqrt 2 = p at *
  generalize 1 / Real.sqrt 6 = q at *
  generalize ‖y‖ ^ 2 = N at *
  field_simp
  linear_combination (4 * ycoord 0 y) * hp

theorem Sinv_tebas1 (y : E4) :
    mtr (mmul (Sinv y) (ebas 1)) = 2 * ycoord 1 y / (‖y‖ ^ 2 + 1) := by
  have hp := sqrt2_facts
  rw [mtr_ebas1_gen, Sinv_01, Sinv_10]
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  generalize 1 / Real.sqrt 2 = p at *
  generalize ‖y‖ ^ 2 = N at *
  field_simp
  linear_combination (2 * ycoord 1 y) * hp

theorem Sinv_tebas2 (y : E4) :
    mtr (mmul (Sinv y) (ebas 2)) = 2 * ycoord 2 y / (‖y‖ ^ 2 + 1) := by
  have hp := sqrt2_facts
  rw [mtr_ebas2_gen, Sinv_02, Sinv_20]
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  generalize 1 / Real.sqrt 2 = p at *
  generalize ‖y‖ ^ 2 = N at *
  field_simp
  linear_combination (2 * ycoord 2 y) * hp

theorem Sinv_tebas3 (y : E4) :
    mtr (mmul (Sinv y) (ebas 3)) = 2 * ycoord 3 y / (‖y‖ ^ 2 + 1) := by
  have hp := sqrt2_facts
  rw [mtr_ebas3_gen, Sinv_12, Sinv_21]
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  generalize 1 / Real.sqrt 2 = p at *
  generalize ‖y‖ ^ 2 = N at *
  field_simp
  linear_combination (2 * ycoord 3 y) * hp

theorem Sinv_tebas (y : E4) (a : Fin 4) :
    mtr (mmul (Sinv y) (ebas a)) = 2 * ycoord a y / (‖y‖ ^ 2 + 1) := by
  fin_cases a
  · exact Sinv_tebas0 y
  · exact Sinv_tebas1 y
  · exact Sinv_tebas2 y
  · exact Sinv_tebas3 y

theorem stereo_Sinv (y : E4) : stereo (Sinv y) = y := by
  apply E4_ext
  intro a
  rw [ycoord_stereo, Sinv_tebas, Sinv_mtr_pole_eq]
  have hD : ‖y‖ ^ 2 + 1 ≠ 0 := by positivity
  generalize ‖y‖ ^ 2 = N at *
  field_simp
  ring

theorem Sinv_injective : Function.Injective Sinv := fun x y h => by
  rw [← stereo_Sinv x, ← stereo_Sinv y, h]

theorem alg_A1 (τ t p q : ℝ) (h : 1 - τ ≠ 0) :
    ((1 + τ) / (1 - τ) + 1)⁻¹ * (2 * (t / (1 - τ) * p) + ((1 + τ) / (1 - τ) - 1) * q) = t * p + τ * q := by
  have h2 : (1 + τ) / (1 - τ) + 1 = 2 / (1 - τ) := by field_simp; ring
  rw [h2]; field_simp; ring

theorem alg_A2 (τ t p q : ℝ) (h : 1 - τ ≠ 0) :
    ((1 + τ) / (1 - τ) + 1)⁻¹ * (2 * (t / (1 - τ) * (-p)) + ((1 + τ) / (1 - τ) - 1) * q) = -(t * p) + τ * q := by
  have h2 : (1 + τ) / (1 - τ) + 1 = 2 / (1 - τ) := by field_simp; ring
  rw [h2]; field_simp; ring

theorem alg_A3 (τ q : ℝ) (h : 1 - τ ≠ 0) :
    ((1 + τ) / (1 - τ) + 1)⁻¹ * (((1 + τ) / (1 - τ) - 1) * (-2 * q)) = -2 * τ * q := by
  have h2 : (1 + τ) / (1 - τ) + 1 = 2 / (1 - τ) := by field_simp; ring
  rw [h2]; field_simp; ring

theorem alg_A4 (τ t p : ℝ) (h : 1 - τ ≠ 0) :
    ((1 + τ) / (1 - τ) + 1)⁻¹ * (2 * (t / (1 - τ) * p)) = t * p := by
  have h2 : (1 + τ) / (1 - τ) + 1 = 2 / (1 - τ) := by field_simp; ring
  rw [h2]; field_simp

theorem Sinv_stereo {S : M3} (hS : OnS4 S) (hne : S ≠ pole) : Sinv (stereo S) = S := by
  have hτ := mtr_pole_lt hS hne
  have hs := onS4_sum_sq hS
  have hc : 1 - mtr (mmul S pole) ≠ 0 := by linarith
  have hp := sqrt2_facts
  have hq := sqrt6_facts
  have hy := ycoord_stereo S
  have hN : ‖stereo S‖ ^ 2 = (1 + mtr (mmul S pole)) / (1 - mtr (mmul S pole)) := by
    rw [norm_sq_four, hy 0, hy 1, hy 2, hy 3]
    field_simp
    linear_combination hs
  obtain ⟨hsym, htr, hn⟩ := hS
  have e1 : (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) := by ring
  have e2 : (-2 : ℝ) / Real.sqrt 6 = -2 * (1 / Real.sqrt 6) := by ring
  simp only [mtr, Fin.sum_univ_three] at htr
  have h22 : S 2 2 = -S 0 0 - S 1 1 := by linarith
  have t0 := mtr_ebas0_gen S
  have t1 := mtr_ebas1_gen S
  have t2 := mtr_ebas2_gen S
  have t3 := mtr_ebas3_gen S
  have t4 := mtr_pole_gen S
  rw [e1] at t0
  rw [e2] at t4
  rw [hsym 1 0] at t1
  rw [hsym 2 0] at t2
  rw [hsym 2 1] at t3
  have e00 : Sinv (stereo S) 0 0 = S 0 0 := by
    rw [Sinv_00, hy 0, hN, alg_A1 _ _ _ _ hc, t0, t4, h22]
    linear_combination (S 0 0 - S 1 1) * hp + (3 * (S 0 0 + S 1 1)) * hq
  have e11 : Sinv (stereo S) 1 1 = S 1 1 := by
    rw [Sinv_11, hy 0, e1, hN, alg_A2 _ _ _ _ hc, t0, t4, h22]
    linear_combination (-(S 0 0 - S 1 1)) * hp + (3 * (S 0 0 + S 1 1)) * hq
  have e22 : Sinv (stereo S) 2 2 = S 2 2 := by
    rw [Sinv_22, hN, e2, alg_A3 _ _ hc, t4, h22]
    linear_combination (-6 * (S 0 0 + S 1 1)) * hq
  have e01 : Sinv (stereo S) 0 1 = S 0 1 := by
    rw [Sinv_01, hy 1, hN, alg_A4 _ _ _ hc, t1]
    linear_combination (2 * S 0 1) * hp
  have e10 : Sinv (stereo S) 1 0 = S 1 0 := by
    rw [Sinv_10, hy 1, hN, alg_A4 _ _ _ hc, t1, hsym 1 0]
    linear_combination (2 * S 0 1) * hp
  have e02 : Sinv (stereo S) 0 2 = S 0 2 := by
    rw [Sinv_02, hy 2, hN, alg_A4 _ _ _ hc, t2]
    linear_combination (2 * S 0 2) * hp
  have e20 : Sinv (stereo S) 2 0 = S 2 0 := by
    rw [Sinv_20, hy 2, hN, alg_A4 _ _ _ hc, t2, hsym 2 0]
    linear_combination (2 * S 0 2) * hp
  have e12 : Sinv (stereo S) 1 2 = S 1 2 := by
    rw [Sinv_12, hy 3, hN, alg_A4 _ _ _ hc, t3]
    linear_combination (2 * S 1 2) * hp
  have e21 : Sinv (stereo S) 2 1 = S 2 1 := by
    rw [Sinv_21, hy 3, hN, alg_A4 _ _ _ hc, t3, hsym 2 1]
    linear_combination (2 * S 1 2) * hp
  funext i j
  fin_cases i <;> fin_cases j <;>
    first
      | exact e00 | exact e01 | exact e02 | exact e10 | exact e11
      | exact e12 | exact e20 | exact e21 | exact e22

theorem Sinv_stereo_of_mdet_ne {S : M3} (hS : OnS4 S) (hd : mdet S ≠ -1 / (3 * Real.sqrt 6)) :
    Sinv (stereo S) = S :=
  Sinv_stereo hS (by rintro rfl; exact hd mdet_pole)

theorem stereo_injOn : Set.InjOn stereo {S : M3 | OnS4 S ∧ S ≠ pole} := by
  rintro S ⟨hS, hne⟩ T ⟨hT, hne'⟩ h
  rw [← Sinv_stereo hS hne, ← Sinv_stereo hT hne', h]

end EinsteinSmallDiameter.AHBuild
