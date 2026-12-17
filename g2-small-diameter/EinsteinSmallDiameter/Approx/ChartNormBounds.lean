import EinsteinSmallDiameter.Approx.ChartNormE6
import EinsteinSmallDiameter.Approx.CFBound
import EinsteinSmallDiameter.Approx.BetaBound12

/-!
# `ChartNormBounds`: frame-derivative bounds of `c`, `F` (`ℝ⁶` level) from the library lemmas
-/

open scoped ContDiff Manifold
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem cn_varrho_ge (P : Params) (y : H) (hy : P.LT / 64 ≤ rmin P.L2 P.L3 P.LT y) :
    P.LT / 64 ≤ varrho P y := by
  have hLT := P.LT_pos
  have := lb_ge_LT P
  unfold varrho
  exact le_min hy (by linarith)

/-- `h_F`: frame derivatives of order `≤ 3` at distance `≥ L_T/64` from all planes. -/
theorem cn_hF_dbound (hI : FamilyScales Is) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (F : Fin 4) (y : H)
    (l : List (Fin 6)), l.length ≤ 3 → (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    |efdIter (Is N).P l (hFi (Is N).P F) y| ≤
      C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := cfb_hF_dbound
  refine ⟨C, hC0, fun N F y l hl hy => ?_⟩
  refine hC (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) (famOf F) y l hl (varrho (Is N).P y)
    (cn_varrho_ge _ y hy) (min_le_right _ _) (fun p _ => ?_)
  exact (min_le_left _ _).trans (rmin_le_rPlane _ _ _ p y)

/-- `c_F − 1`: frame derivatives of order `≤ 3`. -/
theorem cn_cF_dbound (hI : FamilyScales Is) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (F : Fin 4) (y : H)
    (l : List (Fin 6)), l.length ≤ 3 → (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    ‖efdIter (Is N).P l (fun y => cF (Is N).P (famOf F) y - 1) y‖ ≤
      C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ l.length := by
  obtain ⟨C, hC0, hC⟩ := cfb_cF_dbound
  refine ⟨C, hC0, fun N F y l hl hy => ?_⟩
  refine hC (Is N).P (hI.L2_eq_L3 N) (hI.gs_eq N) (famOf F) y l hl (varrho (Is N).P y)
    (cn_varrho_ge _ y hy) (min_le_right _ _) (fun p _ => ?_)
  exact (min_le_left _ _).trans (rmin_le_rPlane _ _ _ p y)

/-- the open set `{0 < r_min}` in coordinates -/
def posSet (P : Params) : Set E6 := {z | 0 < rmin P.L2 P.L3 P.LT (toE6.symm z)}

theorem isOpen_posSet (P : Params) : IsOpen (posSet P) :=
  isOpen_lt continuous_const ((continuous_rmin P.L2_pos P.L3_pos P.LT_pos).comp continuous_toE6_symm)

/-- `c` as a function on `ℝ⁶` -/
noncomputable def c6 (P : Params) (w : E6) : Fin 4 → ℝ := cvec P (toE6.symm w)

theorem c6_smooth (P : Params) (h23 : P.L2 = P.L3) : ∀ z ∈ posSet P, ContDiffAt ℝ ∞ (c6 P) z :=
  fun z hz => cvec_smooth_of_rmin P h23 z hz

theorem cn_efdIter_add_const (P : Params) (l : List (Fin 6)) (hl : l ≠ []) (f : H → ℝ) (k : ℝ) (y : H) :
    efdIter P l (fun y => f y + k) y = efdIter P l f y := by
  rw [efdIter_eq_DIter', efdIter_eq_DIter']
  rw [DIter_add_const P (fun w => f (toE6.symm w)) k l hl]

/-- frame derivatives of `c` on `ℝ⁶` (orders one and two). -/
theorem cn_c6_jets (hI : FamilyScales Is) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (y : H),
    (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    (∀ i : Fin 6, ‖DIter (Is N).P [i] (c6 (Is N).P) (toE6 y)‖ ≤
      C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹) ∧
    (∀ i j : Fin 6, ‖DIter (Is N).P [j] (DIter (Is N).P [i] (c6 (Is N).P)) (toE6 y)‖ ≤
      C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := cn_cF_dbound hI
  refine ⟨C, hC0, fun N y hy => ?_⟩
  have hLT := (Is N).P.LT_pos
  have hz : toE6 y ∈ posSet (Is N).P := by
    show 0 < rmin _ _ _ (toE6.symm (toE6 y))
    rw [Equiv.symm_apply_apply]
    exact lt_of_lt_of_le (by positivity) hy
  have hsm := c6_smooth (Is N).P (hI.L2_eq_L3 N)
  have hk : ∀ (l : List (Fin 6)), l ≠ [] → l.length ≤ 3 → ∀ F : Fin 4,
      |DIter (Is N).P l (c6 (Is N).P) (toE6 y) F| ≤
        C * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ ^ l.length := by
    intro l hl hl3 F
    have h1 := DIter_clm (Is N).P (isOpen_posSet (Is N).P) (c6 (Is N).P) (ContinuousLinearMap.proj F) hsm l
      (toE6 y) hz
    simp only [ContinuousLinearMap.proj_apply] at h1
    rw [← h1]
    have h2 : DIter (Is N).P l (fun w => c6 (Is N).P w F) (toE6 y) =
        efdIter (Is N).P l (fun y => cF (Is N).P (famOf F) y - 1 + 1) y := by
      rw [efdIter_eq_DIter']
      congr 1
      funext w
      simp [c6, cvec]
    rw [h2]
    have h3 := cn_efdIter_add_const (Is N).P l hl (fun y => cF (Is N).P (famOf F) y - 1) 1 y
    rw [h3]
    exact hC N F y l hl3 hy
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine (pi_norm_le_iff_of_nonempty _).2 fun F => ?_
    have := hk [i] (by simp) (by simp) F
    simp only [List.length_singleton, pow_one] at this
    rw [Real.norm_eq_abs]; exact this
  · refine (pi_norm_le_iff_of_nonempty _).2 fun F => ?_
    have := hk [j, i] (by simp) (by simp) F
    simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
    rw [Real.norm_eq_abs]; exact this

theorem uvec_smooth (P : Params) (h23 : P.L2 = P.L3) (F : Fin 4) :
    ∀ z ∈ posSet P, ContDiffAt ℝ ∞ (uvec P F) z := by
  intro z hz
  refine contDiffAt_pi.2 fun a => ?_
  have h := DIter_contDiffAt P (hFi P F ∘ toE6.symm) (fun z hz => hFi_smooth_of_rmin P h23 F z hz) [a] z hz
  have e : (fun w => uvec P F w a) = DIter P [a] (hFi P F ∘ toE6.symm) := by
    funext w
    exact efdIter_eq_DIter P [a] (hFi P F) w
  rw [e]
  exact h

theorem FF_smooth (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3) :
    ∀ z ∈ posSet I.P, ContDiffAt ℝ ∞ (FF I) z := by
  intro z hz
  unfold FF
  refine ((contDiffAt_const).add (betaStd_smooth I hF h23 z hz)).sub (ContDiffAt.sum fun F _ => ?_)
  exact (starC F).contDiff.contDiffAt.comp z (uvec_smooth I.P h23 F z hz)

/-- the first frame derivative of `FF` -/
theorem DIter_FF_one (I : ConstructionInput) (hF : HasPaperCurvature I) (h23 : I.P.L2 = I.P.L3)
    (i : Fin 6) (z : E6) (hz : z ∈ posSet I.P) :
    DIter I.P [i] (FF I) z = DIter I.P [i] (fun w => betaStd I (toE6.symm w)) z -
      ∑ F : Fin 4, starC F (DIter I.P [i] (uvec I.P F) z) := by
  have hb := betaStd_smooth I hF h23 z hz
  have hu : ∀ F : Fin 4, DifferentiableAt ℝ (fun w => starC F (uvec I.P F w)) z := fun F =>
    ((starC F).contDiff.contDiffAt.comp z (uvec_smooth I.P h23 F z hz)).differentiableAt (by simp)
  show fderiv ℝ (FF I) z (Xf I.P i z) = fderiv ℝ (fun w => betaStd I (toE6.symm w)) z (Xf I.P i z) -
      ∑ F : Fin 4, starC F (fderiv ℝ (uvec I.P F) z (Xf I.P i z))
  have e : FF I = fun w => (F0s (Scales.mt I.P) + betaStd I (toE6.symm w)) -
      ∑ F : Fin 4, starC F (uvec I.P F w) := rfl
  have hA : DifferentiableAt ℝ (fun w => F0s (Scales.mt I.P) + betaStd I (toE6.symm w)) z :=
    (contDiffAt_const.add hb).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ (fun w => ∑ F : Fin 4, starC F (uvec I.P F w)) z :=
    DifferentiableAt.fun_sum fun F _ => hu F
  rw [e, fderiv_fun_sub hA hS, fderiv_const_add]
  have h2 : fderiv ℝ (fun w => ∑ F : Fin 4, starC F (uvec I.P F w)) z =
      ∑ F : Fin 4, (starC F).comp (fderiv ℝ (uvec I.P F) z) := by
    rw [fderiv_fun_sum (fun F _ => hu F)]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    have hu' : DifferentiableAt ℝ (uvec I.P F) z := ((uvec_smooth I.P h23 F z hz).differentiableAt (by simp))
    exact ((starC F).hasFDerivAt.comp z hu'.hasFDerivAt).fderiv
  rw [h2]
  simp [ContinuousLinearMap.sum_apply]

theorem cn_mt_pos (P : Params) : 0 < Scales.mt P := by
  unfold Scales.mt
  have := P.LT_pos; have := P.L2_pos; have := P.L3_pos
  positivity

/-- frame components of `F`: zeroth and first frame derivatives on `ℝ⁶` -/
theorem cn_FF_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ y : H,
    (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
    ‖FF (Is N) (toE6 y)‖ ≤ C * (Scales.mt (Is N).P +
      Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (varrho (Is N).P y)⁻¹) ∧
    ∀ i : Fin 6, ‖DIter (Is N).P [i] (FF (Is N)) (toE6 y)‖ ≤
      C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * (varrho (Is N).P y)⁻¹ +
        Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (varrho (Is N).P y)⁻¹ ^ 2) := by
  obtain ⟨Cb, Nb, hb⟩ := bt_beta_bound_proved hI hF
  obtain ⟨Ch, hCh0, hh⟩ := cn_hF_dbound hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  set C0 : ℝ := ‖(5 : ℝ) • e2s 1 6 - (3 : ℝ) • e2s 2 4 + (3 : ℝ) • e2s 3 5‖ with hC0
  set Cs : ℝ := ∑ F : Fin 4, ‖starC F‖ with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨(C0 + |Cb| + 1) + Cs * Ch, max Nb Ne, by positivity, fun N hN y hy => ?_⟩
  have hNb : Nb ≤ N := (le_max_left _ _).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set ϱ := varrho P y with hϱ
  have hm0 : 0 < m := cn_mt_pos P
  have hLT := P.LT_pos
  have hϱpos : 0 < ϱ := lt_of_lt_of_le (by positivity) (cn_varrho_ge P y hy)
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hz : toE6 y ∈ posSet P := by
    show 0 < rmin _ _ _ (toE6.symm (toE6 y))
    rw [Equiv.symm_apply_apply]
    exact lt_of_lt_of_le (by positivity) hy
  have h23 := hI.L2_eq_L3 N
  have hu1 : ∀ F : Fin 4, ‖uvec P F (toE6 y)‖ ≤ Ch * E * ϱ⁻¹ := fun F => by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have := hh N F y [a] (by simp) hy
    simp only [List.length_singleton, pow_one] at this
    show ‖efd P a (hFi P F) (toE6.symm (toE6 y))‖ ≤ _
    rw [Equiv.symm_apply_apply, Real.norm_eq_abs]
    exact this
  have hbeta0 : ‖betaStd (Is N) y‖ ≤ Cb * m * E := by
    have := hb N hNb y hy [] (by simp)
    simp only [List.length_nil, pow_zero, mul_one] at this
    exact this
  have hbeta1 : ∀ i : Fin 6, ‖DIter P [i] (fun w => betaStd (Is N) (toE6.symm w)) (toE6 y)‖ ≤
      Cb * m * E * ϱ⁻¹ := by
    intro i
    rw [← efdIter_eq_DIter' P [i] (betaStd (Is N)) y]
    have := hb N hNb y hy [i] (by simp)
    simp only [List.length_singleton, pow_one] at this
    exact this
  have hFF : FF (Is N) (toE6 y) = F0s m + betaStd (Is N) y - ∑ F : Fin 4, starC F (uvec P F (toE6 y)) := by
    unfold FF
    rw [Equiv.symm_apply_apply]
  have hF0n : ‖F0s m‖ = m * C0 := by
    unfold F0s
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm0]
  have hstar : ∀ F : Fin 4, ‖starC F (uvec P F (toE6 y))‖ ≤ ‖starC F‖ * (Ch * E * ϱ⁻¹) := fun F =>
    ((starC F).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu1 F) (norm_nonneg _))
  have hsum : ∑ F : Fin 4, ‖starC F (uvec P F (toE6 y))‖ ≤ Cs * (Ch * E * ϱ⁻¹) := by
    rw [hCs, Finset.sum_mul]
    exact Finset.sum_le_sum fun F _ => hstar F
  have hnn : 0 ≤ Ch * E * ϱ⁻¹ := by positivity
  constructor
  · rw [hFF]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add hF0n.le hbeta0)) (norm_sum_le _ _)).trans ?_
    have h1 : Cb * m * E ≤ |Cb| * m := by
      calc Cb * m * E ≤ |Cb| * m * E := by gcongr; exact le_abs_self _
        _ ≤ |Cb| * m * 1 := by gcongr
        _ = |Cb| * m := by ring
    have h2 := hsum
    have hC0n : 0 ≤ C0 := norm_nonneg _
    have hEϱ : 0 ≤ E * ϱ⁻¹ := by positivity
    have e : ((C0 + |Cb| + 1) + Cs * Ch) * (m + E * ϱ⁻¹) - (m * C0 + |Cb| * m + Cs * (Ch * E * ϱ⁻¹)) =
        m + (C0 + |Cb| + 1) * (E * ϱ⁻¹) + Cs * Ch * m := by ring
    have e' : 0 ≤ m + (C0 + |Cb| + 1) * (E * ϱ⁻¹) + Cs * Ch * m := by positivity
    linarith [h1, h2, e, e']
  · intro i
    have e1 := DIter_FF_one (Is N) (hF N) h23 i (toE6 y) hz
    rw [e1]
    have hu2 : ∀ F : Fin 4, ‖DIter P [i] (uvec P F) (toE6 y)‖ ≤ Ch * E * ϱ⁻¹ ^ 2 := fun F => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
      have h1 := DIter_clm P (isOpen_posSet P) (uvec P F) (ContinuousLinearMap.proj a)
        (uvec_smooth P h23 F) [i] (toE6 y) hz
      simp only [ContinuousLinearMap.proj_apply] at h1
      rw [← h1]
      have e2 : (fun w => uvec P F w a) = DIter P [a] (hFi P F ∘ toE6.symm) := by
        funext w
        exact efdIter_eq_DIter P [a] (hFi P F) w
      rw [e2]
      have e3 : DIter P [i] (DIter P [a] (hFi P F ∘ toE6.symm)) (toE6 y) = efdIter P [i, a] (hFi P F) y := by
        rw [efdIter_eq_DIter']; rfl
      rw [e3, Real.norm_eq_abs]
      have := hh N F y [i, a] (by simp) hy
      simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd] at this
      exact this
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (hbeta1 i) (norm_sum_le _ _ |>.trans (Finset.sum_le_sum fun F _ =>
      ((starC F).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu2 F) (norm_nonneg _))))).trans ?_
    have hCsum : ∑ F : Fin 4, ‖starC F‖ * (Ch * E * ϱ⁻¹ ^ 2) = Cs * (Ch * E * ϱ⁻¹ ^ 2) := by
      rw [hCs, Finset.sum_mul]
    rw [hCsum]
    have hC0n : 0 ≤ C0 := norm_nonneg _
    have hb0 : Cb * m * E * ϱ⁻¹ ≤ |Cb| * (m * E * ϱ⁻¹) := by
      calc Cb * m * E * ϱ⁻¹ = Cb * (m * E * ϱ⁻¹) := by ring
        _ ≤ |Cb| * (m * E * ϱ⁻¹) := by gcongr; exact le_abs_self _
    have hpos1 : 0 ≤ m * E * ϱ⁻¹ := by positivity
    have hpos2 : 0 ≤ E * ϱ⁻¹ ^ 2 := by positivity
    have e : ((C0 + |Cb| + 1) + Cs * Ch) * (m * E * ϱ⁻¹ + E * ϱ⁻¹ ^ 2) -
        (|Cb| * (m * E * ϱ⁻¹) + Cs * (Ch * E * ϱ⁻¹ ^ 2)) =
        (C0 + 1 + Cs * Ch) * (m * E * ϱ⁻¹) + (C0 + |Cb| + 1) * (E * ϱ⁻¹ ^ 2) := by ring
    have e' : 0 ≤ (C0 + 1 + Cs * Ch) * (m * E * ϱ⁻¹) + (C0 + |Cb| + 1) * (E * ϱ⁻¹ ^ 2) := by positivity
    linarith [hb0, e, e']

end ChartNorm
end Approx
end EinsteinSmallDiameter
