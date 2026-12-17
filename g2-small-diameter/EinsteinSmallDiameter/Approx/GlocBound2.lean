import EinsteinSmallDiameter.Approx.GlocBound1

/-!
# Uniform frame bound of `G_loc`, part 2: the four family terms and `F₀`

`gloc_frame_comps`: on the tube `r_P < L_T/4` of a plane `p`, `|G_loc(E_a,E_b)| ≤ C m̃` (`G_loc = GlocP P p`).
Own family: `own_smooth_comps` transported by `ψ_F` (`pullC_frame_eval`); other families: `beta_family_comp` with `Rc`
(`term_far_bound`) and `⋆_⊥dh_F` (`cfb_hF_sharp`, `ρ = L_T/64`); `F₀` has frame components `≤ 11 m̃`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials

/-- Pull-back of a chart 2-form by `ψ_F`, on frame vectors. -/
theorem pullC_frame_eval (P : Params) (F : Fam) (om : E6 → E6 [⋀^Fin 2]→L[ℝ] ℝ) (w : E6) (a b : Fin 6) :
    pullC (psiE F) om w ![Xf P a w, Xf P b w] =
      psiSign F a * psiSign F b * om (psiE F w) ![Xf P (psiPerm F a) (psiE F w), Xf P (psiPerm F b) (psiE F w)] := by
  unfold pullC
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  have e : (⇑(fderiv ℝ (psiE F) w) ∘ ![Xf P a w, Xf P b w]) =
      ![psiSign F a • Xf P (psiPerm F a) (psiE F w), psiSign F b • Xf P (psiPerm F b) (psiE F w)] := by
    funext i; fin_cases i
    · exact fderiv_psi_Xf P F a w
    · exact fderiv_psi_Xf P F b w
  rw [e, alt2_smul2]

theorem pullC_eq_pull2 (P : Params) (F : Fam) (w : E6) :
    pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w = pull2 (⇑(Phi F)⁻¹) (Gsigma P) (toE6.symm w) := by
  simp only [pull2, pullC, Equiv.apply_symm_apply]
  rfl

theorem gσ_diff_psi' (P : Params) (h23 : P.L2 = P.L3) (F : Fam) (y : H) (ρ : ℝ) (hρ : 0 < ρ)
    (hpl : ∀ p : PlaneIdx, p.F = F → ρ ≤ rPlane P.L2 P.L3 P.LT p y) :
    DifferentiableAt ℝ (gσ P) (psiE F (toE6 y)) := by
  obtain ⟨V, hVo, hwV, hVs⟩ := gσ_openSmooth P h23 (psiE F (toE6 y)) ρ hρ (hz_transport P F y ρ hpl)
  exact (hVs _ hwV).differentiableAt (by simp)

theorem sharpB_LT64 (P : Params) : sharpB P (P.LT / 64) = 4160 * (Scales.ε P / P.LT) := by
  have hLT := P.LT_pos
  unfold sharpB Scales.ε
  field_simp
  ring

/-- Frame components of the pulled-back `G_σ` of a family whose planes are at distance `≥ L_T/64`. -/
theorem far_term_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (F : Fam) (y : H),
    (∀ p : PlaneIdx, p.F = F → P.LT / 64 ≤ rPlane P.L2 P.L3 P.LT p y) → ∀ a b : Fin 6,
    |pull2 (⇑(Phi F)⁻¹) (Gsigma P) y ![frameVec P y a, frameVec P y b]| ≤ C * Scales.mt P := by
  obtain ⟨Cr, hCr0, hCr⟩ := term_far_bound
  obtain ⟨Ch, hCh0, hCh⟩ := cfb_hF_sharp
  refine ⟨Cr + 3 * (Ch * (4160 * 2)), by positivity, fun P h23 hgs F y hpl a b => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  obtain ⟨F', hF'⟩ : ∃ F' : Fin 4, famOf F' = F := by
    cases F
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  subst hF'
  have hd := gσ_diff_psi' P h23 (famOf F') y (P.LT / 64) (by positivity) hpl
  have hb := beta_family_comp P F' y hd a b
  have hRc := hCr P h23 hgs (famOf F') y hpl (psiPerm (famOf F') a) (psiPerm (famOf F') b)
  have hLb := lb_ge_LT P
  have hu : ∀ c : Fin 6, |dH (hFi P F') y (frameVec P y c)| ≤ Ch * (4160 * (2 * Scales.mt P)) := by
    intro c
    have h := hCh P h23 (famOf F') y c (P.LT / 64) (by positivity) (by linarith) hpl
    have e : dH (hFi P F') y (frameVec P y c) = efd P c (hF P (famOf F')) y := rfl
    rw [e]
    refine h.trans ?_
    rw [sharpB_LT64]
    have := eps_LT_le_mt P hgs
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ Ch * 4160)]
  have hs : |starPerpF P F' y (dH (hFi P F') y) ![frameVec P y a, frameVec P y b]| ≤
      3 * (Ch * (4160 * (2 * Scales.mt P))) := by
    rw [starPerpF_eval, abs_mul]
    have h3 := abs3_le (dH (hFi P F') y (frameVec P y (trI F' 0))) (dH (hFi P F') y (frameVec P y (trI F' 1)))
      (dH (hFi P F') y (frameVec P y (trI F' 2))) (evp (trI F' 1) (trI F' 2) a b) (evp (trI F' 2) (trI F' 0) a b)
      (evp (trI F' 0) (trI F' 1) a b) (Ch * (4160 * (2 * Scales.mt P))) (hu _) (hu _) (hu _)
      (abs_evp_le _ _ _ _) (abs_evp_le _ _ _ _) (abs_evp_le _ _ _ _)
    have hsg := abs_sgF_le F'
    have hn := abs_nonneg (dH (hFi P F') y (frameVec P y (trI F' 0)) * evp (trI F' 1) (trI F' 2) a b +
      dH (hFi P F') y (frameVec P y (trI F' 1)) * evp (trI F' 2) (trI F' 0) a b +
      dH (hFi P F') y (frameVec P y (trI F' 2)) * evp (trI F' 0) (trI F' 1) a b)
    nlinarith
  have habs1 : |psiSign (famOf F') a * psiSign (famOf F') b *
      Rc P (psiPerm (famOf F') a) (psiPerm (famOf F') b) (psiE (famOf F') (toE6 y))| ≤ Cr * Scales.mt P := by
    rw [abs_mul, abs_mul, abs_psiSign, abs_psiSign, one_mul, one_mul]; exact hRc
  have : pull2 (⇑(Phi (famOf F'))⁻¹) (Gsigma P) y ![frameVec P y a, frameVec P y b] =
      psiSign (famOf F') a * psiSign (famOf F') b *
        Rc P (psiPerm (famOf F') a) (psiPerm (famOf F') b) (psiE (famOf F') (toE6 y)) -
      starPerpF P F' y (dH (hFi P F') y) ![frameVec P y a, frameVec P y b] := by linarith
  rw [this]
  refine (abs_sub _ _).trans ?_
  nlinarith

theorem F0_frame_comps (P : Params) (y : H) (a b : Fin 6) :
    |F0 P y ![frameVec P y a, frameVec P y b]| ≤ 11 * Scales.mt P := by
  have hmt : 0 < Scales.mt P := mt_pos P
  unfold F0
  simp only [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    ContinuousAlternatingMap.add_apply, e2_eval, smul_eq_mul]
  rw [abs_mul, abs_of_pos hmt]
  have h1 := abs_evp_le 0 5 a b
  have h2 := abs_evp_le 1 3 a b
  have h3 := abs_evp_le 2 4 a b
  have : |5 * evp 0 5 a b - 3 * evp 1 3 a b + 3 * evp 2 4 a b| ≤ 11 := by
    rw [abs_le] at *
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  nlinarith

/-- **`gloc_frame_comps`**: the frame components of the smooth part `G_loc` are `≤ C m̃` on `r_P < L_T/4`. -/
theorem gloc_frame_comps : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (p : PlaneIdx) (w : E6),
    nu2P P p w < (P.LT / 4) ^ 2 → ∀ a b : Fin 6,
    |GlocP P p w ![Xf P a w, Xf P b w]| ≤ C * Scales.mt P := by
  obtain ⟨Co, hCo0, hCo⟩ := own_smooth_comps
  obtain ⟨Cf, hCf0, hCf⟩ := far_term_bound
  refine ⟨11 + 4 * (Co + Cf), by positivity, fun P h23 hgs p w hnu a b => ?_⟩
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hnu' : nu2P P p w < (3 * P.LT / 8) ^ 2 := by
    refine lt_of_lt_of_le hnu ?_
    nlinarith
  have hr : rPlane P.L2 P.L3 P.LT p (toE6.symm w) < P.LT / 4 := by
    rw [rPlane_eqP, Real.sqrt_lt' (by positivity)]; exact hnu
  have hterm : ∀ F ∈ S4, |(if F = p.F then pullC (psiE F) (fun v => Rb0 P v - Sg0S P p v) w
      else pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w) ![Xf P a w, Xf P b w]| ≤
      (Co + Cf) * Scales.mt P := by
    intro F _
    by_cases hF : F = p.F
    · simp only [hF, if_true]
      rw [pullC_frame_eval, abs_mul, abs_mul, abs_psiSign, abs_psiSign, one_mul, one_mul]
      have hv := baseUnit_smallP P h23 p w hnu'
      have hY : ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm (psiE p.F w)) - shiftP P p‖ < P.LT / 4 := by
        rw [norm_Y_eq, Real.sqrt_lt' (by positivity)]; exact hnu
      have := hCo P h23 hgs p (psiE p.F w) hv hY (psiPerm p.F a) (psiPerm p.F b)
      nlinarith [mul_nonneg hCf0 hmt.le]
    · simp only [hF, if_false]
      rw [pullC_eq_pull2]
      have hdisj : ∀ q : PlaneIdx, q.F = F → P.LT / 64 ≤ rPlane P.L2 P.L3 P.LT q (toE6.symm w) := by
        intro q hq
        by_contra hlt
        push_neg at hlt
        have hqp : q ≠ p := fun h => hF (by rw [← hq, h])
        exact tubes_disjointW hLT P.L2_ge P.L3_ge hqp (toE6.symm w) (by linarith) (by linarith)
      have := hCf P h23 hgs F (toE6.symm w) hdisj a b
      have e : (fun i : Fin 2 => (![Xf P a w, Xf P b w] i)) = ![frameVec P (toE6.symm w) a, frameVec P (toE6.symm w) b] := by
        funext i; fin_cases i <;> rfl
      have e2 : ![Xf P a w, Xf P b w] = ![frameVec P (toE6.symm w) a, frameVec P (toE6.symm w) b] := e
      rw [e2]
      nlinarith [mul_nonneg hCo0 hmt.le]
  have hF0 := F0_frame_comps P (toE6.symm w) a b
  unfold GlocP
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sum_apply]
  have hsum : |∑ F ∈ S4, (if F = p.F then pullC (psiE F) (fun v => Rb0 P v - Sg0S P p v) w
      else pullC (psiE F) (fun v => Gsigma P (toE6.symm v)) w) ![Xf P a w, Xf P b w]| ≤
      4 * ((Co + Cf) * Scales.mt P) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    have : (S4 : Finset Fam).card = 4 := by decide
    rw [this]; simp
  have e3 : ![Xf P a w, Xf P b w] = ![frameVec P (toE6.symm w) a, frameVec P (toE6.symm w) b] := rfl
  rw [e3] at hsum ⊢
  refine (abs_add_le _ _).trans ?_
  nlinarith

end EinsteinSmallDiameter.Approx.BulkTorsion
