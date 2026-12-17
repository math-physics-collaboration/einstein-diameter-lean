import EinsteinSmallDiameter.Approx.BetaBound2

/-!
# `bt_beta_bound`, part 3: the exact local formula for `Rc`

`Rc_caseA`: at a point `y` where `h_σ = h̄^r∘x + T(X_{b₀})` near `y` (one array `b₀`), `GTerm_b = 0` for `b ≠ b₀` and `X_{b₀}(y)` is not a charge,
`R_σ(E_i,E_j) = 2m̃h̄^rκ(E_i,E_j) + blkMain + blkTail` (`BetaBound2`); `Rc_caseB`: no array, `R_σ(E_i,E_j) = 2m̃h̄^rκ(E_i,E_j)`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

theorem starPerp_add (P : Params) (y : H) (u v : E6 →L[ℝ] ℝ) :
    starPerp P y (u + v) = starPerp P y u + starPerp P y v := by
  have := starPerp_lin P y 1 1 u v
  simpa using this

theorem Gsigma_unfold (P : Params) (y : H) :
    Gsigma P y = -starPerp P y (dH (hbarReg P) y) + (2 * Scales.mt P * hbarReg P y) • kappa P y +
      ∑' mn : ℤ × ℤ, CS.GTerm P mn y := rfl

theorem kappa_eval (P : Params) (y : H) (i j : Fin 6) :
    kappa P y ![frameVec P y i, frameVec P y j] = evp 1 3 i j - evp 2 4 i j := by
  unfold kappa
  simp only [ContinuousAlternatingMap.sub_apply, e2_eval]

/-- `Aarr − ℓ = H^ch`. -/
theorem Aarr_sub_ell (P : Params) (X : E3a) :
    Aarr P X - 2 * Scales.ε P * Real.log (rhoAx X / (4 * P.LT)) = hCh P X := by
  have hLT := P.LT_pos
  unfold Aarr hCh osc
  have hρ : rhoAx ((1 / P.LT) • X) = (1 / P.LT) * rhoAx X := fcC_rho_smul _ (by positivity) X
  rw [hρ]
  have e : (1 / P.LT) * rhoAx X / 4 = rhoAx X / (4 * P.LT) := by field_simp
  rw [e]
  ring

/-- `h_σ` near the array: its differential at `y`. -/
theorem dH_sigma_local (P : Params) (mn0 : ℤ × ℤ) (y : H)
    (hev : gσ P =ᶠ[nhds (toE6 y)] fun w' => Hb P (baseUnit P (toE6.symm w')) +
      Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')))
    (hnc : (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) y ∉ charges) :
    dH (hσ P) y = dH (hbarReg P) y + dH (fun y' => Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) y')) y := by
  have hb : DifferentiableAt ℝ (fun w' : E6 => Hb P (baseUnit P (toE6.symm w'))) (toE6 y) :=
    ((hbarReg_contDiff P).contDiffAt (x := toE6 y)).differentiableAt (by simp)
  have hT : DifferentiableAt ℝ (fun w' : E6 => Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w'))) (toE6 y) := by
    have h1 : ContDiffAt ℝ ∞ (Tarr P) (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm (toE6 y))) := by
      rw [Equiv.symm_apply_apply]; exact contDiffAt_Tarr P _ hnc
    exact (ContDiffAt.comp (g := Tarr P) (f := fun w' : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w'))
      (toE6 y) h1 (contDiff_Xarr P _ _).contDiffAt).differentiableAt (by simp)
  unfold dH
  have e1 : (hσ P) ∘ toE6.symm = gσ P := rfl
  rw [e1, hev.fderiv_eq, fderiv_fun_add hb hT]
  rfl

/-- **Exact frame components of `R_σ`, one array.** -/
theorem Rc_caseA (P : Params) (mn0 : ℤ × ℤ) (y : H)
    (hev : gσ P =ᶠ[nhds (toE6 y)] fun w' => Hb P (baseUnit P (toE6.symm w')) +
      Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')))
    (hfar : ∀ mn : ℤ × ℤ, mn ≠ mn0 → CS.GTerm P mn y = 0)
    (hnc : (1 / P.LT) • Xarr P (2 * mn0.1) (2 * mn0.2) y ∉ charges) (i j : Fin 6) :
    Rc P i j (toE6 y) = 2 * Scales.mt P * hbarReg P y * (evp 1 3 i j - evp 2 4 i j) +
      (blkMain P i j (Xarr P (2 * mn0.1) (2 * mn0.2) y) + blkTail P i j (Xarr P (2 * mn0.1) (2 * mn0.2) y)) := by
  have hρ0 : 0 < P.L2 / 4 := by have := P.L2_pos; positivity
  have hRc : Rc P i j (toE6 y) = RsigAt P y ![frameVec P y i, frameVec P y j] := by
    unfold Rc; simp [Xf]
  rw [hRc]
  unfold RsigAt
  rw [Gsigma_unfold, dH_sigma_local P mn0 y hev hnc, starPerp_add, tsum_eq_single mn0 hfar]
  -- evaluate
  have hu : ∀ k : Fin 6, dH (fun y' => Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) y')) y (frameVec P y k) =
      fderiv ℝ (Tarr P) (Xarr P (2 * mn0.1) (2 * mn0.2) y) (wArr P k (Xarr P (2 * mn0.1) (2 * mn0.2) y)) := by
    intro k
    exact dH_compX_frame P mn0 (Tarr P) y ((contDiffAt_Tarr P _ hnc).differentiableAt (by simp)) k
  have hTd : ∀ v : E3a, fderiv ℝ (Tarr P) (Xarr P (2 * mn0.1) (2 * mn0.2) y) v =
      fderiv ℝ (chiXf P) (Xarr P (2 * mn0.1) (2 * mn0.2) y) v * Aarr P (Xarr P (2 * mn0.1) (2 * mn0.2) y) +
        chiXf P (Xarr P (2 * mn0.1) (2 * mn0.2) y) *
          fderiv ℝ (hArr P) (Xarr P (2 * mn0.1) (2 * mn0.2) y) v := by
    intro v
    have hχ : DifferentiableAt ℝ (chiXf P) (Xarr P (2 * mn0.1) (2 * mn0.2) y) :=
      ((contDiff_chiX _ hρ0).differentiable (by simp)) _
    have hA : DifferentiableAt ℝ (hArr P) (Xarr P (2 * mn0.1) (2 * mn0.2) y) :=
      (contDiffAt_hArr P hnc).differentiableAt (by simp)
    have e : Tarr P = fun X => chiXf P X * (hArr P X - 2 * Scales.ε P * Real.eulerMascheroniConstant) := rfl
    rw [e, fderiv_fun_mul hχ (hA.sub_const _), fderiv_sub_const]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    unfold Aarr hArr
    ring
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply, kappa_eval, starPerp_eval, hu, GTerm_eval, smul_eq_mul]
  set X := Xarr P (2 * mn0.1) (2 * mn0.2) y with hX
  have h3 : fderiv ℝ (Tarr P) X (wArr P 3 X) = chiG P 0 X * Aarr P X + chiXf P X * gArr P 0 X := hTd (ev3 0)
  have h4 : fderiv ℝ (Tarr P) X (wArr P 4 X) = chiG P 1 X * Aarr P X + chiXf P X * gArr P 1 X := hTd (ev3 1)
  have h5 : fderiv ℝ (Tarr P) X (wArr P 5 X) = chiG P 2 X * Aarr P X + chiXf P X * gArr P 2 X := hTd (ev3 2)
  have hAe : Aarr P X = hCh P X + ellB P mn0 y := by
    have := Aarr_sub_ell P X
    unfold ellB rhoB
    linarith
  simp only [h3, h4, h5, dchi_frame, hAe, chiG_two]
  have hχ : chiB P mn0 y = chiXf P X := rfl
  unfold blkMain blkTail
  fin_cases i <;> fin_cases j <;> simp [wArr, evp] <;> ring

/-- **Exact frame components of `R_σ`, no array.** -/
theorem Rc_caseB (P : Params) (y : H)
    (hev : gσ P =ᶠ[nhds (toE6 y)] fun w' => Hb P (baseUnit P (toE6.symm w')))
    (hfar : ∀ mn : ℤ × ℤ, CS.GTerm P mn y = 0) (i j : Fin 6) :
    Rc P i j (toE6 y) = 2 * Scales.mt P * hbarReg P y * (evp 1 3 i j - evp 2 4 i j) := by
  have hRc : Rc P i j (toE6 y) = RsigAt P y ![frameVec P y i, frameVec P y j] := by
    unfold Rc; simp [Xf]
  rw [hRc]
  have hd : dH (hσ P) y = dH (hbarReg P) y := by
    unfold dH
    have e1 : (hσ P) ∘ toE6.symm = gσ P := rfl
    rw [e1, hev.fderiv_eq]
    rfl
  unfold RsigAt
  rw [Gsigma_unfold, hd]
  simp only [hfar, tsum_zero, add_zero, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
    ContinuousAlternatingMap.neg_apply, kappa_eval, smul_eq_mul]
  ring

end EinsteinSmallDiameter.Approx.BulkTorsion
