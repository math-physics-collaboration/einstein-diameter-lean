import EinsteinSmallDiameter.Approx.BetaBound12

/-!
# Near-plane companion of `bt_beta_bound`, part A: `Rc` in the tube of its own family

`Rc_at_A`: the exact formula of `Rc_caseA` at a point, from positivity of the distance to the charges only.
`Rc_own_near`: at distance `r < L_T/32` of a charge of the array `mn₀`, `|Rc| ≤ C (g_s/r² + m̃)` (order `0`):
`blkTail = 0` there (`ρ_X < L₂/4`), `|h̄^r| ≤ Cεlog(1/ε)`, and `|blkMain| ≤ 8m̃ r |D𝔥|`, `|D𝔥| ≤ Cε/L_T + 2g_s/r²` (`Aarr_near_grad`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Assembly.Potentials

theorem Rc_at_A (P : Params) (h23 : P.L2 = P.L3) (z : E6) (mn0 : ℤ × ℤ)
    (hmn0 : ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8)
    (hdist : ∀ j : ℤ, 0 < ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖) (i j : Fin 6) :
    Rc P i j z = 2 * Scales.mt P * hbarReg P (toE6.symm z) * (evp 1 3 i j - evp 2 4 i j) +
      (blkMain P i j (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z)) +
        blkTail P i j (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z))) := by
  obtain ⟨hA, -⟩ := gσ_eq_local P h23 z
  obtain ⟨N1, hN1o, hzN1, hN1⟩ := hA mn0 hmn0
  have hnc := notCharge_of_pos P _ hdist
  have hfarz : ∀ mn : ℤ × ℤ, mn ≠ mn0 → 3 / 8 ≤ ‖baseUnit P (toE6.symm z) - latPt mn‖ := by
    intro mn hne
    have := latPt_far mn0 mn hne (baseUnit P (toE6.symm z))
    linarith
  have hev : gσ P =ᶠ[nhds (toE6 (toE6.symm z))] fun w' => Hb P (baseUnit P (toE6.symm w')) +
      Tarr P (Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w')) := by
    rw [Equiv.apply_symm_apply]
    exact Filter.eventually_of_mem (hN1o.mem_nhds hzN1) (fun w' hw' => hN1 w' hw')
  have hfar : ∀ mn : ℤ × ℤ, mn ≠ mn0 → CS.GTerm P mn (toE6.symm z) = 0 := fun mn hne =>
    GTerm_eq_zero_far P h23 mn z z (hfarz mn hne) (by simp)
  have := Rc_caseA P mn0 (toE6.symm z) hev hfar hnc i j
  rwa [Equiv.apply_symm_apply] at this

theorem rhoAx_sub_ez (X : E3a) (t : ℝ) : rhoAx (X - t • ez) = rhoAx X := by
  simp [rhoAx, ez]

theorem rhoAx_le_norm (X : E3a) : rhoAx X ≤ ‖X‖ := by
  rw [← norm_projE32]; exact (projE32.le_opNorm X).trans (by nlinarith [norm_projE32_le, norm_nonneg X, norm_nonneg projE32])

theorem hArr_periodic (P : Params) (j : ℤ) (Y : E3a) :
    hArr P (Y + ((2 * j : ℝ) * P.LT) • ez) = hArr P Y := by
  have hLT := P.LT_pos
  unfold hArr
  have : (1 / P.LT) • (Y + ((2 * j : ℝ) * P.LT) • ez) = (1 / P.LT) • Y + ((2 * j : ℝ)) • ez := by
    rw [smul_add, smul_smul]; congr 2; field_simp
  rw [this, arrayPot_shift]

theorem fderiv_hArr_periodic (P : Params) (j : ℤ) (Y : E3a) :
    fderiv ℝ (hArr P) (Y + ((2 * j : ℝ) * P.LT) • ez) = fderiv ℝ (hArr P) Y := by
  have hfun : (fun Z => hArr P (Z + ((2 * j : ℝ) * P.LT) • ez)) = hArr P := funext (hArr_periodic P j)
  have := fderiv_comp_add_right (𝕜 := ℝ) (f := hArr P) (x := Y) (((2 * j : ℝ) * P.LT) • ez)
  rw [hfun] at this
  exact this.symm

theorem mt_LT_le' (P : Params) (h23 : P.L2 = P.L3) : Scales.mt P * P.LT ≤ 1 / 32 := by
  have hLT := P.LT_pos
  have h2 := P.L2_ge
  have hL2 := P.L2_pos
  unfold Scales.mt
  rw [← h23, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg P.LT, mul_le_mul h2 h2 (by positivity) (by positivity)]

theorem eps_mul_log_le_one (P : Params) : Scales.ε P * Real.log (1 / Scales.ε P) ≤ 1 := by
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have h := Real.log_le_sub_one_of_pos (one_div_pos.2 hε)
  have : Scales.ε P * (1 / Scales.ε P - 1) = 1 - Scales.ε P := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h hε.le]

theorem Rc_own_near : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi →
    ∀ (z : E6) (mn0 : ℤ × ℤ) (j0 : ℤ) (r : ℝ), 0 < r → r < P.LT / 32 →
    ‖baseUnit P (toE6.symm z) - latPt mn0‖ < 3 / 8 →
    ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j0 : ℝ) * P.LT) • ez‖ = r →
    (∀ j : ℤ, 0 < ‖Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) - ((2 * j : ℝ) * P.LT) • ez‖) →
    ∀ i j : Fin 6, |Rc P i j z| ≤ C * (P.gs / r ^ 2 + Scales.mt P) := by
  obtain ⟨Cb, hCb0, hCb⟩ := cfb_base_dbound
  obtain ⟨Cn, hCn0, hCn⟩ := Aarr_near_grad
  refine ⟨4 * Cb + Cn + 1, by positivity, fun P h23 hgs z mn0 j0 r hr hrL hmn0 hXr hdist i j => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hgs0 := P.gs_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hε : 0 < Scales.ε P := div_pos P.gs_pos P.LT_pos
  have hmL := mt_LT_le' P h23
  have hεl := eps_mul_log_le_one P
  have hεLT : Scales.ε P * P.LT = P.gs := by unfold Scales.ε; field_simp
  set X := Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm z) with hX
  set s : E3a := ((2 * j0 : ℝ) * P.LT) • ez with hs
  set X' : E3a := X - s with hX'
  have hX'n : ‖X'‖ = r := hXr
  have hX'ne : X' ≠ 0 := by intro h; rw [h, norm_zero] at hX'n; linarith
  have hXe : X = X' + s := by rw [hX']; abel
  have hρX : rhoAx X ≤ r := by
    have : rhoAx X = rhoAx X' := by
      rw [hX', hs, show ((2 * j0 : ℝ) * P.LT) • ez = ((2 * j0 : ℝ) * P.LT) • ez from rfl, rhoAx_sub_ez]
    rw [this, ← hX'n]; exact rhoAx_le_norm X'
  have hρ0 : 0 ≤ rhoAx X := Real.sqrt_nonneg _
  have hL2r : r < P.L2 / 4 := by have := P.L2_ge; linarith
  have hχ : chiXf P X = 1 := by
    unfold chiXf
    exact cutoff_of_le ((div_le_one (by positivity)).2 (by linarith))
  have hg0 : chiG P 0 X = 0 := chiG_eq_zero P 0 (by linarith)
  have hg1 : chiG P 1 X = 0 := chiG_eq_zero P 1 (by linarith)
  have htail : blkTail P i j X = 0 := by simp only [blkTail, hg0, hg1]; ring
  rw [Rc_at_A P h23 z mn0 hmn0 hdist i j, htail, add_zero]
  -- gradient of 𝔥
  have hgrad : ∀ c : Fin 3, |gArr P c X| ≤ Cn * Scales.ε P / P.LT + 2 * P.gs * (r ^ 2)⁻¹ := by
    intro c
    have e1 : gArr P c X = fderiv ℝ (Aarr P) X' (ev3 c) := by
      unfold gArr
      rw [hXe, fderiv_hArr_periodic P j0 X']
      have : Aarr P = fun Y => hArr P Y - 2 * Scales.ε P * Real.eulerMascheroniConstant := rfl
      rw [this, fderiv_sub_const]
    rw [e1]
    have h1 := hCn P X' hX'ne (by rw [hX'n]; linarith)
    rw [hX'n] at h1
    calc |fderiv ℝ (Aarr P) X' (ev3 c)| = ‖fderiv ℝ (Aarr P) X' (ev3 c)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (Aarr P) X'‖ * ‖ev3 c‖ := (fderiv ℝ (Aarr P) X').le_opNorm _
      _ = ‖fderiv ℝ (Aarr P) X'‖ := by rw [norm_ev3, mul_one]
      _ ≤ _ := h1
  set G : ℝ := Cn * Scales.ε P / P.LT + 2 * P.gs * (r ^ 2)⁻¹ with hG
  have hG0 : 0 ≤ G := by positivity
  have hX0 : |X 0| ≤ r := (abs_coord_le_rho X 0 (by decide)).trans hρX
  have hX1 : |X 1| ≤ r := (abs_coord_le_rho X 1 (by decide)).trans hρX
  have hterm : ∀ (e : ℝ) (g x : ℝ), |e| ≤ 1 → |g| ≤ G → |x| ≤ r → |e * (g * x)| ≤ G * r := by
    intro e g x he hg hx
    rw [abs_mul, abs_mul]
    calc |e| * (|g| * |x|) ≤ 1 * (G * r) :=
          mul_le_mul he (mul_le_mul hg hx (abs_nonneg _) hG0) (by positivity) zero_le_one
      _ = G * r := one_mul _
  have hmain : |blkMain P i j X| ≤ 8 * Scales.mt P * (G * r) := by
    unfold blkMain
    rw [hχ, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have t1 := hterm _ _ _ (abs_evp_le 4 1 i j) (hgrad 0) hX1
    have t2 := hterm _ _ _ (abs_evp_le 4 2 i j) (hgrad 0) hX0
    have t3 := hterm _ _ _ (abs_evp_le 1 3 i j) (hgrad 1) hX1
    have t4 := hterm _ _ _ (abs_evp_le 2 3 i j) (hgrad 1) hX0
    have hsum : |1 * (evp 4 1 i j * (gArr P 0 X * X 1) + evp 4 2 i j * (gArr P 0 X * X 0) +
        evp 1 3 i j * (gArr P 1 X * X 1) + evp 2 3 i j * (gArr P 1 X * X 0))| ≤ 4 * (G * r) := by
      rw [one_mul]
      refine (abs_add_le _ _).trans ?_
      have := (abs_add_le (evp 4 1 i j * (gArr P 0 X * X 1) + evp 4 2 i j * (gArr P 0 X * X 0)) (evp 1 3 i j * (gArr P 1 X * X 1)))
      have := (abs_add_le (evp 4 1 i j * (gArr P 0 X * X 1)) (evp 4 2 i j * (gArr P 0 X * X 0)))
      linarith [abs_add_le (evp 4 1 i j * (gArr P 0 X * X 1) + evp 4 2 i j * (gArr P 0 X * X 0) + evp 1 3 i j * (gArr P 1 X * X 1))
        (evp 2 3 i j * (gArr P 1 X * X 0)),
        abs_add_le (evp 4 1 i j * (gArr P 0 X * X 1) + evp 4 2 i j * (gArr P 0 X * X 0)) (evp 1 3 i j * (gArr P 1 X * X 1)),
        abs_add_le (evp 4 1 i j * (gArr P 0 X * X 1)) (evp 4 2 i j * (gArr P 0 X * X 0))]
    nlinarith
  -- base part
  have hbase := hCb P h23 hgs z [] (by simp) (Scales.Lb P) (by unfold Scales.Lb; positivity) le_rfl
  simp only [DIter, List.length_nil, pow_zero, mul_one] at hbase
  have hk := abs_kappa_le i j
  have hbar : |2 * Scales.mt P * hbarReg P (toE6.symm z) * (evp 1 3 i j - evp 2 4 i j)| ≤ 4 * Cb * Scales.mt P := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have h1 : |hbarReg P (toE6.symm z)| ≤ Cb * (Scales.ε P * Real.log (1 / Scales.ε P)) := hbase
    have h2 : Cb * (Scales.ε P * Real.log (1 / Scales.ε P)) ≤ Cb := by
      calc _ ≤ Cb * 1 := mul_le_mul_of_nonneg_left hεl hCb0
        _ = Cb := mul_one _
    have h3 : |hbarReg P (toE6.symm z)| * |evp 1 3 i j - evp 2 4 i j| ≤ Cb * 2 :=
      mul_le_mul (h1.trans h2) hk (abs_nonneg _) hCb0
    nlinarith
  -- final estimate
  have hεeq : Scales.ε P = 5 * (Scales.mt P * P.LT) / Real.pi := by
    unfold Scales.ε; rw [hgs]; field_simp
  have hεle : Scales.ε P ≤ 1 := by
    rw [hεeq, div_le_one Real.pi_pos]
    nlinarith [Real.pi_gt_three]
  have hrLT : r / P.LT ≤ 1 / 32 := by rw [div_le_iff₀ hLT]; linarith
  have hA : 8 * Scales.mt P * (Cn * Scales.ε P * r / P.LT) ≤ Cn * Scales.mt P := by
    have e : 8 * Scales.mt P * (Cn * Scales.ε P * r / P.LT) = 8 * Scales.mt P * Cn * Scales.ε P * (r / P.LT) := by ring
    rw [e]
    have h1 : 0 ≤ 8 * Scales.mt P * Cn := by positivity
    calc 8 * Scales.mt P * Cn * Scales.ε P * (r / P.LT) ≤ 8 * Scales.mt P * Cn * 1 * (1 / 32) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hεle h1) hrLT (by positivity) (by positivity)
      _ ≤ Cn * Scales.mt P := by nlinarith [mul_nonneg hCn0 hmt.le]
  have hB : 16 * Scales.mt P * (P.gs / r) ≤ P.gs / r ^ 2 := by
    have e1 : 16 * Scales.mt P * (P.gs / r) = (P.gs / r ^ 2) * (16 * Scales.mt P * r) := by field_simp
    rw [e1]
    have h16 : 16 * Scales.mt P * r ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hrL.le (by positivity : 0 ≤ 16 * Scales.mt P)
      have e : 16 * Scales.mt P * (P.LT / 32) = (Scales.mt P * P.LT) / 2 := by ring
      linarith
    have hnn : 0 ≤ P.gs / r ^ 2 := by positivity
    exact mul_le_of_le_one_right hnn h16
  have hGr : G * r = Cn * Scales.ε P * r / P.LT + 2 * P.gs / r := by
    rw [hG]; field_simp
  refine (abs_add_le _ _).trans ?_
  have hm8 : 8 * Scales.mt P * (G * r) ≤ Cn * Scales.mt P + P.gs / r ^ 2 := by
    rw [hGr]
    have e : 8 * Scales.mt P * (Cn * Scales.ε P * r / P.LT + 2 * P.gs / r) =
        8 * Scales.mt P * (Cn * Scales.ε P * r / P.LT) + 16 * Scales.mt P * (P.gs / r) := by ring
    rw [e]; linarith
  have hnn : 0 ≤ P.gs / r ^ 2 := by positivity
  have hnn2 : 0 ≤ Scales.mt P := hmt.le
  have hq1 : 0 ≤ Cb * (P.gs / r ^ 2) := mul_nonneg hCb0 hnn
  have hq2 : 0 ≤ Cn * (P.gs / r ^ 2) := mul_nonneg hCn0 hnn
  have hq3 : 0 ≤ Cb * Scales.mt P := mul_nonneg hCb0 hnn2
  have hq4 : 0 ≤ Cn * Scales.mt P := mul_nonneg hCn0 hnn2
  linarith [hbar, hmain, hm8]

end EinsteinSmallDiameter.Approx.BulkTorsion
