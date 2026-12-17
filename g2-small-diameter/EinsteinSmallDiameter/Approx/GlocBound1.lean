import EinsteinSmallDiameter.Approx.BetaBound15

/-!
# Uniform frame bound of the smooth part `G_loc` of the curvature near the planes, part 1

The own-family term of `GlocP` is the smooth form `Rb0 − Sg0S = −⋆_⊥dh̄ + 2m̃h̄κ − ⋆_X d𝔥̂` (`𝔥̂ = hreg`).
Every ingredient is regular: `|E_k h̄| ≤ Cε/L₂`, `|D𝔥̂| ≤ Cε/L_T` on `|X| < L_T`, `|h̄| ≤ C`, and the frame
`wArr` is bounded by `1` for `2m̃ρ_X ≤ 1`; with `ε/L_T = 5m̃/π` all frame components are `≤ C m̃`.
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials

/-- Gradient of the regularised array potential `𝔥̂ = hreg` on `|Y| < L_T` (`Aarr_near_grad`, regular part). -/
theorem hreg_grad_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params) (Y : Assembly.Potentials.E3), ‖Y‖ < P.LT →
    ‖fderiv ℝ (Curv.CM.hreg P) Y‖ ≤ C * Scales.ε P / P.LT := by
  obtain ⟨CR, hCR, hCRb⟩ := arrayPot_regular
  refine ⟨|CR|, abs_nonneg _, fun P X hX => ?_⟩
  have hLT := P.LT_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set κ : ℝ := 1 / P.LT with hκ
  have hκ0 : 0 < κ := by positivity
  let M : Assembly.Potentials.E3 →L[ℝ] Assembly.Potentials.E3 := κ • ContinuousLinearMap.id ℝ _
  have hM : ‖M‖ ≤ κ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hκ0.le (fun w => ?_)
    simp [M, norm_smul, abs_of_pos hκ0]
  have hMX : M X ∈ Metric.ball (0 : Assembly.Potentials.E3) 1 := by
    rw [mem_ball_zero_iff]
    simp only [M, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hκ0]
    rw [hκ, one_div, inv_mul_lt_iff₀ hLT]; linarith
  have hRd : ContDiffOn ℝ ∞ (fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) (Metric.ball 0 1) :=
    hCR.of_le (by exact_mod_cast le_top)
  have h1 := cfb_iter_comp_right _ _ Metric.isOpen_ball hRd M X hMX 1
  have h2 := hCRb 1 (by norm_num) (M X) hMX
  have h3 : ‖fderiv ℝ ((fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ∘ M) X‖ ≤ |CR| * κ := by
    rw [← norm_iteratedFDeriv_one]
    refine h1.trans ?_
    rw [pow_one]
    exact mul_le_mul (h2.trans (le_abs_self _)) hM (norm_nonneg _) (abs_nonneg _)
  have hreg : Curv.CM.hreg P = fun X => Scales.ε P * ((fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ∘ M) X := by
    funext X; rw [Curv.CM.hreg_eq]; simp [M, hκ]
  have hdiff : DifferentiableAt ℝ ((fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) ∘ M) X := by
    have : ContDiffAt ℝ ∞ (fun Y : Assembly.Potentials.E3 => arrayPot Y + 2 / ‖Y‖) (M X) :=
      hRd.contDiffAt (Metric.isOpen_ball.mem_nhds hMX)
    exact (this.comp X M.contDiff.contDiffAt).differentiableAt (by simp)
  rw [hreg, fderiv_const_mul hdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
  have := mul_le_mul_of_nonneg_left h3 hε
  refine this.trans (le_of_eq ?_)
  simp only [hκ]; ring

/-- Frame derivative of the regular base potential `h̄` near a lattice point: `|E_k h̄| ≤ C ε / L₂`. -/
theorem hbar_frame_grad : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (y : H) (mn0 : ℤ × ℤ),
    ‖baseUnit P y - latPt mn0‖ < 1 / 8 → ∀ k : Fin 6,
    |dH (hbarReg P) y (frameVec P y k)| ≤ C * Scales.ε P / P.L2 := by
  obtain ⟨Cg, hCg0, hCg⟩ := greenR1_bound
  refine ⟨Cg, hCg0, fun P h23 y mn0 hy k => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hε : 0 ≤ Scales.ε P := (div_pos P.gs_pos P.LT_pos).le
  set G1 : E2 → ℝ := fun x => 2 * Scales.ε P * (greenR1 x - Real.log (P.L2 / (2 * P.LT))) with hG1
  have hG1d : ∀ x : E2, ContDiffAt ℝ ∞ G1 x := fun x =>
    contDiffAt_const.mul ((contDiffAt_greenR1 x).sub contDiffAt_const)
  set U : Set E6 := {w : E6 | ‖baseUnit P (toE6.symm w) - latPt mn0‖ < 1 / 8} with hU
  have hUo : IsOpen U := isOpen_lt (((contDiff_baseUnit P).continuous.sub continuous_const).norm) continuous_const
  have hzU : toE6 y ∈ U := by simpa [hU] using hy
  have hev : (fun w : E6 => hbarReg P (toE6.symm w)) =ᶠ[nhds (toE6 y)]
      fun w : E6 => G1 (baseUnit P (toE6.symm w)) := by
    filter_upwards [hUo.mem_nhds hzU] with w hw
    have hv : ‖baseUnit P (toE6.symm w) - latPt mn0‖ < 1 / 8 := hw
    have hS : Ssum (baseUnit P (toE6.symm w)) = 1 := by
      rw [Ssum_single mn0 _ (by linarith)]
      simp only [cutN, norm_smul, Real.norm_eq_abs]
      exact cutoff_of_le (by norm_num; linarith)
    rw [hbarReg_eq_Hb]
    simp only [Hb, hG1, hS, mul_one]
  have hΛ0 : ContDiff ℝ ∞ (fun w : E6 => baseUnit P (toE6.symm w)) := contDiff_baseUnit P
  have hdz : DifferentiableAt ℝ G1 (baseUnit P (toE6.symm (toE6 y))) :=
    (hG1d _).differentiableAt (by simp)
  have h1 : dH (hbarReg P) y (frameVec P y k) =
      fderiv ℝ G1 (baseUnit P y) (wBase P k (baseUnit P y)) := by
    unfold dH
    have e : (hbarReg P ∘ toE6.symm) = fun w : E6 => hbarReg P (toE6.symm w) := rfl
    rw [e, hev.fderiv_eq]
    have hc := fderiv_comp (toE6 y) (g := G1) (f := fun w : E6 => baseUnit P (toE6.symm w)) hdz
      ((hΛ0.differentiable (by simp)) _)
    have e2 : (fun w : E6 => G1 (baseUnit P (toE6.symm w))) = G1 ∘ (fun w : E6 => baseUnit P (toE6.symm w)) := rfl
    rw [e2, hc]
    have hf := fderiv_base_frame P k (toE6 y)
    have ex : Xf P k (toE6 y) = frameVec P y k := by simp [Xf]
    rw [ContinuousLinearMap.comp_apply, ← ex, hf]
    simp
  -- the bound
  have hb1 : ‖fderiv ℝ G1 (baseUnit P y)‖ ≤ 2 * Scales.ε P * Cg := by
    have hd : DifferentiableAt ℝ greenR1 (baseUnit P y) :=
      (contDiffAt_greenR1 _).differentiableAt (by simp)
    have e : fderiv ℝ G1 (baseUnit P y) = (2 * Scales.ε P) • fderiv ℝ greenR1 (baseUnit P y) := by
      have : G1 = fun x => (2 * Scales.ε P) * (greenR1 x - Real.log (P.L2 / (2 * P.LT))) := rfl
      rw [this, fderiv_const_mul (hd.sub_const _), fderiv_sub_const]
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← norm_iteratedFDeriv_one]
    exact mul_le_mul_of_nonneg_left (hCg 1 (by norm_num) _) (by positivity)
  obtain ⟨c, hc, hcn⟩ := wBase_const P k
  have hw1 : ‖wBase P k (baseUnit P y)‖ ≤ 1 / (2 * P.L2) := by rw [hc]; exact hcn
  rw [h1]
  have := (fderiv ℝ G1 (baseUnit P y)).le_opNorm (wBase P k (baseUnit P y))
  rw [← Real.norm_eq_abs]
  refine this.trans ?_
  calc ‖fderiv ℝ G1 (baseUnit P y)‖ * ‖wBase P k (baseUnit P y)‖
      ≤ (2 * Scales.ε P * Cg) * (1 / (2 * P.L2)) := mul_le_mul hb1 hw1 (norm_nonneg _) (by positivity)
    _ = Cg * Scales.ε P / P.L2 := by field_simp

theorem abs3_le (x1 x2 x3 e1 e2 e3 B : ℝ) (h1 : |x1| ≤ B) (h2 : |x2| ≤ B) (h3 : |x3| ≤ B)
    (g1 : |e1| ≤ 1) (g2 : |e2| ≤ 1) (g3 : |e3| ≤ 1) : |x1 * e1 + x2 * e2 + x3 * e3| ≤ 3 * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans h1
  have t : ∀ x e : ℝ, |x| ≤ B → |e| ≤ 1 → |x * e| ≤ B := fun x e hx he => by
    rw [abs_mul]; calc |x| * |e| ≤ B * 1 := mul_le_mul hx he (abs_nonneg _) hB
      _ = B := mul_one _
  have a1 := t _ _ h1 g1
  have a2 := t _ _ h2 g2
  have a3 := t _ _ h3 g3
  have := abs_add_le (x1 * e1 + x2 * e2) (x3 * e3)
  have := abs_add_le (x1 * e1) (x2 * e2)
  linarith

theorem abs_coord_le_norm (w : Assembly.Potentials.E3) (c : Fin 3) : |w c| ≤ ‖w‖ := by
  have := PiLp.norm_apply_le w c
  rwa [Real.norm_eq_abs] at this

theorem eps_LT_le_mt (P : Params) (hgs : P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi) :
    Scales.ε P / P.LT ≤ 2 * Scales.mt P := by
  have hLT := P.LT_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hεeq : Scales.ε P = 5 * (Scales.mt P * P.LT) / Real.pi := by
    unfold Scales.ε; rw [hgs]; field_simp
  rw [hεeq, div_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (mul_pos hmt hLT).le (by linarith [Real.pi_gt_three] : (0:ℝ) ≤ 2 * Real.pi - 5)]

set_option maxHeartbeats 800000 in
/-- **Frame components of the smooth own-family term** `Rb0 − Sg0S` (`≤ C m̃`), at a point of the tube of `p`. -/
theorem own_smooth_comps : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 →
    P.gs = 5 * Scales.mt P * P.LT ^ 2 / Real.pi → ∀ (p : PlaneIdx) (v : E6),
    ‖baseUnit P (toE6.symm v) - latPt (mnP p)‖ < 1 / 8 →
    ‖Xarr P (2 * (mnP p).1) (2 * (mnP p).2) (toE6.symm v) - shiftP P p‖ < P.LT / 4 →
    ∀ a b : Fin 6, |(Rb0 P v - Sg0S P p v) ![Xf P a v, Xf P b v]| ≤ C * Scales.mt P := by
  obtain ⟨Cb, hCb0, hCb⟩ := cfb_base_dbound
  obtain ⟨Cg, hCg0, hCg⟩ := hbar_frame_grad
  obtain ⟨Cr, hCr0, hCr⟩ := hreg_grad_bound
  refine ⟨3 * Cg * 2 + 4 * Cb + 3 * 2 * (Cr * 2) + 1, by positivity, fun P h23 hgs p v hv hY a b => ?_⟩
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hmt : 0 < Scales.mt P := mt_pos P
  have hgs0 := P.gs_pos
  have hεLT : Scales.ε P / P.LT ≤ 2 * Scales.mt P := eps_LT_le_mt P hgs
  have hεL2 : Scales.ε P / P.L2 ≤ 2 * Scales.mt P := by
    refine le_trans ?_ hεLT
    exact div_le_div_of_nonneg_left (div_pos hgs0 hLT).le hLT (by linarith [P.L2_ge])
  set y := toE6.symm v with hy
  set X := Xarr P (2 * (mnP p).1) (2 * (mnP p).2) y with hX
  set Y := X - shiftP P p with hYdef
  have hsh0 := (shiftP_apply P p).1
  have hsh1 := (shiftP_apply P p).2.1
  -- bounds
  have hrho : rhoAx X ≤ P.LT / 4 := by
    have e : rhoAx X = rhoAx Y := by
      unfold rhoAx
      simp [hYdef, hsh0, hsh1]
    rw [e]; exact (rhoAx_le_norm Y).trans hY.le
  have hmtρ : 2 * Scales.mt P * rhoAx X ≤ 1 := by
    have hmL := mt_LT_le' P h23
    have := mul_le_mul_of_nonneg_left hrho (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
    nlinarith
  have hw : ∀ k : Fin 6, ‖wArr P k X‖ ≤ 1 := fun k => wArr_norm_le P k X hmtρ
  have hwc : ∀ (k : Fin 6) (c : Fin 3), |wArr P k X c| ≤ 1 := fun k c =>
    (abs_coord_le_norm _ c).trans (hw k)
  have hu : ∀ k : Fin 6, |dH (hbarReg P) y (frameVec P y k)| ≤ Cg * (2 * Scales.mt P) := fun k =>
    (hCg P h23 y (mnP p) hv k).trans (by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hεL2 hCg0)
  have hgY : ‖fderiv ℝ (hreg P) Y‖ ≤ Cr * (2 * Scales.mt P) := by
    refine (hCr P Y (by linarith)).trans ?_
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hεLT hCr0
  have hgc : ∀ c : Fin 3, |fderiv ℝ (hreg P) Y (EuclideanSpace.single c (1:ℝ))| ≤ Cr * (2 * Scales.mt P) := by
    intro c
    have := (fderiv ℝ (hreg P) Y).le_opNorm (EuclideanSpace.single c (1:ℝ))
    rw [← Real.norm_eq_abs]
    refine this.trans ?_
    have hn1 : ‖(EuclideanSpace.single c (1:ℝ) : Assembly.Potentials.E3)‖ = 1 := by simp
    rw [hn1, mul_one]
    exact hgY
  have hbar : |hbarReg P y| ≤ Cb := by
    have hb := hCb P h23 hgs v [] (by simp) (Scales.Lb P) (by have := lb_ge_LT P; linarith) le_rfl
    simp only [DIter, List.length_nil, pow_zero, mul_one] at hb
    refine hb.trans ?_
    have := eps_mul_log_le_one P
    calc Cb * (Scales.ε P * Real.log (1 / Scales.ε P)) ≤ Cb * 1 := mul_le_mul_of_nonneg_left this hCb0
      _ = Cb := mul_one _
  -- evaluate
  have hXf : ∀ k : Fin 6, Xf P k v = frameVec P y k := fun k => rfl
  rw [hXf, hXf]
  unfold Rb0 Sg0S starXg
  simp only [← hy]
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.smul_apply, kappa_eval, starPerp_eval, wedge2_apply, dH_Xc_frame, smul_eq_mul]
  have hT1 := abs3_le (dH (hbarReg P) y (frameVec P y 3)) (dH (hbarReg P) y (frameVec P y 4))
    (dH (hbarReg P) y (frameVec P y 5)) (evp 4 5 a b) (evp 5 3 a b) (evp 3 4 a b) (Cg * (2 * Scales.mt P))
    (hu 3) (hu 4) (hu 5) (abs_evp_le _ _ _ _) (abs_evp_le _ _ _ _) (abs_evp_le _ _ _ _)
  have hT2 : |2 * Scales.mt P * hbarReg P y * (evp 1 3 a b - evp 2 4 a b)| ≤ 4 * Cb * Scales.mt P := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have hk2 : |evp 1 3 a b - evp 2 4 a b| ≤ 2 := by
      have := abs_sub (evp 1 3 a b) (evp 2 4 a b)
      have := abs_evp_le 1 3 a b
      have := abs_evp_le 2 4 a b
      linarith
    have := mul_le_mul hbar hk2 (abs_nonneg _) hCb0
    nlinarith
  have hcr : ∀ (k l : Fin 6) (c1 c2 : Fin 3), |wArr P k X c1 * wArr P l X c2 - wArr P l X c1 * wArr P k X c2| ≤ 2 := by
    intro k l c1 c2
    have h1 : |wArr P k X c1 * wArr P l X c2| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul (hwc k c1) (hwc l c2) (abs_nonneg _) zero_le_one
      linarith
    have h2 : |wArr P l X c1 * wArr P k X c2| ≤ 1 := by
      rw [abs_mul]
      have := mul_le_mul (hwc l c1) (hwc k c2) (abs_nonneg _) zero_le_one
      linarith
    have := abs_sub (wArr P k X c1 * wArr P l X c2) (wArr P l X c1 * wArr P k X c2)
    linarith
  have hGc : ∀ (c c1 c2 : Fin 3), |fderiv ℝ (hreg P) Y (EuclideanSpace.single c (1:ℝ)) *
      (wArr P a X c1 * wArr P b X c2 - wArr P b X c1 * wArr P a X c2)| ≤ Cr * (2 * Scales.mt P) * 2 := by
    intro c c1 c2
    rw [abs_mul]
    exact mul_le_mul (hgc c) (hcr a b c1 c2) (abs_nonneg _) (by positivity)
  have g0 := hGc 0 1 2
  have g1 := hGc 1 2 0
  have g2 := hGc 2 0 1
  have hT1' := abs_le.mp hT1
  have hT2' := abs_le.mp hT2
  have g0' := abs_le.mp g0
  have g1' := abs_le.mp g1
  have g2' := abs_le.mp g2
  rw [abs_le]
  have hm := hmt.le
  constructor <;> linarith [hT1'.1, hT1'.2, hT2'.1, hT2'.2, g0'.1, g0'.2, g1'.1, g1'.2, g2'.1, g2'.2]

end EinsteinSmallDiameter.Approx.BulkTorsion
