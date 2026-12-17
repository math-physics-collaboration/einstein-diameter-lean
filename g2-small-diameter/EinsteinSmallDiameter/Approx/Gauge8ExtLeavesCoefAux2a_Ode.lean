import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrameAux2
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesODE
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesFrame
import EinsteinSmallDiameter.Approx.BetaBound14
import EinsteinSmallDiameter.Approx.GlocBound2

/-!
# JC2a, part 1: the family coordinates `Θ̂ = X_b ∘ ψ_F ∘ Ψ̂` of the other families satisfy the frame ODE (JO1)

For `F ≠ Fm` the chart point `Ψ̂ ξ` is transported by `ψ_F = Φ_F⁻¹` into the array coordinates `X_b` of the array
`mn0` of the family `σ`. Along the frame, `D(X_b)(E_k) = wArr k X_b` is affine in `X_b` (`fderiv_Xarr_frame`), and
`Dψ_F (E_a) = s_a E_{π a}` (`fderiv_psi_Xf`), and `DΨ̂ = Σ_a α_a ⊗ E_a`, so
`DΘ̂ = Σ_a α_a ⊗ (s_a wArr(π a)(Θ̂))`: exactly the hypothesis of `frame_ode_jets` (JO1).
Statement `thetaHat_jets`: `‖D^mΘ̂‖ ≤ C L_T^{1−m}` (`1 ≤ m ≤ 6`) on `|u| < 2L_T`, `|X| < 3L_T/8`, as long as the base point
`x = baseUnit(ψ_F Ψ̂ ξ)` is within `1` of the lattice point `mn0` (so `|X_b^{1,2}| ≤ 2L₂`, `2m̃ L₂ ≤ 1/4`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace GaugeExtX
namespace CoefAux2a

open Construction Construction.PrequantumCert Nil EndDefs Curv Curv.CM Curv.CD Curv.CS
open EinsteinSmallDiameter.Approx.BulkTorsion

/-- Transverse-coordinate space of an array. -/
abbrev E3p := Assembly.Potentials.E3

theorem contDiff_psiHat (P : Params) (Fm : Fam) (n₀ : E3) : ContDiff ℝ ∞ (psiHat P Fm n₀) := by
  have h1 : ContDiff ℝ ∞ (nxPt P n₀) := by
    unfold nxPt
    fun_prop
  exact (ExtX4.contDiff_chartFE P Fm).comp h1

/-- `Θ̂ = X_b ∘ ψ_F ∘ Ψ̂` : the array coordinates of the point `ψ_F(Ψ̂ ξ)` for the array `mn0` of `σ`. -/
noncomputable def thetaHat (P : Params) (Fm F : Fam) (mn0 : ℤ × ℤ) (n₀ : E3) (ξ : NX) : E3p :=
  Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm (psiE F (psiHat P Fm n₀ ξ)))

theorem contDiff_thetaHat (P : Params) (Fm F : Fam) (mn0 : ℤ × ℤ) (n₀ : E3) :
    ContDiff ℝ ∞ (thetaHat P Fm F mn0 n₀) :=
  (contDiff_Xarr P _ _).comp ((contDiff_psiE F).comp (contDiff_psiHat P Fm n₀))

/-- Constant part of the affine frame fields `wArr` on `X_b`. -/
noncomputable def wc (i : Fin 6) : E3p :=
  match i with
  | 3 => EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  | 4 => EuclideanSpace.single (1 : Fin 3) (1:ℝ)
  | 5 => EuclideanSpace.single (2 : Fin 3) (1:ℝ)
  | _ => 0

/-- Linear part of the affine frame fields `wArr` on `X_b`. -/
noncomputable def Mc (P : Params) (i : Fin 6) : E3p →L[ℝ] E3p :=
  match i with
  | 1 => (-2 * Scales.mt P) • (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 3) (1:ℝ))
  | 2 => (-2 * Scales.mt P) • (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 3) (1:ℝ))
  | _ => 0

theorem wArr_eq (P : Params) (i : Fin 6) (X : E3p) : wArr P i X = wc i + Mc P i X := by
  fin_cases i <;> simp [wArr, wc, Mc, mul_smul]

/-- The constant `w_a` of the ODE of `Θ̂`. -/
noncomputable def wv (F : Fam) (a : Fin 6) : E3p := psiSign F a • wc (psiPerm F a)
/-- The linear part `M_a` of the ODE of `Θ̂`. -/
noncomputable def Mv (P : Params) (F : Fam) (a : Fin 6) : E3p →L[ℝ] E3p := psiSign F a • Mc P (psiPerm F a)

theorem wv_add_Mv (P : Params) (F : Fam) (a : Fin 6) (X : E3p) :
    wv F a + Mv P F a X = psiSign F a • wArr P (psiPerm F a) X := by
  simp only [wv, Mv, wArr_eq, ContinuousLinearMap.smul_apply, smul_add]

/-- **The frame ODE of `Θ̂`** (true at every point). -/
theorem thetaHat_fderiv (P : Params) (Fm F : Fam) (mn0 : ℤ × ℤ) (n₀ : E3) (ξ : NX) :
    fderiv ℝ (thetaHat P Fm F mn0 n₀) ξ =
      ∑ a : Fin 6, (chartCoframe P Fm n₀ a ξ).smulRight (wv F a + Mv P F a (thetaHat P Fm F mn0 n₀ ξ)) := by
  set z : E6 := psiHat P Fm n₀ ξ with hz
  set L : NX →L[ℝ] E6 := fderiv ℝ (psiHat P Fm n₀) ξ with hL
  have hf : DifferentiableAt ℝ (fun w : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) (psiE F z) :=
    ((contDiff_Xarr P _ _).differentiable (by simp)) _
  have hpsi : DifferentiableAt ℝ (psiE F) z := ((contDiff_psiE F).differentiable (by simp)) _
  have hpH : DifferentiableAt ℝ (psiHat P Fm n₀) ξ := ((contDiff_psiHat P Fm n₀).differentiable (by simp)) _
  have hcomp : thetaHat P Fm F mn0 n₀ =
      (fun w : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) ∘ psiE F ∘ psiHat P Fm n₀ := rfl
  have hd : fderiv ℝ (thetaHat P Fm F mn0 n₀) ξ =
      (fderiv ℝ (fun w : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)) (psiE F z)).comp
        ((fderiv ℝ (psiE F) z).comp L) := by
    rw [hcomp, fderiv_comp ξ (g := (fun w : E6 => Xarr P (2 * mn0.1) (2 * mn0.2) (toE6.symm w)))
      (f := psiE F ∘ psiHat P Fm n₀) hf (hpsi.comp ξ hpH), fderiv_comp ξ hpsi hpH]
    rfl
  have hexp : ∀ w : NX, L w = ∑ i : Fin 6, (chartCoframe P Fm n₀ i ξ w) • BulkTorsion.Xf P i z := by
    intro w
    exact BulkTorsion.bt_frame_expand P (toE6.symm z) (L w)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply, hexp v, map_sum, map_smul, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [fderiv_psi_Xf P F a z, map_smul, fderiv_Xarr_frame P _ _ (psiPerm F a) (psiE F z), wv_add_Mv]
  rfl

/-! ### Norm bounds for the ODE data -/

theorem abs_apply_le_norm (X : E3p) (i : Fin 3) : |X i| ≤ ‖X‖ := by
  have := PiLp.norm_apply_le X i
  simpa using this

theorem abs_apply_le_norm2 (x : Assembly.Potentials.E2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x i
  simpa using this

theorem Mc_one (P : Params) (X : E3p) :
    Mc P 1 X = (-2 * Scales.mt P * X 1) • (EuclideanSpace.single (2 : Fin 3) (1:ℝ) : E3p) := by
  simp [Mc, mul_smul]

theorem Mc_two (P : Params) (X : E3p) :
    Mc P 2 X = (-2 * Scales.mt P * X 0) • (EuclideanSpace.single (2 : Fin 3) (1:ℝ) : E3p) := by
  simp [Mc, mul_smul]

theorem Mc_apply_bound (P : Params) (i : Fin 6) (X : E3p) : ‖Mc P i X‖ ≤ 2 * Scales.mt P * ‖X‖ := by
  have hm := mt_pos P
  have h2 : ‖(EuclideanSpace.single (2 : Fin 3) (1:ℝ) : E3p)‖ = 1 := by simp
  fin_cases i
  · simp [Mc]; positivity
  · rw [show ((⟨1, by norm_num⟩ : Fin 6)) = 1 from rfl, Mc_one, norm_smul, h2, mul_one, Real.norm_eq_abs]
    have := abs_apply_le_norm X 1
    rw [abs_mul, abs_of_neg (by linarith : -2 * Scales.mt P < 0)]
    nlinarith
  · rw [show ((⟨2, by norm_num⟩ : Fin 6)) = 2 from rfl, Mc_two, norm_smul, h2, mul_one, Real.norm_eq_abs]
    have := abs_apply_le_norm X 0
    rw [abs_mul, abs_of_neg (by linarith : -2 * Scales.mt P < 0)]
    nlinarith
  all_goals (simp [Mc]; positivity)

theorem Mv_norm_le (P : Params) (F : Fam) (a : Fin 6) : ‖Mv P F a‖ ≤ 2 * Scales.mt P := by
  have hm := mt_pos P
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun X => ?_
  simp only [Mv, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_psiSign, one_mul]
  exact Mc_apply_bound P _ X

theorem mt_L2_le (P : Params) (h23 : P.L2 = P.L3) : Scales.mt P * P.L2 ≤ 1 / 8 := by
  have hLT := P.LT_pos
  have h2 := P.L2_ge
  have hL2 := P.L2_pos
  unfold Scales.mt
  rw [← h23, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_pos hLT hL2]

theorem wArr_norm_le (P : Params) (k : Fin 6) (X : E3p) (h0 : 2 * Scales.mt P * |X 0| ≤ 1)
    (h1 : 2 * Scales.mt P * |X 1| ≤ 1) : ‖wArr P k X‖ ≤ 1 := by
  have hm := mt_pos P
  have h2 : ‖(EuclideanSpace.single (2 : Fin 3) (1:ℝ) : E3p)‖ = 1 := by simp
  have hs : ∀ j : Fin 3, ‖(EuclideanSpace.single j (1:ℝ) : E3p)‖ = 1 := by intro j; simp
  fin_cases k
  · simp [wArr]
  · simp only [wArr, norm_smul, h2, mul_one, Real.norm_eq_abs]
    rw [abs_mul, abs_of_neg (by linarith : -2 * Scales.mt P < 0)]
    linarith
  · simp only [wArr, norm_smul, h2, mul_one, Real.norm_eq_abs]
    rw [abs_mul, abs_of_neg (by linarith : -2 * Scales.mt P < 0)]
    linarith
  · simp [wArr, hs]
  · simp [wArr, hs]
  · simp [wArr, hs]

/-- `X_b^{1,2} = 2L₂ (x − λ)` (for `L₂ = L₃`). -/
theorem Xarr_apply_eq (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (i : Fin 2) :
    Xarr P (2 * mn.1) (2 * mn.2) y (Fin.castSucc i) = 2 * P.L2 * (baseUnit P y i - latPt mn i) := by
  have hL2 := P.L2_pos
  fin_cases i
  · simp only [Fin.zero_eta, Fin.castSucc_zero, fa_Xarr0, baseUnit, latPt]
    simp
    field_simp
  · simp only [Fin.mk_one, fa_Xarr1, baseUnit, latPt]
    have : Fin.castSucc (1 : Fin 2) = (1 : Fin 3) := rfl
    rw [this, fa_Xarr1]
    simp
    rw [← h23]
    field_simp

theorem Xarr_abs_le (P : Params) (h23 : P.L2 = P.L3) (mn : ℤ × ℤ) (y : H) (i : Fin 2) :
    |Xarr P (2 * mn.1) (2 * mn.2) y (Fin.castSucc i)| ≤ 2 * P.L2 * ‖baseUnit P y - latPt mn‖ := by
  have hL2 := P.L2_pos
  rw [Xarr_apply_eq P h23, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * P.L2)]
  have := abs_apply_le_norm2 (baseUnit P y - latPt mn) i
  simp only [PiLp.sub_apply] at this
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- The open region on which the ODE of `Θ̂` is used: `|u| < 2L_T`, `|X| < 3L_T/8` and the base point of `ψ_F(Ψ̂ ξ)` within
`1` of the lattice point `mn0`. -/
def thetaRegion (P : Params) (Fm F : Fam) (mn0 : ℤ × ℤ) (n₀ : E3) : Set NX :=
  {ξ | ‖ξ.1‖ < 2 * P.LT ∧ ‖ξ.2‖ < 3 * P.LT / 8 ∧
    ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖ < 1}

theorem isOpen_thetaRegion (P : Params) (Fm F : Fam) (mn0 : ℤ × ℤ) (n₀ : E3) :
    IsOpen (thetaRegion P Fm F mn0 n₀) := by
  have h1 : Continuous (fun ξ : NX => ‖ξ.1‖) := continuous_fst.norm
  have h2 : Continuous (fun ξ : NX => ‖ξ.2‖) := continuous_snd.norm
  have hb : Continuous (fun ξ : NX => baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ)))) :=
    ((contDiff_baseUnit P).continuous).comp ((contDiff_psiE F).comp (contDiff_psiHat P Fm n₀)).continuous
  have h3 : Continuous (fun ξ : NX => ‖baseUnit P (toE6.symm (psiE F (psiHat P Fm n₀ ξ))) - latPt mn0‖) :=
    (hb.sub continuous_const).norm
  exact (isOpen_lt h1 continuous_const).inter ((isOpen_lt h2 continuous_const).inter
    (isOpen_lt h3 continuous_const))

/-- **`Θ̂` has jets `‖D^mΘ̂‖ ≤ C L_T^{1−m}`**, `1 ≤ m ≤ 6`, on the region `thetaRegion` (uniform in `P`, `Fm`, `F`, `mn0`,
`n₀`). By `frame_ode_jets` (JO1) with `κ = 1/16`, `c =` the constant of `chartCoframe_jets`. -/
theorem thetaHat_jets : ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Params), P.L2 = P.L3 → ∀ (Fm F : Fam) (mn0 : ℤ × ℤ) (n₀ : E3)
    (m : ℕ), 1 ≤ m → m ≤ 6 → ∀ ξ ∈ thetaRegion P Fm F mn0 n₀,
    ‖iteratedFDeriv ℝ m (thetaHat P Fm F mn0 n₀) ξ‖ ≤ C * P.LT ^ (1 - (m : ℤ)) := by
  obtain ⟨Ccf, hCcf0, hcf⟩ := chartCoframe_jets
  obtain ⟨C, hC0, hC⟩ := frame_ode_jets (V := E3p) 5 Ccf (1 / 16) hCcf0 (by norm_num)
  refine ⟨C, hC0, fun P h23 Fm F mn0 n₀ m hm1 hm6 ξ hξ => ?_⟩
  have hLT := P.LT_pos
  have hmt := mt_pos P
  have hmL := mt_LT_le' P h23
  have hmL2 := mt_L2_le P h23
  have hL2 := P.L2_pos
  refine hC (thetaHat P Fm F mn0 n₀) (fun a => chartCoframe P Fm n₀ a) (fun a => wv F a) (fun a => Mv P F a)
    (thetaRegion P Fm F mn0 n₀) P.LT (isOpen_thetaRegion P Fm F mn0 n₀) hLT
    ((contDiff_thetaHat P Fm F mn0 n₀).contDiffOn) (fun a => ((hcf P h23 Fm n₀ a).1).contDiffOn)
    (fun ξ' _ => thetaHat_fderiv P Fm F mn0 n₀ ξ') ?_ ?_ ?_ m hm1 (by omega) ξ hξ
  · intro a ξ' hξ'
    rw [wv_add_Mv, norm_smul, Real.norm_eq_abs, abs_psiSign, one_mul]
    have hb := hξ'.2.2
    have b0 := Xarr_abs_le P h23 mn0 (toE6.symm (psiE F (psiHat P Fm n₀ ξ'))) 0
    have b1 := Xarr_abs_le P h23 mn0 (toE6.symm (psiE F (psiHat P Fm n₀ ξ'))) 1
    refine wArr_norm_le P _ _ ?_ ?_
    · have : |thetaHat P Fm F mn0 n₀ ξ' 0| ≤ 2 * P.L2 * 1 := by
        refine b0.trans ?_
        exact mul_le_mul_of_nonneg_left hb.le (by positivity)
      nlinarith
    · have : |thetaHat P Fm F mn0 n₀ ξ' 1| ≤ 2 * P.L2 * 1 := by
        refine b1.trans ?_
        exact mul_le_mul_of_nonneg_left hb.le (by positivity)
      nlinarith
  · intro a
    refine (Mv_norm_le P F a).trans ?_
    rw [le_div_iff₀ hLT]
    nlinarith
  · intro a m' hm' ξ' hξ'
    have := (hcf P h23 Fm n₀ a).2 m' (by omega) ξ' hξ'.1.le hξ'.2.1.le
    exact this

end CoefAux2a
end GaugeExtX
end Approx
end EinsteinSmallDiameter
