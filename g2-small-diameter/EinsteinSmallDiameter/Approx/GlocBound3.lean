import EinsteinSmallDiameter.Approx.GlocBound2
import EinsteinSmallDiameter.Approx.CurvatureMonopoleAux7
import EinsteinSmallDiameter.Approx.Gauge8Odd
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux6

/-!
# Uniform frame bound of `G_loc`, part 3: the product chart in the frame (product-frame lemma)

`chart_frame_coeff`: for `p = (n, X)`, `‖X‖ < L_T/4`, `u = (u₁, u₂)`: the frame coefficients
`eLin P y c (d chartE6 u)`, `y = chartF P Fm n X`, are bounded by `2(|λ(u₁)|₁ + ‖u₂‖)`.
Route: the chart of the base family `F0` is `ι(n,X) = prodChart(n, X/L)`; its derivative is explicit
(`iota_coords`), `eLin` of it are the product-frame formulas `e¹ = λ¹ − 2m̃X⁴dX⁵, …`; the other families by `ψ_F`
(`fderiv_psi_Xf`).
-/

open scoped ContDiff
open Filter
open EinsteinSmallDiameter.Construction EinsteinSmallDiameter.Existence EinsteinSmallDiameter.Nil
namespace EinsteinSmallDiameter.Approx.BulkTorsion
open Construction Existence Nil Curv Curv.CS Curv.CD Curv.CM Assembly.Potentials
open Construction.PrequantumCert

/-- The `F0`-product chart in the coordinates `E6`. -/
noncomputable def iotaC (P : Params) (p : Construction.E3 × Construction.E3) : E6 :=
  toE6 (prodChart (p.1 0) (p.1 1) (p.1 2) (p.2 0 / P.L2) (p.2 1 / P.L3) (p.2 2 / P.LT))

theorem gl3_coord_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (f : X → E6) (p u : X)
    (hf : ∀ j, DifferentiableAt ℝ (fun x => f x j) p) (j : Fin 6) :
    (fderiv ℝ f p u) j = fderiv ℝ (fun x => f x j) p u := by
  have hd : DifferentiableAt ℝ f p := (differentiableAt_piLp 2).2 hf
  have h1 := (hasFDerivWithinAt_piLp 2 (f := f) (f' := fderiv ℝ f p) (t := Set.univ) (y := p)).1
    hd.hasFDerivAt.hasFDerivWithinAt j
  have h2 := h1.hasFDerivAt Filter.univ_mem
  rw [h2.fderiv]
  rfl

theorem gl3_iota_fderiv_coord (a b c : ℝ) (p u : Construction.E3 × Construction.E3) (j : Fin 6) :
  (fderiv ℝ (fun q : Construction.E3 × Construction.E3 => (WithLp.toLp 2 ![q.1 0, q.1 1, q.1 2, q.2 0 / a, q.2 1 / b,
      q.2 2 / c + q.1 1 * (q.2 1 / b) + q.1 2 * (q.2 0 / a)] : E6)) p u) j =
   ![u.1 0, u.1 1, u.1 2, u.2 0 / a, u.2 1 / b,
      u.2 2 / c + (u.1 1 * (p.2 1 / b) + p.1 1 * (u.2 1 / b)) + (u.1 2 * (p.2 0 / a) + p.1 2 * (u.2 0 / a))] j := by
  have h1 : ∀ k : Fin 3, HasFDerivAt (fun q : Construction.E3 × Construction.E3 => q.1 k)
      ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ Construction.E3 Construction.E3)) p := fun k =>
    ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ Construction.E3 Construction.E3)).hasFDerivAt
  have h2 : ∀ k : Fin 3, HasFDerivAt (fun q : Construction.E3 × Construction.E3 => q.2 k)
      ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Construction.E3 Construction.E3)) p := fun k =>
    ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ Construction.E3 Construction.E3)).hasFDerivAt
  have h3 := (h2 0).mul_const a⁻¹
  have h4 := (h2 1).mul_const b⁻¹
  have h5 := (((h2 2).mul_const c⁻¹).add ((h1 1).mul ((h2 1).mul_const b⁻¹))).add ((h1 2).mul ((h2 0).mul_const a⁻¹))
  have e3 : (fun q : Construction.E3 × Construction.E3 => q.2 0 / a) = fun y => y.2 0 * a⁻¹ := by funext q; simp [div_eq_mul_inv]
  have e4 : (fun q : Construction.E3 × Construction.E3 => q.2 1 / b) = fun y => y.2 1 * b⁻¹ := by funext q; simp [div_eq_mul_inv]
  have e5 : (fun q : Construction.E3 × Construction.E3 => q.2 2 / c + q.1 1 * (q.2 1 / b) + q.1 2 * (q.2 0 / a)) =
      ((fun y : Construction.E3 × Construction.E3 => y.2 2 * c⁻¹) + (fun q : Construction.E3 × Construction.E3 => q.1 1) * (fun y : Construction.E3 × Construction.E3 => y.2 1 * b⁻¹)) +
        (fun q : Construction.E3 × Construction.E3 => q.1 2) * (fun y : Construction.E3 × Construction.E3 => y.2 0 * a⁻¹) := by
    funext q; simp [div_eq_mul_inv]
  have hd : ∀ j : Fin 6, DifferentiableAt ℝ (fun q : Construction.E3 × Construction.E3 => (WithLp.toLp 2 ![q.1 0, q.1 1, q.1 2, q.2 0 / a, q.2 1 / b,
      q.2 2 / c + q.1 1 * (q.2 1 / b) + q.1 2 * (q.2 0 / a)] : E6) j) p := by
    intro j
    fin_cases j
    · exact (h1 0).differentiableAt
    · exact (h1 1).differentiableAt
    · exact (h1 2).differentiableAt
    · show DifferentiableAt ℝ (fun q : Construction.E3 × Construction.E3 => q.2 0 / a) p
      rw [e3]; exact h3.differentiableAt
    · show DifferentiableAt ℝ (fun q : Construction.E3 × Construction.E3 => q.2 1 / b) p
      rw [e4]; exact h4.differentiableAt
    · show DifferentiableAt ℝ (fun q : Construction.E3 × Construction.E3 => q.2 2 / c + q.1 1 * (q.2 1 / b) + q.1 2 * (q.2 0 / a)) p
      rw [e5]; exact h5.differentiableAt
  rw [gl3_coord_fderiv _ p u hd j]
  fin_cases j
  · show fderiv ℝ (fun q : Construction.E3 × Construction.E3 => q.1 0) p u = u.1 0
    rw [(h1 0).fderiv]; rfl
  · show fderiv ℝ (fun q : Construction.E3 × Construction.E3 => q.1 1) p u = u.1 1
    rw [(h1 1).fderiv]; rfl
  · show fderiv ℝ (fun q : Construction.E3 × Construction.E3 => q.1 2) p u = u.1 2
    rw [(h1 2).fderiv]; rfl
  · show fderiv ℝ (fun q : Construction.E3 × Construction.E3 => q.2 0 / a) p u = u.2 0 / a
    rw [e3, h3.fderiv]; simp [div_eq_mul_inv]; ring
  · show fderiv ℝ (fun q : Construction.E3 × Construction.E3 => q.2 1 / b) p u = u.2 1 / b
    rw [e4, h4.fderiv]; simp [div_eq_mul_inv]; ring
  · show fderiv ℝ (fun q : Construction.E3 × Construction.E3 => q.2 2 / c + q.1 1 * (q.2 1 / b) + q.1 2 * (q.2 0 / a)) p u = _
    rw [e5, h5.fderiv]; simp [div_eq_mul_inv]; ring

theorem psiPerm_inj (F : Fam) : Function.Injective (psiPerm F) := by
  cases F <;> decide

theorem psiSign_mul_self (F : Fam) (c : Fin 6) : psiSign F c * psiSign F c = 1 := by
  have := abs_psiSign F c
  rw [← abs_mul_abs_self, this]; norm_num

/-- `ψ_F` transports the frame coefficients: `eLin_c (dΦ_F t) = s_c eLin_{πc} t`. -/
theorem fderiv_phiE_frame (P : Params) (F : Fam) (q t : E6) (c : Fin 6) :
    eLin P (toE6.symm (phiE F q)) c (fderiv ℝ (phiE F) q t) =
      psiSign F c * eLin P (toE6.symm q) (psiPerm F c) t := by
  set z := phiE F q with hz
  set t' := fderiv ℝ (phiE F) q t with ht'
  have hcomp : fderiv ℝ (psiE F) z (fderiv ℝ (phiE F) q t) = t := by
    have hid : (psiE F) ∘ (phiE F) = id := funext (psiE_phiE F)
    have h1 := fderiv_comp q (((contDiff_psiE F).differentiable (by simp)) z)
      (((contDiff_phiE F).differentiable (by simp)) q)
    rw [hid, fderiv_id] at h1
    have := congrArg (fun L => L t) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    exact this.symm
  have hpsiq : psiE F z = q := psiE_phiE F q
  have hexp := bt_frame_expand P (toE6.symm z) t'
  have hx : ∀ k : Fin 6, frameVec P (toE6.symm z) k = Xf P k z := fun k => rfl
  have hts : t = ∑ k : Fin 6, (eLin P (toE6.symm z) k t' * psiSign F k) • Xf P (psiPerm F k) q := by
    calc t = fderiv ℝ (psiE F) z t' := hcomp.symm
      _ = _ := by
        conv_lhs => rw [hexp]
        simp only [map_sum, map_smul, hx, fderiv_psi_Xf, hpsiq, smul_smul]
  have hy0 : eLin P (toE6.symm q) (psiPerm F c) t = eLin P (toE6.symm z) c t' * psiSign F c := by
    rw [hts]
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · have : eLin P (toE6.symm q) (psiPerm F c) (Xf P (psiPerm F c) q) = 1 := by
        have := eLin_frameVec P (toE6.symm q) (psiPerm F c) (psiPerm F c)
        simpa [Xf] using this
      rw [this, mul_one]
    · intro k _ hk
      have : eLin P (toE6.symm q) (psiPerm F c) (Xf P (psiPerm F k) q) = 0 := by
        have := eLin_frameVec P (toE6.symm q) (psiPerm F c) (psiPerm F k)
        have hne : psiPerm F c ≠ psiPerm F k := fun h => hk (psiPerm_inj F h).symm
        simpa [Xf, hne] using this
      rw [this, mul_zero]
    · simp
  rw [hy0]
  have := psiSign_mul_self F c
  linear_combination (-(eLin P (toE6.symm z) c t')) * this


theorem iotaC_eq (P : Params) : iotaC P = fun q : Construction.E3 × Construction.E3 => (WithLp.toLp 2 ![q.1 0, q.1 1, q.1 2, q.2 0 / P.L2, q.2 1 / P.L3,
      q.2 2 / P.LT + q.1 1 * (q.2 1 / P.L3) + q.1 2 * (q.2 0 / P.L2)] : E6) := rfl

theorem npd6C_eq_phiE (P : Params) (Fm : Fam) (p : Construction.E3 × Construction.E3) :
    npd6C P Fm p = phiE Fm (iotaC P p) := by
  simp only [npd6C, chartF, phiE, iotaC, Equiv.symm_apply_apply]

/-- The product-frame lemma for the base chart: explicit frame coefficients of `dι(u)`. -/
theorem iota_eLin (P : Params) (p u : Construction.E3 × Construction.E3) (c : Fin 6) :
    eLin P (toE6.symm (iotaC P p)) c (fderiv ℝ (iotaC P) p u) =
      ![P.LT * (u.1 0 - p.1 1 * u.1 2) - 2 * Scales.mt P * p.2 0 * u.2 1,
        P.L2 * u.1 1, P.L3 * u.1 2, u.2 0, u.2 1,
        u.2 2 + 2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2))] c := by
  have hL2 := P.L2_pos
  have hL3 := P.L3_pos
  have hT := P.LT_pos
  have hco : ∀ j, (fderiv ℝ (iotaC P) p u) j = ![u.1 0, u.1 1, u.1 2, u.2 0 / P.L2, u.2 1 / P.L3,
      u.2 2 / P.LT + (u.1 1 * (p.2 1 / P.L3) + p.1 1 * (u.2 1 / P.L3)) +
        (u.1 2 * (p.2 0 / P.L2) + p.1 2 * (u.2 0 / P.L2))] j := by
    intro j
    rw [iotaC_eq]
    exact gl3_iota_fderiv_coord P.L2 P.L3 P.LT p u j
  have e2 : (toE6.symm (iotaC P p)).y2 = p.1 1 := rfl
  have e3 : (toE6.symm (iotaC P p)).y3 = p.1 2 := rfl
  have e4 : (toE6.symm (iotaC P p)).y4 = p.2 0 / P.L2 := rfl
  fin_cases c
  · simp only [eLin, etaLin, dy, PiLp.proj_apply, Fin.zero_eta, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
      hco, e2, e4, smul_eq_mul]
    simp only [Matrix.cons_val]
    unfold Scales.mt
    field_simp
    try ring
  · simp only [eLin, etaLin, dy, PiLp.proj_apply, ContinuousLinearMap.smul_apply, hco, smul_eq_mul]
    simp
  · simp only [eLin, etaLin, dy, PiLp.proj_apply, ContinuousLinearMap.smul_apply, hco, smul_eq_mul]
    simp
  · simp only [eLin, etaLin, dy, PiLp.proj_apply, ContinuousLinearMap.smul_apply, hco, smul_eq_mul]
    simp; field_simp
  · simp only [eLin, etaLin, dy, PiLp.proj_apply, ContinuousLinearMap.smul_apply, hco, smul_eq_mul]
    simp; field_simp
  · simp [eLin, etaLin, dy, hco, e2, e3]
    unfold Scales.mt
    field_simp
    try ring


theorem two_mt_norm_le (P : Params) (X : Construction.E3) (hX : ‖X‖ < P.LT / 4) : 2 * Scales.mt P * ‖X‖ ≤ 1 / 64 := by
  have hmL := Gauge8.mt_mul_LT_le P
  have hmt : 0 < Scales.mt P := mt_pos P
  have := mul_le_mul_of_nonneg_left hX.le (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
  nlinarith

/-- The coefficient vector of `dι(u)` is bounded by `2(|λ(u₁)|₁ + ‖u₂‖)`. -/
theorem iota_coeff_bound (P : Params) (p u : Construction.E3 × Construction.E3) (hX : ‖p.2‖ < P.LT / 4) (k : Fin 6) :
    |![P.LT * (u.1 0 - p.1 1 * u.1 2) - 2 * Scales.mt P * p.2 0 * u.2 1,
        P.L2 * u.1 1, P.L3 * u.1 2, u.2 0, u.2 1,
        u.2 2 + 2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2))] k| ≤
      2 * (Gauge8.lamNormE P p.1 u.1 + ‖u.2‖) := by
  have hmt : 0 < Scales.mt P := mt_pos P
  have hk := two_mt_norm_le P p.2 hX
  have hn2 := norm_nonneg u.2
  have hnX := norm_nonneg p.2
  have ha1 := abs_nonneg (P.LT * (u.1 0 - p.1 1 * u.1 2))
  have ha2 := abs_nonneg (P.L2 * u.1 1)
  have ha3 := abs_nonneg (P.L3 * u.1 2)
  have hlam : Gauge8.lamNormE P p.1 u.1 = |P.LT * (u.1 0 - p.1 1 * u.1 2)| + |P.L2 * u.1 1| + |P.L3 * u.1 2| := rfl
  rw [hlam]
  have c0 : |p.2 0| ≤ ‖p.2‖ := abs_coord_le_norm _ 0
  have c1 : |p.2 1| ≤ ‖p.2‖ := abs_coord_le_norm _ 1
  have d0 : |u.2 0| ≤ ‖u.2‖ := abs_coord_le_norm _ 0
  have d1 : |u.2 1| ≤ ‖u.2‖ := abs_coord_le_norm _ 1
  have d2 : |u.2 2| ≤ ‖u.2‖ := abs_coord_le_norm _ 2
  have t1 : |2 * Scales.mt P * p.2 0 * u.2 1| ≤ 1 / 64 * ‖u.2‖ := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have : 2 * Scales.mt P * |p.2 0| ≤ 1 / 64 := le_trans (mul_le_mul_of_nonneg_left c0 (by positivity)) hk
    exact mul_le_mul this d1 (abs_nonneg _) (by norm_num)
  have t2 : |2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2))| ≤
      1 / 64 * (|P.L2 * u.1 1| + |P.L3 * u.1 2|) := by
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Scales.mt P)]
    have h1 : |p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2)| ≤ ‖p.2‖ * (|P.L2 * u.1 1| + |P.L3 * u.1 2|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (p.2 1) (P.L2 * u.1 1), abs_mul (p.2 0) (P.L3 * u.1 2)]
      nlinarith [mul_le_mul_of_nonneg_right c1 ha2, mul_le_mul_of_nonneg_right c0 ha3]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 2 * Scales.mt P)
    have h3 := mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ) ≤ |P.L2 * u.1 1| + |P.L3 * u.1 2|)
    nlinarith [h2, h3]
  fin_cases k
  · show |P.LT * (u.1 0 - p.1 1 * u.1 2) - 2 * Scales.mt P * p.2 0 * u.2 1| ≤ _
    have := abs_sub (P.LT * (u.1 0 - p.1 1 * u.1 2)) (2 * Scales.mt P * p.2 0 * u.2 1)
    linarith
  · show |P.L2 * u.1 1| ≤ _
    linarith
  · show |P.L3 * u.1 2| ≤ _
    linarith
  · show |u.2 0| ≤ _
    linarith
  · show |u.2 1| ≤ _
    linarith
  · show |u.2 2 + 2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2))| ≤ _
    have := abs_add_le (u.2 2) (2 * Scales.mt P * (p.2 1 * (P.L2 * u.1 1) + p.2 0 * (P.L3 * u.1 2)))
    linarith

/-- **Product-frame coefficient bound.** The frame coefficients of `d chartE6 (u)` at `chartF n X` are `≤ 2(|λ(u₁)|₁ + ‖u₂‖)`. -/
theorem chart_frame_coeff (P : Params) (Fm : Fam) (p u : Construction.E3 × Construction.E3) (hX : ‖p.2‖ < P.LT / 4) (c : Fin 6) :
    |eLin P (chartF P Fm p.1 p.2) c (fderiv ℝ (npd6C P Fm) p u)| ≤
      2 * (Gauge8.lamNormE P p.1 u.1 + ‖u.2‖) := by
  have hfun : npd6C P Fm = (phiE Fm) ∘ (iotaC P) := funext (npd6C_eq_phiE P Fm)
  have hι : DifferentiableAt ℝ (iotaC P) p := by
    have : ContDiff ℝ ∞ (iotaC P) := by
      have hc : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : Construction.E3 × Construction.E3 => q.1 k) := fun k =>
        ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).contDiff).comp contDiff_fst
      have hd : ∀ (k : Fin 3), ContDiff ℝ ∞ (fun q : Construction.E3 × Construction.E3 => q.2 k) := fun k =>
        ((EuclideanSpace.proj k : Construction.E3 →L[ℝ] ℝ).contDiff).comp contDiff_snd
      rw [iotaC_eq, contDiff_piLp]
      intro i
      fin_cases i <;> simp <;> fun_prop
    exact this.differentiable (by simp) p
  have hchain : fderiv ℝ (npd6C P Fm) p u = fderiv ℝ (phiE Fm) (iotaC P p) (fderiv ℝ (iotaC P) p u) := by
    rw [hfun, fderiv_comp p (((contDiff_phiE Fm).differentiable (by simp)) _) hι]
    rfl
  have hy : chartF P Fm p.1 p.2 = toE6.symm (phiE Fm (iotaC P p)) := by
    rw [← npd6C_eq_phiE]; simp [npd6C]
  rw [hchain, hy, fderiv_phiE_frame, iota_eLin, abs_mul, abs_psiSign, one_mul]
  exact iota_coeff_bound P p u hX _

end EinsteinSmallDiameter.Approx.BulkTorsion
