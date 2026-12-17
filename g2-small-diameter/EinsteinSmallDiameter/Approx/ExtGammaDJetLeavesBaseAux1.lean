import EinsteinSmallDiameter.Approx.ExtGammaDJetLeavesDefs

/-!
# `Rb_jets` helper 1 (DJ-5): the exact algebra of `Rb`

`Rb = Rem − form2(w)` with `w = ω`-components (constants of size `≤ 4π m̃ ε`) and
`Rem = −m̃²[10X²W₁₂ + 10X¹W₁₀ + 10X⁰W₂₀ − 10X⁰W₅₄ + 20m̃X⁰X¹W₁₄ + 20m̃(X⁰)²W₂₄]`, `W_{ab} = cf_a ∧ cf_b`,
`cf_a = cfA a + cfQ a ξ` (the coframe of `F₀`).
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Approx
namespace DJet
namespace BaseAux

open Construction Construction.PrequantumCert Nil EndDefs GaugeExtX GaugeExtX.JFAux BulkTorsion

/-- `cfE` as a linear form: `cfA a + cfQ a ξ`. -/
noncomputable def cfL (P : Params) (a : Fin 6) (ξ : NX) : NX →L[ℝ] ℝ := cfA a + cfQ P a ξ

theorem cfL_apply (P : Params) (a : Fin 6) (ξ v : NX) : cfL P a ξ v = cfE P ξ v a := by
  have := cf_eq P a ξ v
  rw [ContinuousLinearMap.add_apply] at this
  exact this

theorem chartCoframe_eq_cfL (P : Params) (Fm : Fam) (n₀ : E3) (i : Fin 6) (ξ : NX) :
    chartCoframe P Fm n₀ i ξ = BulkTorsion.psiSign Fm i • cfL P (BulkTorsion.psiPerm Fm i) ξ := by
  refine ContinuousLinearMap.ext (fun v => ?_)
  rw [chartCoframe_apply, ContinuousLinearMap.smul_apply, cfL_apply, smul_eq_mul]

/-- `W a b = cf_a ∧ cf_b`. -/
noncomputable def Wc (P : Params) (a b : Fin 6) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeNX (cfL P a ξ) (cfL P b ξ)

/-- The remainder form (explicit polynomial). -/
noncomputable def Remf (P : Params) (ξ : NX) : NX [⋀^Fin 2]→L[ℝ] ℝ :=
  (-(10 * Scales.mt P ^ 2 * ξ.2 2)) • Wc P 1 2 ξ + (-(10 * Scales.mt P ^ 2 * ξ.2 1)) • Wc P 1 0 ξ +
    (-(10 * Scales.mt P ^ 2 * ξ.2 0)) • Wc P 2 0 ξ + (10 * Scales.mt P ^ 2 * ξ.2 0) • Wc P 5 4 ξ +
    (-(20 * Scales.mt P ^ 3 * (ξ.2 0 * ξ.2 1))) • Wc P 1 4 ξ + (-(20 * Scales.mt P ^ 3 * (ξ.2 0 * ξ.2 0))) • Wc P 2 4 ξ

/-- Frame constants `F₀`-part. -/
noncomputable def f0c (P : Params) (i j : Fin 6) : ℝ :=
  Scales.mt P * (5 * evp 0 5 i j - 3 * evp 1 3 i j + 3 * evp 2 4 i j)

/-- The `ω`-components. -/
noncomputable def wc (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (i j : Fin 6) : ℝ :=
  f0c P i j - baseCoef P a b i j (psiHat P Fm n₀ 0)

theorem k_eq (P : Params) : P.LT / (P.L2 * P.L3) = 2 * Scales.mt P := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  unfold Scales.mt
  field_simp

theorem baseCoef_const_eq (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (i j : Fin 6) (η : NX) :
    baseCoef P a b i j (psiHat P Fm n₀ η) = f0c P i j - wc P Fm a b n₀ i j := by
  unfold wc
  have : baseCoef P a b i j (psiHat P Fm n₀ η) = baseCoef P a b i j (psiHat P Fm n₀ 0) :=
    CoefAux1.baseC_const P a b i j _ _
  rw [this]; ring

/-- `½ Σ_{ij} evp c d i j  A_i∧A_j = A_c ∧ A_d`. -/
theorem sum_evp_wedge (A : Fin 6 → NX →L[ℝ] ℝ) (c d : Fin 6) :
    ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp c d i j) • wedgeNX (A i) (A j) = wedgeNX (A c) (A d) := by
  ext v
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, wedgeNX_apply, smul_eq_mul]
  unfold evp
  simp only [mul_sub, sub_mul, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp [Finset.sum_ite_eq]
  ring

theorem form2_f0 (P : Params) (Fm : Fam) (n₀ : E3) (ξ : NX) :
    form2 P Fm n₀ (fun i j _ => f0c P i j) ξ =
      Scales.mt P • (5 • Wc P 0 5 ξ - 3 • Wc P 1 3 ξ + 3 • Wc P 2 4 ξ) := by
  have h := fun c d => sum_evp_wedge (fun i => chartCoframe P Fm n₀ i ξ) c d
  have e : form2 P Fm n₀ (fun i j _ => f0c P i j) ξ =
      (5 * Scales.mt P) • ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp 0 5 i j) • wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ)
      + (-(3 * Scales.mt P)) • ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp 1 3 i j) • wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ)
      + (3 * Scales.mt P) • ∑ i : Fin 6, ∑ j : Fin 6, ((1 / 2 : ℝ) * evp 2 4 i j) • wedgeNX (chartCoframe P Fm n₀ i ξ) (chartCoframe P Fm n₀ j ξ) := by
    unfold form2
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib, smul_smul]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    unfold f0c
    rw [← add_smul, ← add_smul]
    congr 1
    ring
  rw [e, h 0 5, h 1 3, h 2 4]
  ext v
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sub_apply,
    wedgeNX_apply, Wc, smul_eq_mul, nsmul_eq_mul, chartCoframe_eq_cfL]
  cases Fm <;> simp [BulkTorsion.psiSign, BulkTorsion.psiPerm] <;> ring

/-- `d` of a one-form `L : NX → (NX →L ℝ)` on a pair. -/
theorem extDeriv_oneForm_NX (L : NX → (NX →L[ℝ] ℝ)) {z : NX} (hL : DifferentiableAt ℝ L z) (a b : NX) :
    extDeriv (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (L z)) z ![a, b] =
      fderiv ℝ L z a b - fderiv ℝ L z b a := by
  have hd : DifferentiableAt ℝ (fun z => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (L z)) z :=
    (((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := NX) (F := ℝ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt).comp z hL :)
  rw [extDeriv_apply hd, Fin.sum_univ_two]
  have h0 : (Fin.removeNth 0 ![a, b]) = ![b] := by
    funext i; fin_cases i; rfl
  have h1 : (Fin.removeNth 1 ![a, b]) = ![a] := by
    funext i; fin_cases i; rfl
  rw [h0, h1]
  have hf : ∀ (x w : NX), fderiv ℝ (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (L y) ![w]) z x =
      fderiv ℝ L z x w := by
    intro x w
    have e : (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (L y) ![w]) = fun y => L y w := by
      funext y; simp
    rw [e, (hL.hasFDerivAt.clm_apply (hasFDerivAt_const w z)).fderiv]
    simp
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  show fderiv ℝ (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (L y) ![b]) z a +
      -(fderiv ℝ (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (L y) ![a]) z b) = _
  rw [hf, hf, sub_eq_add_neg]

theorem lamHat0_hasFDerivAt (P : Params) (ξ : NX) :
    HasFDerivAt (ExtJet.lamHat P 0)
      (-(P.LT / (P.L2 * P.L3)) • (pr1 1).smulRight (pr1 2)) ξ := by
  have h1 : HasFDerivAt (fun η : NX => (P.LT / (P.L2 * P.L3) * η.1 1)) ((P.LT / (P.L2 * P.L3)) • pr1 1) ξ := by
    have := (pr1 1).hasFDerivAt (x := ξ)
    exact (this.const_mul (P.LT / (P.L2 * P.L3))).congr_fderiv (ContinuousLinearMap.ext fun v => by simp [pr1_apply])
  have h2 := h1.smul (hasFDerivAt_const (pr1 2) ξ)
  have h3 := (hasFDerivAt_const (pr1 0) ξ).sub h2
  have e : ExtJet.lamHat P 0 = fun η => pr1 0 - (P.LT / (P.L2 * P.L3) * η.1 1) • pr1 2 := by
    funext η; simp [ExtJet.lamHat, pr1_apply]
  rw [e]
  refine h3.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
  simp [pr1_apply]
  ring

/-- The derivative of `θ̂`: `D θ̂ (v) (w) = −5m̃ v²₂ λ̂⁰(w) + 5m̃k X² v¹₁ w¹₂ + 3m̃ v²₀ w¹₁ − 3m̃ v²₁ w¹₂`. -/
theorem thetaHat_fderiv (P : Params) (ξ v w : NX) :
    DifferentiableAt ℝ (ExtJet.thetaHat P) ξ ∧
    fderiv ℝ (ExtJet.thetaHat P) ξ v w =
      (-5 * Scales.mt P * v.2 2) * (w.1 0 - 2 * Scales.mt P * ξ.1 1 * w.1 2)
        + 5 * Scales.mt P * (2 * Scales.mt P) * ξ.2 2 * v.1 1 * w.1 2
        + 3 * Scales.mt P * v.2 0 * w.1 1 - 3 * Scales.mt P * v.2 1 * w.1 2 := by
  have hl0 := lamHat0_hasFDerivAt P ξ
  have hl1 : HasFDerivAt (ExtJet.lamHat P 1) (0 : NX →L[ℝ] (NX →L[ℝ] ℝ)) ξ := by
    have : ExtJet.lamHat P 1 = fun _ => pr1 1 := rfl
    rw [this]; exact hasFDerivAt_const _ _
  have hl2 : HasFDerivAt (ExtJet.lamHat P 2) (0 : NX →L[ℝ] (NX →L[ℝ] ℝ)) ξ := by
    have : ExtJet.lamHat P 2 = fun _ => pr1 2 := rfl
    rw [this]; exact hasFDerivAt_const _ _
  have hc : ∀ (c : ℝ) (j : Fin 3), HasFDerivAt (fun η : NX => c * η.2 j) (c • pr2 j) ξ := fun c j =>
    ((pr2 j).hasFDerivAt (x := ξ)).const_mul c |>.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [pr2_apply])
  have a0 := (hc (-5 * Scales.mt P) 2).smul hl0
  have a1 := (hc (3 * Scales.mt P) 0).smul hl1
  have a2 := (hc (3 * Scales.mt P) 1).smul hl2
  have h := (a0.add a1).sub a2
  have h' : HasFDerivAt (ExtJet.thetaHat P) _ ξ := h
  refine ⟨h'.differentiableAt, ?_⟩
  rw [h'.fderiv]
  have hk := k_eq P
  simp [ExtJet.lamHat, pr1_apply, pr2_apply, hk]
  ring

theorem dTh_apply (P : Params) (n₀ : E3) (ξ v w : NX) :
    dTh P n₀ ξ ![v, w] =
      ((-5 * Scales.mt P * v.2 2) * (w.1 0 - 2 * Scales.mt P * ξ.1 1 * w.1 2)
        + 5 * Scales.mt P * (2 * Scales.mt P) * ξ.2 2 * v.1 1 * w.1 2
        + 3 * Scales.mt P * v.2 0 * w.1 1 - 3 * Scales.mt P * v.2 1 * w.1 2) -
      ((-5 * Scales.mt P * w.2 2) * (v.1 0 - 2 * Scales.mt P * ξ.1 1 * v.1 2)
        + 5 * Scales.mt P * (2 * Scales.mt P) * ξ.2 2 * w.1 1 * v.1 2
        + 3 * Scales.mt P * w.2 0 * v.1 1 - 3 * Scales.mt P * w.2 1 * v.1 2) := by
  have hfun : nxFramed P n₀ (thetaLinNX P) =
      fun η => ContinuousAlternatingMap.ofSubsingleton ℝ NX ℝ (0 : Fin 1) (ExtJet.thetaHat P η) :=
    funext (ExtJet.thetaFramed_eq P n₀)
  unfold dTh
  rw [hfun]
  have h := extDeriv_oneForm_NX (ExtJet.thetaHat P) (thetaHat_fderiv P ξ 0 0).1 v w
  refine h.trans ?_
  rw [(thetaHat_fderiv P ξ v w).2, (thetaHat_fderiv P ξ w v).2]

theorem form2_sub (P : Params) (Fm : Fam) (n₀ : E3) (c d : Fin 6 → Fin 6 → NX → ℝ) (ξ : NX) :
    form2 P Fm n₀ (fun i j η => c i j η - d i j η) ξ = form2 P Fm n₀ c ξ - form2 P Fm n₀ d ξ := by
  unfold form2
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  show (1 / 2 * (c i j ξ - d i j ξ)) • _ = _
  ext v
  simp only [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  ring

theorem Rb_eq (P : Params) (Fm : Fam) (a b : ℝ) (n₀ : E3) (ξ : NX) :
    Rb P Fm a b n₀ ξ = Remf P ξ - form2 P Fm n₀ (fun i j _ => wc P Fm a b n₀ i j) ξ := by
  have e1 : form2 P Fm n₀ (fun i j η => baseCoef P a b i j (psiHat P Fm n₀ η)) ξ =
      form2 P Fm n₀ (fun i j η => f0c P i j - wc P Fm a b n₀ i j) ξ := by
    unfold form2
    simp only [baseCoef_const_eq]
  unfold Rb
  rw [e1, form2_sub, form2_f0]
  have key : Scales.mt P • (5 • Wc P 0 5 ξ - 3 • Wc P 1 3 ξ + 3 • Wc P 2 4 ξ) - dTh P n₀ ξ = Remf P ξ := by
    ext v
    have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
    rw [hv]
    simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, wedgeNX_apply, Remf, Wc, smul_eq_mul, nsmul_eq_mul, dTh_apply, cfL_apply]
    simp [cfE, k_eq]
    ring
  rw [← key]
  abel

end BaseAux
end DJet
end Approx
end EinsteinSmallDiameter
