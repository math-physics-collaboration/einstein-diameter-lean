import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxLap
import TauCeti.Analysis.Calculus.FDeriv.Adjugate

/-!
# Pointwise formula for the coordinate Laplacian (helper file for `barrier_of_end`)

For a metric `P` given by coefficient functions differentiable at `z` with `det P z > 0`, and `f` twice differentiable
at `z`, `coordLap P f z` equals the algebraic expression `lapExpr (P⁻¹) (∂P) (∂f) (∂²f)` (the factor `√det` cancels;
Jacobi's formula and the derivative of the inverse).
-/

open scoped ContDiff ComplexConjugate Matrix Matrix.Norms.Operator

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

section CalcSec

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- determinant of an entrywise differentiable matrix field: derivative (Jacobi). -/
theorem hasFDerivAt_det_comp (A : E → Fin 4 → Fin 4 → ℝ) (z : E)
    (hA : ∀ k l, DifferentiableAt ℝ (fun w => A w k l) z) (hu : IsUnit (Matrix.of (A z)).det) :
    HasFDerivAt (fun w => (Matrix.of (A w)).det)
      ((Matrix.of (A z)).det • ∑ k : Fin 4, ∑ l : Fin 4,
        (Matrix.of (A z))⁻¹ k l • fderiv ℝ (fun w => A w l k) z) z := by
  let D : E →L[ℝ] Fin 4 → Fin 4 → ℝ :=
    ContinuousLinearMap.pi (fun k => ContinuousLinearMap.pi (fun l => fderiv ℝ (fun y => A y k l) z))
  have hD : HasFDerivAt A D z := by
    apply hasFDerivAt_pi.mpr; intro k; apply hasFDerivAt_pi.mpr; intro l
    exact (hA k l).hasFDerivAt
  let rowsToMatrix : (Fin 4 → Fin 4 → ℝ) →L[ℝ] Matrix (Fin 4) (Fin 4) ℝ :=
    (Matrix.ofContinuousLinearEquiv ℝ).toContinuousLinearMap
  have rowsToMatrix_apply (M : Fin 4 → Fin 4 → ℝ) : rowsToMatrix M = Matrix.of M :=
    congrFun (Matrix.coe_ofContinuousLinearEquiv ℝ) M
  have hMatrix := rowsToMatrix.hasFDerivAt.comp z hD
  have hdetComp :=
    (Matrix.differentiable_det (rowsToMatrix (A z))).hasFDerivAt.comp z hMatrix
  have hd : ∀ v, fderiv ℝ (fun y => (Matrix.of (A y)).det) z v =
      fderiv ℝ Matrix.det (Matrix.of (A z)) (Matrix.of (D v)) := by
    intro v
    have e : (fun y => (Matrix.of (A y)).det) = Matrix.det ∘ A := rfl
    rw [e]
    have h := congrArg (fun L : E →L[ℝ] ℝ => L v) hdetComp.fderiv
    have houter := ContinuousLinearMap.comp_apply
      (fderiv ℝ Matrix.det (rowsToMatrix (A z))) (rowsToMatrix.comp D) v
    have hinner := ContinuousLinearMap.comp_apply rowsToMatrix D v
    have heval := h.trans (houter.trans
      (congrArg (fderiv ℝ Matrix.det (rowsToMatrix (A z))) hinner))
    simpa only [Function.comp_def, rowsToMatrix_apply] using heval
  have hdiff : DifferentiableAt ℝ (fun y => (Matrix.of (A y)).det) z := by
    exact hdetComp.differentiableAt
  refine hdiff.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hd v, Matrix.fderiv_det_apply hu]
  simp [Matrix.trace, Matrix.mul_apply, D, Finset.mul_sum]


omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem inv_entry_eq (A : E → Fin 4 → Fin 4 → ℝ) (w : E) (i j : Fin 4) :
    (Matrix.of (A w))⁻¹ i j = ((Matrix.of (A w)).det)⁻¹ * (Matrix.of (A w)).adjugate i j := by
  rw [Matrix.inv_def]; simp [Ring.inverse_eq_inv']

theorem differentiableAt_inv_entry (A : E → Fin 4 → Fin 4 → ℝ) (z : E)
    (hA : ∀ k l, DifferentiableAt ℝ (fun w => A w k l) z) (hu : IsUnit (Matrix.of (A z)).det) (i j : Fin 4) :
    DifferentiableAt ℝ (fun w => (Matrix.of (A w))⁻¹ i j) z := by
  have h1 := (hasFDerivAt_det_comp A z hA hu).differentiableAt
  have h2 := Matrix.differentiableAt_adjugate_apply (fun w => Matrix.of (A w)) z hA i j
  simp_rw [inv_entry_eq]
  exact (h1.inv hu.ne_zero).mul h2

theorem fderiv_inv_entry (A : E → Fin 4 → Fin 4 → ℝ) (z : E)
    (hA : ∀ k l, DifferentiableAt ℝ (fun w => A w k l) z) (hu : IsUnit (Matrix.of (A z)).det) (i j : Fin 4)
    (v : E) :
    fderiv ℝ (fun w => (Matrix.of (A w))⁻¹ i j) z v =
      -∑ k : Fin 4, ∑ l : Fin 4, (Matrix.of (A z))⁻¹ i k * fderiv ℝ (fun w => A w k l) z v *
        (Matrix.of (A z))⁻¹ l j := by
  have hr : ∀ k l, DifferentiableAt ℝ (fun w => (Matrix.of (A w))⁻¹ k l) z :=
    fun k l => differentiableAt_inv_entry A z hA hu k l
  have hdet := (hasFDerivAt_det_comp A z hA hu).continuousAt
  have hev : ∀ᶠ w in nhds z, (Matrix.of (A w)).det ≠ 0 :=
    hdet.eventually_ne hu.ne_zero
  have hid : ∀ a b : Fin 4, (fun w => ∑ k : Fin 4, A w a k * (Matrix.of (A w))⁻¹ k b) =ᶠ[nhds z]
      fun _ => (if a = b then (1 : ℝ) else 0) := by
    intro a b
    filter_upwards [hev] with w hw
    have := Matrix.mul_nonsing_inv (Matrix.of (A w)) (isUnit_iff_ne_zero.2 hw)
    have h2 := congrFun (congrFun this a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using h2
  -- derivative of the identity
  have hder : ∀ a b : Fin 4, ∑ k : Fin 4, (fderiv ℝ (fun w => A w a k) z v * (Matrix.of (A z))⁻¹ k b +
      A z a k * fderiv ℝ (fun w => (Matrix.of (A w))⁻¹ k b) z v) = 0 := by
    intro a b
    have h1 : HasFDerivAt (fun w => ∑ k : Fin 4, A w a k * (Matrix.of (A w))⁻¹ k b)
        (∑ k : Fin 4, (A z a k • fderiv ℝ (fun w => (Matrix.of (A w))⁻¹ k b) z +
          (Matrix.of (A z))⁻¹ k b • fderiv ℝ (fun w => A w a k) z)) z := by
      apply HasFDerivAt.fun_sum
      intro k _
      exact (hA a k).hasFDerivAt.mul (hr k b).hasFDerivAt
    have h2 : fderiv ℝ (fun w => ∑ k : Fin 4, A w a k * (Matrix.of (A w))⁻¹ k b) z = 0 := by
      rw [(hid a b).fderiv_eq]; simp
    have h3 := h1.fderiv
    rw [h3] at h2
    have h4 := congrArg (fun L : E →L[ℝ] ℝ => L v) h2
    simp only [sum_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, ContinuousLinearMap.zero_apply] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- matrix form
  set Q : Matrix (Fin 4) (Fin 4) ℝ := (Matrix.of (A z))⁻¹ with hQ
  set A0 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (A z) with hA0
  let dA : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k l => fderiv ℝ (fun w => A w k l) z v
  let dR : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun k b => fderiv ℝ (fun w => (Matrix.of (A w))⁻¹ k b) z v
  have hmat : A0 * dR = -(dA * Q) := by
    ext a b
    have := hder a b
    simp only [Finset.sum_add_distrib] at this
    simp only [Matrix.mul_apply, Matrix.neg_apply, A0, dR, dA, Q, Matrix.of_apply]
    linarith
  have hQA : Q * A0 = 1 := Matrix.nonsing_inv_mul _ hu
  have : dR = -(Q * dA * Q) := by
    calc dR = (Q * A0) * dR := by rw [hQA, one_mul]
      _ = Q * (A0 * dR) := by rw [Matrix.mul_assoc]
      _ = _ := by rw [hmat]; simp [Matrix.mul_assoc]
  have h5 := congrFun (congrFun this i) j
  simp only [dR, Matrix.of_apply, Matrix.neg_apply, Matrix.mul_apply, dA, Q] at h5
  rw [h5]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]


end CalcSec

/-- The coordinate Laplacian expressed through the values at the point: `Q = P⁻¹`, `d i a b = ∂_i P_ab`,
`h j = ∂_j f`, `H i j = ∂_i ∂_j f`. -/
noncomputable def lapExpr (q : Fin 4 → Fin 4 → ℝ) (d : Fin 4 → Fin 4 → Fin 4 → ℝ) (h : Fin 4 → ℝ)
    (H : Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, ((1 / 2) * (∑ k : Fin 4, ∑ l : Fin 4, q k l * d i l k) * (∑ j : Fin 4, q i j * h j) -
    ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4, q i k * d i k l * q l m * h m + ∑ j : Fin 4, q i j * H i j)

theorem coordLap_formula (P : C2 → Fin 4 → Fin 4 → ℝ) (f : C2 → ℝ) (z : C2)
    (hP : ∀ a b, DifferentiableAt ℝ (fun w => P w a b) z) (hdet : 0 < (Matrix.of (P z)).det)
    (hh : ∀ j, DifferentiableAt ℝ (fun w => fderiv ℝ f w (basis j)) z) :
    coordLap P f z = lapExpr (fun a b => (Matrix.of (P z))⁻¹ a b)
      (fun i a b => fderiv ℝ (fun w => P w a b) z (basis i)) (fun j => fderiv ℝ f z (basis j))
      (fun i j => fderiv ℝ (fun w => fderiv ℝ f w (basis j)) z (basis i)) := by
  have hu : IsUnit (Matrix.of (P z)).det := isUnit_iff_ne_zero.2 hdet.ne'
  set S := Real.sqrt (Matrix.of (P z)).det with hSdef
  have hS : 0 < S := Real.sqrt_pos.2 hdet
  have hSS : S * S = (Matrix.of (P z)).det := Real.mul_self_sqrt hdet.le
  have hdetd := hasFDerivAt_det_comp P z hP hu
  have hsq := hdetd.sqrt hdet.ne'
  have hW : ∀ i : Fin 4, fderiv ℝ (fun w => Real.sqrt (Matrix.of (P w)).det *
      ∑ j : Fin 4, (Matrix.of (P w))⁻¹ i j * fderiv ℝ f w (basis j)) z (basis i) =
      (1 / (2 * S)) * ((Matrix.of (P z)).det * ∑ k : Fin 4, ∑ l : Fin 4, (Matrix.of (P z))⁻¹ k l *
        fderiv ℝ (fun w => P w l k) z (basis i)) * (∑ j : Fin 4, (Matrix.of (P z))⁻¹ i j * fderiv ℝ f z (basis j)) +
      S * ∑ j : Fin 4, ((Matrix.of (P z))⁻¹ i j * fderiv ℝ (fun w => fderiv ℝ f w (basis j)) z (basis i) +
        fderiv ℝ f z (basis j) * (-∑ k : Fin 4, ∑ l : Fin 4, (Matrix.of (P z))⁻¹ i k *
        fderiv ℝ (fun w => P w k l) z (basis i) * (Matrix.of (P z))⁻¹ l j)) := by
    intro i
    have hs := hsq
    have hsum : HasFDerivAt (fun w => ∑ j : Fin 4, (Matrix.of (P w))⁻¹ i j * fderiv ℝ f w (basis j))
        (∑ j : Fin 4, ((Matrix.of (P z))⁻¹ i j • fderiv ℝ (fun w => fderiv ℝ f w (basis j)) z +
          fderiv ℝ f z (basis j) • fderiv ℝ (fun w => (Matrix.of (P w))⁻¹ i j) z)) z := by
      apply HasFDerivAt.fun_sum
      intro j _
      exact (differentiableAt_inv_entry P z hP hu i j).hasFDerivAt.mul (hh j).hasFDerivAt
    have hprod : HasFDerivAt (fun w => Real.sqrt (Matrix.of (P w)).det *
        ∑ j : Fin 4, (Matrix.of (P w))⁻¹ i j * fderiv ℝ f w (basis j)) _ z := hs.mul hsum
    rw [hprod.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, sum_apply,
      smul_eq_mul]
    simp_rw [fderiv_inv_entry P z hP hu i _ (basis i)]
    rw [← hSdef]
    ring
  unfold coordLap lapExpr
  rw [Finset.sum_congr rfl fun i _ => hW i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hr : ∀ (X : Fin 4 → Fin 4 → ℝ) (Y : Fin 4 → Fin 4 → ℝ) (h : Fin 4 → ℝ),
      ∑ j : Fin 4, h j * ∑ k : Fin 4, ∑ l : Fin 4, X k l * Y l j =
        ∑ k : Fin 4, ∑ l : Fin 4, ∑ m : Fin 4, X k l * Y l m * h m := by
    intro X Y h
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by ring
  have hr' := hr (fun k l => (Matrix.of (P z))⁻¹ i k * fderiv ℝ (fun w => P w k l) z (basis i))
    (fun l m => (Matrix.of (P z))⁻¹ l m) (fun j => fderiv ℝ f z (basis j))
  simp only [mul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hr' ⊢
  rw [hr', ← hSdef]
  have hdS : (Matrix.of (P z)).det = S * S := hSS.symm
  rw [hdS]
  field_simp
  ring

end EinsteinSmallDiameter.Construction.AHEndAux
