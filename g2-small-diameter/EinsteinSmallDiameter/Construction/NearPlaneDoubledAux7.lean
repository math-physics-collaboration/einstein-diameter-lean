import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux4
import EinsteinSmallDiameter.Construction.NearPlaneDoubledAux6

open scoped ContDiff Manifold
open Topology
open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction AHEndModel ComplexConjugate

/-!
# Helpers for `nu_localDiffeo`: infinitesimal injectivity of the near-plane charts

`npd7_ker`: for `z ≠ 0` the kernel of `d Xt(z)` meets the kernel of `θ_model(z)` in `0` (the four linear forms are
orthogonal of equal norm `|z|²`); `npd7_dC_inj`: the differential of the product chart `npd6C` is injective (smooth left
inverse `npd7Linv`).
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

/-- directional derivative of `xh j` along a line -/
theorem npd7_fderiv_xh (j : Fin 3) (z w : C2) :
    fderiv ℝ (fun z : C2 => xh z j) z w =
      (![2 * (w.1 * conj z.2 + z.1 * conj w.2).re, -2 * (w.1 * conj z.2 + z.1 * conj w.2).im,
        2 * (conj z.1 * w.1).re - 2 * (conj z.2 * w.2).re] : Fin 3 → ℝ) j := by
  have hd : DifferentiableAt ℝ (fun z : C2 => xh z j) z := (npd_xh_diff j) z
  have h := hd.lineDeriv_eq_fderiv (v := w)
  rw [← h]
  unfold lineDeriv
  have key : (fun t : ℝ => xh (z + t • w) j) = fun t : ℝ =>
      xh z j + t * (![2 * (w.1 * conj z.2 + z.1 * conj w.2).re, -2 * (w.1 * conj z.2 + z.1 * conj w.2).im,
        2 * (conj z.1 * w.1).re - 2 * (conj z.2 * w.2).re] : Fin 3 → ℝ) j + t ^ 2 * xh w j := by
    funext t
    fin_cases j <;>
    simp [xh, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring
  rw [key]
  have hp : ∀ a b c : ℝ, deriv (fun t : ℝ => a + t * b + t ^ 2 * c) 0 = b := by
    intro a b c
    have : HasDerivAt (fun t : ℝ => a + t * b + t ^ 2 * c) b 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t * b) b 0 := by simpa using (hasDerivAt_id (0:ℝ)).mul_const b
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * c) 0 0 := by
        simpa using ((hasDerivAt_pow 2 (0:ℝ)).mul_const c)
      have := (h1.const_add a).add h2
      rw [add_zero] at this
      exact this
    exact this.deriv
  exact hp _ _ _

theorem npd7_fderiv_Xt_apply (z w : C2) (i : Fin 3) :
    fderiv ℝ Xt z w i = fderiv ℝ (fun z : C2 => Xt z i) z w := by
  have h := ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt (x := Xt z)).comp z
    (npd_Xt_diff z).hasFDerivAt
  have h' := h.fderiv
  have := congrArg (fun L => L w) h'
  exact this.symm

theorem npd7_ker (z w : C2) (hz : 0 < sqNorm z) (h1 : fderiv ℝ Xt z w = 0) (h2 : theta z w = 0) : w = 0 := by
  have e0 := npd7_fderiv_Xt_apply z w 0
  have e1 := npd7_fderiv_Xt_apply z w 1
  have e2 := npd7_fderiv_Xt_apply z w 2
  rw [h1] at e0 e1 e2
  have f0 : fderiv ℝ (fun z : C2 => Xt z 0) z w = fderiv ℝ (fun z : C2 => xh z 1) z w := rfl
  have f1 : fderiv ℝ (fun z : C2 => Xt z 1) z w = - fderiv ℝ (fun z : C2 => xh z 2) z w := by
    have : (fun z : C2 => Xt z 1) = fun z => -(xh z 2) := rfl
    rw [this, fderiv_fun_neg]; rfl
  have f2 : fderiv ℝ (fun z : C2 => Xt z 2) z w = fderiv ℝ (fun z : C2 => xh z 0) z w := rfl
  rw [f0, npd7_fderiv_xh] at e0
  rw [f1, npd7_fderiv_xh] at e1
  rw [f2, npd7_fderiv_xh] at e2
  simp only [Pi.zero_apply, PiLp.zero_apply] at e0 e1 e2
  unfold theta at h2
  have hN : sqNorm z ≠ 0 := hz.ne'
  have h2' : (conj z.1 * w.1 + conj z.2 * w.2).im = 0 := by
    have := h2
    field_simp at this
    linarith
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e0 e1 e2
  obtain ⟨z1, z2⟩ := z
  obtain ⟨w1, w2⟩ := w
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im] at e0 e1 e2 h2'
  have hNp : 0 < z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2 := by
    have := hz
    simp only [sqNorm, Complex.normSq_apply] at this
    nlinarith
  have ha : (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) * w1.re = 0 := by
    linear_combination z1.re * (1/2) * e1 + z2.re * (-1/2) * e2 - z2.im * (1/2) * e0 - z1.im * h2'
  have hb : (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) * w1.im = 0 := by
    linear_combination z1.im * (1/2) * e1 + z2.im * (-1/2) * e2 + z2.re * (1/2) * e0 + z1.re * h2'
  have hc : (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) * w2.re = 0 := by
    linear_combination - z2.re * (1/2) * e1 + z1.re * (-1/2) * e2 + z1.im * (1/2) * e0 - z2.im * h2'
  have hd : (z1.re ^ 2 + z1.im ^ 2 + z2.re ^ 2 + z2.im ^ 2) * w2.im = 0 := by
    linear_combination - z2.im * (1/2) * e1 + z1.im * (-1/2) * e2 - z1.re * (1/2) * e0 + z2.re * h2'
  have ha' := (mul_eq_zero.1 ha).resolve_left hNp.ne'
  have hb' := (mul_eq_zero.1 hb).resolve_left hNp.ne'
  have hc' := (mul_eq_zero.1 hc).resolve_left hNp.ne'
  have hd' := (mul_eq_zero.1 hd).resolve_left hNp.ne'
  refine Prod.ext (Complex.ext ha' hb') (Complex.ext hc' hd')

/-- a smooth left inverse of the chart `npd6C` -/
noncomputable def npd7Linv (P : Params) (Fm : Fam) (z : E6) : E3 × E3 :=
  (WithLp.toLp 2 ![((Phi Fm)⁻¹ (toE6.symm z)).y1, ((Phi Fm)⁻¹ (toE6.symm z)).y2, ((Phi Fm)⁻¹ (toE6.symm z)).y3],
   WithLp.toLp 2 (XplF P Fm (toE6.symm z)))

theorem npd7_Linv_C (P : Params) (Fm : Fam) (p : E3 × E3) : npd7Linv P Fm (npd6C P Fm p) = p := by
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  unfold npd7Linv
  refine Prod.ext ?_ ?_
  · ext i
    have hh : ∀ y, (Phi Fm)⁻¹ (Phi Fm y) = y := fun y => by simp
    simp only [npd6C, Equiv.symm_apply_apply, chartF, hh, prodChart]
    fin_cases i <;> rfl
  · ext i
    simp only [Equiv.symm_apply_apply]
    exact npd6_XplF_chartF P Fm p.1 p.2 i

theorem npd7_contDiff_Linv (P : Params) (Fm : Fam) : ContDiff ℝ ∞ (npd7Linv P Fm) := by
  have hX := npd6_contDiff_Xf P Fm
  have hc : ∀ (k : Fin 6), ContDiff ℝ ∞ (fun z : E6 => z k) := fun k =>
    (EuclideanSpace.proj k : E6 →L[ℝ] ℝ).contDiff
  have e1 : ∀ z : E6, (toE6.symm z).y1 = z 0 := fun _ => rfl
  have e2 : ∀ z : E6, (toE6.symm z).y2 = z 1 := fun _ => rfl
  have e3 : ∀ z : E6, (toE6.symm z).y3 = z 2 := fun _ => rfl
  have e4 : ∀ z : E6, (toE6.symm z).y4 = z 3 := fun _ => rfl
  have e5 : ∀ z : E6, (toE6.symm z).y5 = z 4 := fun _ => rfl
  have e6 : ∀ z : E6, (toE6.symm z).y6 = z 5 := fun _ => rfl
  unfold npd7Linv
  refine ContDiff.prodMk ?_ ?_
  · rw [contDiff_piLp]
    intro i
    cases Fm <;> fin_cases i <;>
      simp [Phi_inv_F0, Phi_inv_F1, Phi_inv_F2, Phi_inv_F3, Phi1inv, Phi2inv, Phi3inv, e1, e2, e3, e4, e5, e6] <;>
      fun_prop
  · rw [contDiff_piLp]
    intro i
    exact (contDiff_pi.1 hX) i

theorem npd7_dC_inj (P : Params) (Fm : Fam) (p u : E3 × E3) (h : fderiv ℝ (npd6C P Fm) p u = 0) : u = 0 := by
  have hC : DifferentiableAt ℝ (npd6C P Fm) p := ((npd6_contDiff_chartE6 P Fm).differentiable (by simp)) p
  have hL : DifferentiableAt ℝ (npd7Linv P Fm) (npd6C P Fm p) :=
    ((npd7_contDiff_Linv P Fm).differentiable (by simp)) _
  have hcomp : (npd7Linv P Fm) ∘ (npd6C P Fm) = id := funext (npd7_Linv_C P Fm)
  have h1 := fderiv_comp p hL hC
  rw [hcomp, fderiv_id] at h1
  have := congrArg (fun L => L u) h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h, map_zero] at this
  exact this

end EinsteinSmallDiameter.Construction.PrequantumCert
