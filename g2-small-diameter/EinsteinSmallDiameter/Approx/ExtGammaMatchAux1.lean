import EinsteinSmallDiameter.Approx.ExtGammaDefs
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel

open scoped ContDiff Manifold ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
namespace ExtGammaMatch
open Construction Nil AHEndModel EndDefs AHEndAux

/-! coordinates of `ℂ²` as folded functions -/
def c1 (y : C2) : ℝ := y.1.re
def c2 (y : C2) : ℝ := y.1.im
def c3 (y : C2) : ℝ := y.2.re
def c4 (y : C2) : ℝ := y.2.im

@[fun_prop] theorem hd_c1 : Differentiable ℝ c1 := by unfold c1; fun_prop
@[fun_prop] theorem hd_c2 : Differentiable ℝ c2 := by unfold c2; fun_prop
@[fun_prop] theorem hd_c3 : Differentiable ℝ c3 := by unfold c3; fun_prop
@[fun_prop] theorem hd_c4 : Differentiable ℝ c4 := by unfold c4; fun_prop

theorem fd_c1 (z u : C2) : fderiv ℝ c1 z u = u.1.re := by
  have := ((Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := z))
  exact congrArg (fun L => L u) this.fderiv
theorem fd_c2 (z u : C2) : fderiv ℝ c2 z u = u.1.im := by
  have := ((Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := z))
  exact congrArg (fun L => L u) this.fderiv
theorem fd_c3 (z u : C2) : fderiv ℝ c3 z u = u.2.re := by
  have := ((Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := z))
  exact congrArg (fun L => L u) this.fderiv
theorem fd_c4 (z u : C2) : fderiv ℝ c4 z u = u.2.im := by
  have := ((Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := z))
  exact congrArg (fun L => L u) this.fderiv

theorem sq_c (y : C2) : sqNorm y = c1 y ^ 2 + c2 y ^ 2 + c3 y ^ 2 + c4 y ^ 2 := AHEndAux.sqNorm_eq y

theorem xh0_c (y : C2) : xh y 0 = 2 * (c1 y * c3 y + c2 y * c4 y) := by
  simp [xh, c1, c2, c3, c4, Complex.mul_re]
theorem xh1_c (y : C2) : xh y 1 = 2 * (c1 y * c4 y - c2 y * c3 y) := by
  simp [xh, c1, c2, c3, c4, Complex.mul_im]; ring
theorem xh2_c (y : C2) : xh y 2 = c1 y ^ 2 + c2 y ^ 2 - c3 y ^ 2 - c4 y ^ 2 := by
  simp [xh, c1, c2, c3, c4, Complex.normSq_apply]; ring

theorem theta_c (y v : C2) : theta y v = 4 * (c1 y * v.1.im - c2 y * v.1.re + c3 y * v.2.im - c4 y * v.2.re) / sqNorm y := by
  simp [theta, c1, c2, c3, c4, Complex.mul_im]; ring

theorem dx0_c (y v : C2) : dx 0 y v = 2 * (c3 y * v.1.re + c4 y * v.1.im + c1 y * v.2.re + c2 y * v.2.im) := by
  rw [dx_zero]; simp [c1, c2, c3, c4]; ring
theorem dx1_c (y v : C2) : dx 1 y v = -2 * (c3 y * v.1.im - c4 y * v.1.re + c2 y * v.2.re - c1 y * v.2.im) := by
  rw [dx_one]; simp [c1, c2, c3, c4]; ring
theorem dx2_c (y v : C2) : dx 2 y v = 2 * (c1 y * v.1.re + c2 y * v.1.im - c3 y * v.2.re - c4 y * v.2.im) := by
  rw [dx_two]; simp [c1, c2, c3, c4]

/-- `d|z|²(u)`. -/
def drr (z u : C2) : ℝ := 2 * (c1 z * u.1.re + c2 z * u.1.im + c3 z * u.2.re + c4 z * u.2.im)

@[fun_prop] theorem hd_sq : Differentiable ℝ (fun y : C2 => sqNorm y) := by
  have : (fun y : C2 => sqNorm y) = fun y => c1 y ^ 2 + c2 y ^ 2 + c3 y ^ 2 + c4 y ^ 2 := funext sq_c
  rw [this]; fun_prop

theorem fd_sq (z u : C2) : fderiv ℝ (fun y : C2 => sqNorm y) z u = drr z u := by
  have : (fun y : C2 => sqNorm y) = fun y => c1 y ^ 2 + c2 y ^ 2 + c3 y ^ 2 + c4 y ^ 2 := funext sq_c
  rw [this]
  simp (disch := fun_prop) [fderiv_fun_add, fderiv_fun_pow, fd_c1, fd_c2, fd_c3, fd_c4, drr]
  ring

@[fun_prop] theorem hd_xh (m : Fin 3) : Differentiable ℝ (fun y : C2 => xh y m) := by
  fin_cases m
  · simp only [Fin.zero_eta, Fin.isValue]; simp only [xh0_c]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue]; simp only [xh1_c]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue]; simp only [xh2_c]; fun_prop

theorem fd_xh (m : Fin 3) (z u : C2) : fderiv ℝ (fun y : C2 => xh y m) z u = dx m z u := rfl

@[fun_prop] theorem hd_dx (i : Fin 3) (v : C2) : Differentiable ℝ (fun y : C2 => dx i y v) := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; simp only [dx0_c]; fun_prop
  · simp only [Fin.mk_one, Fin.isValue]; simp only [dx1_c]; fun_prop
  · simp only [Fin.reduceFinMk, Fin.isValue]; simp only [dx2_c]; fun_prop

theorem fd_dx (i : Fin 3) (v z u : C2) : fderiv ℝ (fun y : C2 => dx i y v) z u = dx i u v := by
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue]; simp only [dx0_c]
    simp (disch := fun_prop) [fderiv_fun_add, fderiv_const_mul, fderiv_fun_mul, fd_c1, fd_c2, fd_c3, fd_c4]
    simp only [c1, c2, c3, c4]; ring
  · simp only [Fin.mk_one, Fin.isValue]; simp only [dx1_c]
    simp (disch := fun_prop) [fderiv_fun_add, fderiv_const_mul, fderiv_fun_mul, fderiv_fun_sub, fd_c1, fd_c2, fd_c3, fd_c4]
    simp only [c1, c2, c3, c4]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue]; simp only [dx2_c]
    simp (disch := fun_prop) [fderiv_fun_add, fderiv_const_mul, fderiv_fun_mul, fderiv_fun_sub, fd_c1, fd_c2, fd_c3, fd_c4]
    simp only [c1, c2, c3, c4]; ring

/-- derivative of an inverse -/
theorem fd_inv_of (f : C2 → ℝ) (z u : C2) (hf : DifferentiableAt ℝ f z) (hz : f z ≠ 0) :
    fderiv ℝ (fun y => (f y)⁻¹) z u = -(fderiv ℝ f z u) / (f z) ^ 2 := by
  have h := (hasDerivAt_inv hz).hasFDerivAt.comp z hf.hasFDerivAt
  have := congrArg (fun L => L u) h.fderiv
  simp at this
  have e : (fun y => (f y)⁻¹) = (fun y : ℝ => y⁻¹) ∘ f := rfl
  rw [e, this]; field_simp

theorem Vfun_c (y : C2) : Vfun y = 1 - 2 * (sqNorm y)⁻¹ := by
  unfold Vfun; ring

/-- `N(y, v)` with `θ(y)(v) = 4 N(y,v)/|y|²`. -/
def Nth (y v : C2) : ℝ := c1 y * v.1.im - c2 y * v.1.re + c3 y * v.2.im - c4 y * v.2.re

theorem theta_N (y v : C2) : theta y v = 4 * Nth y v * (sqNorm y)⁻¹ := by
  rw [theta_c, Nth]; ring

@[fun_prop] theorem hd_th (v z : C2) (hz : sqNorm z ≠ 0) : DifferentiableAt ℝ (fun y : C2 => theta y v) z := by
  have : (fun y : C2 => theta y v) = fun y => 4 * Nth y v * (sqNorm y)⁻¹ := funext fun y => theta_N y v
  rw [this]; unfold Nth; fun_prop (disch := assumption)

theorem fd_th (v z u : C2) (hz : sqNorm z ≠ 0) : fderiv ℝ (fun y : C2 => theta y v) z u =
    4 * Nth u v * (sqNorm z)⁻¹ + 4 * Nth z v * (-drr z u / sqNorm z ^ 2) := by
  have : (fun y : C2 => theta y v) = fun y => 4 * Nth y v * (sqNorm y)⁻¹ := funext fun y => theta_N y v
  rw [this]
  have hN : DifferentiableAt ℝ (fun y => Nth y v) z := by unfold Nth; fun_prop
  have hs : DifferentiableAt ℝ (fun y : C2 => sqNorm y) z := hd_sq z
  have hi : DifferentiableAt ℝ (fun y : C2 => (sqNorm y)⁻¹) z := hs.inv hz
  have hfN : ∀ u, fderiv ℝ (fun y => Nth y v) z u = Nth u v - (c1 u * 0 + 0) := by
    intro u
    unfold Nth
    simp (disch := fun_prop) [fderiv_fun_add, fderiv_fun_sub, fderiv_const_mul, fderiv_fun_mul, fd_c1, fd_c2, fd_c3, fd_c4]
    simp only [c1, c2, c3, c4]; ring
  rw [fderiv_fun_mul (hN.const_mul 4) hi, fderiv_const_mul hN]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hfN, fd_inv_of _ z u hs hz, fd_sq,
    nsmul_eq_mul]
  push_cast
  ring

@[fun_prop] theorem hd_V (z : C2) (hz : sqNorm z ≠ 0) : DifferentiableAt ℝ (fun y : C2 => Vfun y) z := by
  have : (fun y : C2 => Vfun y) = fun y => 1 - 2 * (sqNorm y)⁻¹ := funext Vfun_c
  rw [this]; fun_prop (disch := assumption)

theorem fd_V (z u : C2) (hz : sqNorm z ≠ 0) : fderiv ℝ (fun y : C2 => Vfun y) z u = 2 * drr z u / sqNorm z ^ 2 := by
  have : (fun y : C2 => Vfun y) = fun y => 1 - 2 * (sqNorm y)⁻¹ := funext Vfun_c
  rw [this]
  have hs : DifferentiableAt ℝ (fun y : C2 => sqNorm y) z := hd_sq z
  have hi : DifferentiableAt ℝ (fun y : C2 => (sqNorm y)⁻¹) z := hs.inv hz
  rw [fderiv_fun_sub (differentiableAt_const _) (hi.const_mul 2), fderiv_const_mul hi]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, fd_inv_of _ z u hs hz, fd_sq,
    nsmul_eq_mul, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply]
  push_cast
  field_simp
  ring

/-! ### the coefficient data and the one-forms `ξ_k^♭`, `ι_{ξ_k}W_j` as covector fields on `ℂ²` -/

/-- `v ↦ a Re v₁ + b Im v₁ + c Re v₂ + d Im v₂`. -/
noncomputable def lin4 (a b c d : ℝ) : C2 →L[ℝ] ℝ :=
  a • (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) + b • (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) +
    c • (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) + d • (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem lin4_apply (a b c d : ℝ) (v : C2) : lin4 a b c d v = a * v.1.re + b * v.1.im + c * v.2.re + d * v.2.im := by
  simp [lin4]

theorem differentiableAt_lin4 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X} {a b c d : X → ℝ}
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) (hc : DifferentiableAt ℝ c x)
    (hd : DifferentiableAt ℝ d x) :
    DifferentiableAt ℝ (fun x => lin4 (a x) (b x) (c x) (d x)) x := by
  unfold lin4
  exact (((ha.smul (differentiableAt_const _)).add (hb.smul (differentiableAt_const _))).add
    (hc.smul (differentiableAt_const _))).add (hd.smul (differentiableAt_const _))

/-- the covector `θ(z)` (explicit). -/
noncomputable def thL (z : C2) : C2 →L[ℝ] ℝ :=
  lin4 (-4 * z.1.im / sqNorm z) (4 * z.1.re / sqNorm z) (-4 * z.2.im / sqNorm z) (4 * z.2.re / sqNorm z)

/-- the covectors `dx_j(z)` (explicit). -/
noncomputable def dxL : Fin 3 → C2 → (C2 →L[ℝ] ℝ)
  | 0, p => lin4 (2 * p.2.re) (2 * p.2.im) (2 * p.1.re) (2 * p.1.im)
  | 1, p => lin4 (2 * p.2.im) (-2 * p.2.re) (-2 * p.1.im) (2 * p.1.re)
  | 2, p => lin4 (2 * p.1.re) (2 * p.1.im) (-2 * p.2.re) (-2 * p.2.im)

theorem thL_apply (z v : C2) : thL z v = theta z v := by
  unfold thL theta
  rw [lin4_apply]
  simp [Complex.mul_im]
  ring

theorem dxL_apply (j : Fin 3) (z v : C2) : dxL j z v = dx j z v := by
  fin_cases j
  · simp [dxL, lin4_apply, dx_zero]; ring
  · simp [dxL, lin4_apply, dx_one]; ring
  · simp [dxL, lin4_apply, dx_two]; ring

@[fun_prop] theorem hd_dxL (i : Fin 3) : Differentiable ℝ (dxL i) := by
  intro z
  fin_cases i
  · exact differentiableAt_lin4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact differentiableAt_lin4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  · exact differentiableAt_lin4 (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

@[fun_prop] theorem hd_thL (z : C2) (hz : sqNorm z ≠ 0) : DifferentiableAt ℝ thL z := by
  unfold thL
  exact differentiableAt_lin4 (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption))
    (by fun_prop (disch := assumption)) (by fun_prop (disch := assumption))

/-- `dx_i(ξ_k) = R_{ki}(x)`, `R_k = x × e_k` (constants). -/
def Rm : Fin 3 → Fin 3 → Fin 3 → ℝ :=
  ![![![0,0,0],![0,0,1],![0,-1,0]], ![![0,0,-1],![0,0,0],![1,0,0]], ![![0,1,0],![-1,0,0],![0,0,0]]]

noncomputable def Rf (k i : Fin 3) (y : C2) : ℝ := ∑ m, Rm k i m * xh y m

@[fun_prop] theorem hd_Rf (k i : Fin 3) : Differentiable ℝ (Rf k i) := by
  unfold Rf; fun_prop

theorem XR (k i : Fin 3) (z : C2) : dx i z (CoreCorrectionAux.Xz k z) = Rf k i z := by
  fin_cases k <;> fin_cases i <;>
  · simp [CoreCorrectionAux.Xz, Rf, Rm, Fin.sum_univ_three, xh0_c, xh1_c, xh2_c, dx0_c, dx1_c, dx2_c, c1, c2, c3, c4,
      Complex.mul_re, Complex.mul_im]
    try ring

theorem TX (k : Fin 3) (z : C2) : theta z (CoreCorrectionAux.Xz k z) = 2 * xh z k * (sqNorm z)⁻¹ := by
  fin_cases k <;>
  · simp [CoreCorrectionAux.Xz, theta_c, xh0_c, xh1_c, xh2_c, c1, c2, c3, c4, Complex.mul_re, Complex.mul_im]
    try ring

noncomputable def kap (k : Fin 3) (y : C2) : ℝ := 2 * xh y k * (sqNorm y - 2)⁻¹
noncomputable def tau (k : Fin 3) (y : C2) : ℝ := 2 * xh y k * (sqNorm y)⁻¹

/-- `ξ_k^♭ = V ∑ R_{ki} dx_i + 2x_k/(|x|−2) θ` as a covector field on `ℂ²`. -/
noncomputable def xiL (k : Fin 3) (y : C2) : C2 →L[ℝ] ℝ :=
  Vfun y • (∑ i : Fin 3, Rf k i y • dxL i y) + kap k y • thL y

/-- `ι_{ξ_a}W_b` as a covector field on `ℂ²`. -/
noncomputable def iwL (a b : Fin 3) (y : C2) : C2 →L[ℝ] ℝ :=
  tau a y • dxL b y - Rf a b y • thL y - Vfun y • (Rf a (b + 1) y • dxL (b + 2) y - Rf a (b + 2) y • dxL (b + 1) y)

theorem xiL_apply (k : Fin 3) (y v : C2) :
    xiL k y v = Vfun y * (∑ i : Fin 3, Rf k i y * dx i y v) + kap k y * theta y v := by
  simp [xiL, dxL_apply, thL_apply, Finset.mul_sum]

theorem iwL_apply (a b : Fin 3) (y v : C2) :
    iwL a b y v = tau a y * dx b y v - Rf a b y * theta y v -
      Vfun y * (Rf a (b + 1) y * dx (b + 2) y v - Rf a (b + 2) y * dx (b + 1) y v) := by
  simp [iwL, dxL_apply, thL_apply]

theorem WTN_X (a b : Fin 3) (z v : C2) :
    WTN b z (CoreCorrectionAux.Xz a z) v = tau a z * dx b z v - Rf a b z * theta z v -
      Vfun z * (Rf a (b + 1) z * dx (b + 2) z v - Rf a (b + 2) z * dx (b + 1) z v) := by
  simp only [WTN, TX, XR, tau]
  ring

@[fun_prop] theorem hd_xiL (k : Fin 3) (z : C2) (hz : 2 < sqNorm z) : DifferentiableAt ℝ (xiL k) z := by
  have h0 : sqNorm z ≠ 0 := by linarith
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  unfold xiL kap
  fun_prop (disch := assumption)

@[fun_prop] theorem hd_iwL (a b : Fin 3) (z : C2) (hz : 2 < sqNorm z) : DifferentiableAt ℝ (iwL a b) z := by
  have h0 : sqNorm z ≠ 0 := by linarith
  unfold iwL tau
  fun_prop (disch := assumption)

/-! ### bridge to the definitions of `ExtGammaDefs` (forms on `W`) -/

theorem sndForm_apply (f : C2 →L[ℝ] ℝ) (p : W) : sndForm f ![p] = f p.2 := by
  simp [sndForm]

theorem w2_apply (a b : EndForm 1) (p q : W) : w2 a b ![p, q] = a ![p] * b ![q] - a ![q] * b ![p] := by
  simp [w2]

theorem ext1 (f g : EndForm 1) (h : ∀ p : W, f ![p] = g ![p]) : f = g := by
  ext v
  have : v = ![v 0] := by funext i; fin_cases i; rfl
  rw [this]; exact h _

theorem endXiFlat_eq (j : Fin 3) (z : C2) (hz : 2 < sqNorm z) : endXiFlat j z = sndForm (xiL j z) := by
  have h0 : sqNorm z ≠ 0 := by linarith
  have h2 : sqNorm z - 2 ≠ 0 := by linarith
  unfold endXiFlat
  refine congrArg sndForm ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    smul_eq_mul, endV, thetaCLM_apply, xiL_apply, XR, TX, kap]
  have hV : Vfun z ≠ 0 := by
    rw [Vfun_c]
    intro h
    field_simp at h
    linarith
  rw [Vfun_c] at hV ⊢
  field_simp

theorem endWTN_apply (j : Fin 3) (z : C2) (p q : W) : endWTN j z ![p, q] = WTN j z p.2 q.2 := by
  simp only [endWTN, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply, w2_apply, sndForm_apply,
    endTheta, thetaCLM_apply, smul_eq_mul, WTN, endV]

theorem endIW_eq (a b : Fin 3) (z : C2) : endIW a b z = sndForm (iwL a b z) := by
  apply ext1
  intro p
  unfold endIW
  simp only [ContinuousAlternatingMap.curryLeft_apply_apply]
  rw [endWTN_apply, sndForm_apply, iwL_apply]
  exact WTN_X a b z p.2

end ExtGammaMatch
end Approx
end EinsteinSmallDiameter
