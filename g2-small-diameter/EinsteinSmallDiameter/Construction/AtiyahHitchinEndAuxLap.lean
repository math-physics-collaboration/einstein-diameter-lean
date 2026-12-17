import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxJac

/-!
# Coordinate Laplacian and its exact value on the Taub-NUT model (helper file for `barrier_of_end`)

`coordLap g f = (sqrt det g)^-1 sum_i d_i (sqrt det g sum_j g^{ij} d_j f)` for a metric given by coefficient
functions in the real basis of `C^2`, and the model computation `coordLap g_TN t^(-b) = -V^-1 b(1-b) t^(-b-2)`
(`t >= 4`). Proof: `g_TN u = 4(t-2) u` for the radial field `u`, `det g_TN = 1024 (t-2)^2` (from `AuxJac`), so
`sqrt det * g^{-1} d(t^-b) = -16 b t^(-b-1) u`, whose divergence is computed directly.
-/

open scoped ContDiff ComplexConjugate Matrix

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- The coordinate Laplacian `(√det g)⁻¹ ∑_i ∂_i (√det g ∑_j g^{ij} ∂_j f)` of a metric given by coefficient
functions in the real basis of `ℂ²`. -/
noncomputable def coordLap (P : C2 → Fin 4 → Fin 4 → ℝ) (f : C2 → ℝ) (z : C2) : ℝ :=
  (Real.sqrt (Matrix.of (P z)).det)⁻¹ * ∑ i : Fin 4,
    fderiv ℝ (fun w => Real.sqrt (Matrix.of (P w)).det *
      ∑ j : Fin 4, (Matrix.of (P w))⁻¹ i j * fderiv ℝ f w (basis j)) z (basis i)

/-- The model coefficients. -/
noncomputable def GTN (z : C2) : Fin 4 → Fin 4 → ℝ := fun a b => gTN z (basis a) (basis b)

noncomputable def ucoord (i : Fin 4) (w : C2) : ℝ := ![w.1.re, w.1.im, w.2.re, w.2.im] i

noncomputable def ucoordCLM (i : Fin 4) : C2 →L[ℝ] ℝ :=
  ![Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ),
    Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ), Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)] i

theorem ucoordCLM_apply (i : Fin 4) (w : C2) : ucoordCLM i w = ucoord i w := by
  fin_cases i <;> simp [ucoordCLM, ucoord]

theorem ucoordCLM_basis (i j : Fin 4) : ucoordCLM i (basis j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [ucoordCLM, basis]

theorem sqNorm_eq_sum (w : C2) : sqNorm w = ∑ i : Fin 4, ucoord i w ^ 2 := by
  simp [sqNorm_eq, Fin.sum_univ_four, ucoord]

theorem hasFDerivAt_sqNorm (p : C2) :
    HasFDerivAt sqNorm (∑ i : Fin 4, (2 * ucoord i p) • ucoordCLM i) p := by
  have : sqNorm = fun w => ∑ i : Fin 4, ucoordCLM i w ^ 2 := by
    funext w; rw [sqNorm_eq_sum]; simp [ucoordCLM_apply]
  rw [this]
  have hh : ∀ i : Fin 4, HasFDerivAt (fun w => ucoordCLM i w ^ 2) ((2 * ucoord i p) • ucoordCLM i) p := by
    intro i
    have h := (ucoordCLM i).hasFDerivAt (x := p)
    have h2 := h.mul h
    have e : (fun w => ucoordCLM i w ^ 2) = fun w => ucoordCLM i w * ucoordCLM i w := by
      funext w; ring
    rw [e]
    have e2 : (2 * ucoord i p) • ucoordCLM i = ucoordCLM i p • ucoordCLM i + ucoordCLM i p • ucoordCLM i := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [ucoordCLM_apply]; ring
    rw [e2]; exact h2
  have := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hh i)
  exact this

theorem fderiv_sqNorm_basis (p : C2) (j : Fin 4) : fderiv ℝ sqNorm p (basis j) = 2 * ucoord j p := by
  rw [(hasFDerivAt_sqNorm p).fderiv]
  simp [ucoordCLM_basis]

theorem hasFDerivAt_rpow_sqNorm (e : ℝ) (p : C2) (hp : 0 < sqNorm p) :
    HasFDerivAt (fun w => sqNorm w ^ e) ((e * sqNorm p ^ (e - 1)) • ∑ i : Fin 4, (2 * ucoord i p) • ucoordCLM i) p := by
  have h1 := Real.hasDerivAt_rpow_const (x := sqNorm p) (p := e) (Or.inl hp.ne')
  exact h1.comp_hasFDerivAt p (hasFDerivAt_sqNorm p)

theorem fderiv_rpow_basis (e : ℝ) (p : C2) (hp : 0 < sqNorm p) (j : Fin 4) :
    fderiv ℝ (fun w => sqNorm w ^ e) p (basis j) = (e * sqNorm p ^ (e - 1)) * (2 * ucoord j p) := by
  rw [(hasFDerivAt_rpow_sqNorm e p hp).fderiv]
  simp [ucoordCLM_basis]

/-- derivative in direction `basis i` of `w ↦ s(w) * u_i(w)` with `s = c * t^q`. -/
theorem fderiv_field_basis (c q : ℝ) (p : C2) (hp : 0 < sqNorm p) (i : Fin 4) :
    fderiv ℝ (fun w => c * sqNorm w ^ q * ucoord i w) p (basis i) =
      c * (q * sqNorm p ^ (q - 1) * (2 * ucoord i p) * ucoord i p + sqNorm p ^ q) := by
  have h1 := (hasFDerivAt_rpow_sqNorm q p hp).const_mul c
  have h2 := (ucoordCLM i).hasFDerivAt (x := p)
  have h3 := h1.mul h2
  have : (fun w => c * sqNorm w ^ q * ucoord i w) = fun w => (c * sqNorm w ^ q) * ucoordCLM i w := by
    funext w; rw [ucoordCLM_apply]
  rw [this]
  have h3' : HasFDerivAt (fun w => (c * sqNorm w ^ q) * ucoordCLM i w) _ p := h3
  rw [h3'.fderiv]
  simp [ucoordCLM_basis]
  simp only [ucoordCLM_apply]
  ring


theorem GTN_mulVec (z : C2) (ht : 2 < sqNorm z) (j : Fin 4) :
    ∑ k : Fin 4, GTN z j k * ucoord k z = 4 * (sqNorm z - 2) * ucoord j z := by
  have hs := sqNorm_eq z
  have h0 : 0 < sqNorm z := by linarith
  have hV : Vfun z = (sqNorm z - 2) / sqNorm z := by unfold Vfun; field_simp
  have hne : sqNorm z - 2 ≠ 0 := by linarith
  have hne0 : sqNorm z ≠ 0 := h0.ne'
  simp only [GTN, Fin.sum_univ_four]
  fin_cases j <;>
  simp [gTN, dx_zero, dx_one, dx_two, theta, basis, ucoord, Fin.sum_univ_three, hV] <;>
  (rw [hs] at *; field_simp; ring)


theorem GTN_det (z : C2) (ht : 2 < sqNorm z) :
    (Matrix.of (GTN z)).det = 1024 * (sqNorm z - 2) ^ 2 := by
  have h0 : 0 < sqNorm z := by linarith
  have hV : Vfun z = (sqNorm z - 2) / sqNorm z := by unfold Vfun; field_simp
  have hne : sqNorm z - 2 ≠ 0 := by linarith
  have hs := sqNorm_eq z
  have e : Matrix.of (GTN z) = (jacTm z)ᵀ * Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] * jacTm z :=
    gTN_eq_TLT z
  have hT := jacTx_mul_transpose z.1.re z.1.im z.2.re z.2.im (by rw [← hs]; exact h0)
  have hd := congrArg Matrix.det hT
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal] at hd
  simp [Fin.prod_univ_four] at hd
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, jacTm_eq, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]
  rw [← hs] at hd
  have hVne : Vfun z ≠ 0 := by rw [hV]; exact div_ne_zero hne h0.ne'
  have : (jacTx z.1.re z.1.im z.2.re z.2.im).det * (jacTx z.1.re z.1.im z.2.re z.2.im).det
      * (Vfun z * Vfun z * Vfun z * (Vfun z)⁻¹) = 1024 * (sqNorm z - 2) ^ 2 := by
    rw [hd, hV]; field_simp; ring
  linarith [this]

theorem GTN_inv_mulVec (z : C2) (ht : 2 < sqNorm z) (i : Fin 4) :
    ∑ j : Fin 4, (Matrix.of (GTN z))⁻¹ i j * ucoord j z = ucoord i z / (4 * (sqNorm z - 2)) := by
  have hdet : IsUnit (Matrix.of (GTN z)).det := by
    rw [GTN_det z ht]; apply IsUnit.mk0; have : sqNorm z - 2 ≠ 0 := by linarith
    positivity
  have h1 : (Matrix.of (GTN z)) *ᵥ (fun k => ucoord k z) = fun k => 4 * (sqNorm z - 2) * ucoord k z := by
    funext j; simpa [Matrix.mulVec, dotProduct] using GTN_mulVec z ht j
  have h2 := congrFun (congrArg (fun v => (Matrix.of (GTN z))⁻¹ *ᵥ v) h1) i
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at h2
  have hne : 4 * (sqNorm z - 2) ≠ 0 := by have : sqNorm z - 2 ≠ 0 := by linarith
                                          positivity
  have h3 : (Matrix.of (GTN z))⁻¹ *ᵥ (fun k => 4 * (sqNorm z - 2) * ucoord k z) =
      (4 * (sqNorm z - 2)) • ((Matrix.of (GTN z))⁻¹ *ᵥ (fun k => ucoord k z)) := by
    rw [← Matrix.mulVec_smul]; rfl
  rw [h3] at h2
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h2
  field_simp
  linarith


/-- The radial vector field: `√det g_TN ∑_j (g_TN)⁻¹ᵢⱼ ∂_j t^e = 16 e t^(e-1) uᵢ`. -/
theorem model_field (e : ℝ) (w : C2) (hw : 2 < sqNorm w) (i : Fin 4) :
    Real.sqrt (Matrix.of (GTN w)).det * ∑ j : Fin 4, (Matrix.of (GTN w))⁻¹ i j *
      fderiv ℝ (fun w => sqNorm w ^ e) w (basis j) = 16 * e * sqNorm w ^ (e - 1) * ucoord i w := by
  have h0 : 0 < sqNorm w := by linarith
  have hne : sqNorm w - 2 ≠ 0 := by linarith
  have hsq : Real.sqrt (Matrix.of (GTN w)).det = 32 * (sqNorm w - 2) := by
    rw [GTN_det w hw, show 1024 * (sqNorm w - 2) ^ 2 = (32 * (sqNorm w - 2)) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have hd : ∀ j, fderiv ℝ (fun w => sqNorm w ^ e) w (basis j) = (e * sqNorm w ^ (e - 1) * 2) * ucoord j w := by
    intro j; rw [fderiv_rpow_basis e w h0 j]; ring
  have : ∑ j : Fin 4, (Matrix.of (GTN w))⁻¹ i j * fderiv ℝ (fun w => sqNorm w ^ e) w (basis j) =
      (e * sqNorm w ^ (e - 1) * 2) * ∑ j : Fin 4, (Matrix.of (GTN w))⁻¹ i j * ucoord j w := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [hd j]; ring
  rw [this, GTN_inv_mulVec w hw i, hsq]
  field_simp
  ring

/-- **B2.** Exact model value (`4 ≤ t`). -/
theorem coordLap_model (β : ℝ) (z : C2) (hz : 4 ≤ sqNorm z) :
    coordLap GTN (fun w => sqNorm w ^ (-β)) z = -(Vfun z)⁻¹ * (β * (1 - β)) * sqNorm z ^ (-β - 2) := by
  have h0 : 0 < sqNorm z := by linarith
  have hz2 : 2 < sqNorm z := by linarith
  have hne : sqNorm z - 2 ≠ 0 := by linarith
  have hopen : IsOpen {w : C2 | 2 < sqNorm w} := isOpen_lt continuous_const sqNorm_cont
  have hev : ∀ i : Fin 4, (fun w => Real.sqrt (Matrix.of (GTN w)).det *
      ∑ j : Fin 4, (Matrix.of (GTN w))⁻¹ i j * fderiv ℝ (fun w => sqNorm w ^ (-β)) w (basis j)) =ᶠ[nhds z]
      fun w => 16 * (-β) * sqNorm w ^ (-β - 1) * ucoord i w := by
    intro i
    filter_upwards [hopen.mem_nhds hz2] with w hw
    exact model_field (-β) w hw i
  have hsq : Real.sqrt (Matrix.of (GTN z)).det = 32 * (sqNorm z - 2) := by
    rw [GTN_det z hz2, show 1024 * (sqNorm z - 2) ^ 2 = (32 * (sqNorm z - 2)) ^ 2 by ring]
    exact Real.sqrt_sq (by linarith)
  have key : ∀ i : Fin 4, fderiv ℝ (fun w => Real.sqrt (Matrix.of (GTN w)).det *
      ∑ j : Fin 4, (Matrix.of (GTN w))⁻¹ i j * fderiv ℝ (fun w => sqNorm w ^ (-β)) w (basis j)) z (basis i) =
      16 * -β * ((-β - 1) * sqNorm z ^ (-β - 1 - 1) * (2 * ucoord i z) * ucoord i z + sqNorm z ^ (-β - 1)) := by
    intro i
    rw [(hev i).fderiv_eq]
    exact fderiv_field_basis (16 * (-β)) (-β - 1) z h0 i
  unfold coordLap
  rw [Finset.sum_congr rfl fun i _ => key i, hsq]
  have hV : (Vfun z)⁻¹ = sqNorm z / (sqNorm z - 2) := by
    unfold Vfun; field_simp
  have hA : sqNorm z ^ (-β - 1 - 1) = sqNorm z ^ (-β - 2) := by ring_nf
  have hB : sqNorm z ^ (-β - 1) = sqNorm z ^ (-β - 2) * sqNorm z := by
    rw [show -β - 1 = (-β - 2) + 1 by ring, Real.rpow_add_one h0.ne']
  have hS : ∑ i : Fin 4, ucoord i z * ucoord i z = sqNorm z := by
    rw [sqNorm_eq_sum]; simp_rw [sq]
  have e1 : ∀ i : Fin 4, 16 * -β * ((-β - 1) * sqNorm z ^ (-β - 1 - 1) * (2 * ucoord i z) * ucoord i z +
      sqNorm z ^ (-β - 1)) = 16 * -β * ((-β - 1) * 2 * sqNorm z ^ (-β - 2) * (ucoord i z * ucoord i z) +
      sqNorm z ^ (-β - 2) * sqNorm z) := by
    intro i; rw [hA, hB]; ring
  simp_rw [e1]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hS]
  simp
  rw [hV]
  field_simp
  ring

end EinsteinSmallDiameter.Construction.AHEndAux
