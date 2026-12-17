import EinsteinSmallDiameter.Construction.AtiyahHitchin
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAux

/-!
# Explicit differentials of the Taub–NUT model (helper file for the lemmas of `AtiyahHitchinEndCoreY`)

`dx_j` in real coordinates of `ℂ²` and the bound `g_TN(e_a, e_a) ≤ 4t + 8` for `t ≥ 4`.
-/

open scoped ContDiff ComplexConjugate

namespace EinsteinSmallDiameter.Construction.AHEndAux

open EinsteinSmallDiameter.Construction AHEndModel

/-- Explicit `dx₀`: `dx₀(p)(v) = 2 Re(v₁p̄₂ + p₁v̄₂)`. -/
theorem dx_zero (p v : C2) : dx 0 p v = 2*(v.1.re*p.2.re + p.1.re*v.2.re + v.1.im*p.2.im + p.1.im*v.2.im) := by
  have h : (fun z : C2 => xh z 0) = fun z : C2 => 2*(z.1.re*z.2.re + z.1.im*z.2.im) := by
    funext z
    simp [xh, Complex.mul_re]
  unfold dx
  rw [h]
  have h1 := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h2 := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h3 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h4 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have := (((h1.mul h3).add (h2.mul h4)).const_mul 2)
  have key : HasFDerivAt (fun z : C2 => 2*(z.1.re*z.2.re + z.1.im*z.2.im)) _ p := this
  rw [key.fderiv]
  simp
  ring

/-- Explicit `dx₁`. -/
theorem dx_one (p v : C2) : dx 1 p v = -2*(v.1.im*p.2.re + p.1.im*v.2.re - v.1.re*p.2.im - p.1.re*v.2.im) := by
  have h : (fun z : C2 => xh z 1) = fun z : C2 => -2*(z.1.im*z.2.re - z.1.re*z.2.im) := by
    funext z
    simp [xh, Complex.mul_im]
    ring
  unfold dx
  rw [h]
  have h1 := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h2 := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h3 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h4 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have := (((h2.mul h3).sub (h1.mul h4)).const_mul (-2))
  have key : HasFDerivAt (fun z : C2 => -2*(z.1.im*z.2.re - z.1.re*z.2.im)) _ p := this
  rw [key.fderiv]
  simp
  ring

/-- Explicit `dx₂`. -/
theorem dx_two (p v : C2) : dx 2 p v = 2*(p.1.re*v.1.re + p.1.im*v.1.im - p.2.re*v.2.re - p.2.im*v.2.im) := by
  have h : (fun z : C2 => xh z 2) = fun z : C2 => (z.1.re*z.1.re + z.1.im*z.1.im) - (z.2.re*z.2.re + z.2.im*z.2.im) := by
    funext z
    simp [xh, Complex.normSq_apply]
  unfold dx
  rw [h]
  have h1 := (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h2 := (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h3 := (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have h4 := (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt (x := p)
  have := (((h1.mul h1).add (h2.mul h2)).sub ((h3.mul h3).add (h4.mul h4)))
  have key : HasFDerivAt (fun z : C2 => (z.1.re*z.1.re + z.1.im*z.1.im) - (z.2.re*z.2.re + z.2.im*z.2.im)) _ p := this
  rw [key.fderiv]
  simp
  ring

/-- `|p|²` in real coordinates. -/
theorem sqNorm_eq (p : C2) : sqNorm p = p.1.re^2 + p.1.im^2 + p.2.re^2 + p.2.im^2 := by
  simp [sqNorm, Complex.normSq_apply]; ring

/-- The model metric on a basis vector: `g_TN(e_a, e_a) ≤ 4t + 8` for `t = |p|² ≥ 4`. -/
theorem gTN_basis_le (p : C2) (hp : 4 ≤ sqNorm p) (a : Fin 4) :
    gTN p (basis a) (basis a) ≤ 4 * sqNorm p + 8 := by
  have ht : 0 < sqNorm p := by linarith
  have hV1 : Vfun p ≤ 1 := by
    unfold Vfun; have : 0 ≤ 2 / sqNorm p := by positivity
    linarith
  have hV2 : (1:ℝ)/2 ≤ Vfun p := by
    unfold Vfun
    have : 2 / sqNorm p ≤ 1/2 := by rw [div_le_iff₀ ht]; linarith
    linarith
  have hV0 : 0 < Vfun p := by linarith
  have hVi : (Vfun p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hV0 (by norm_num)]; linarith
  have hVi0 : 0 ≤ (Vfun p)⁻¹ := by positivity
  have hs := sqNorm_eq p
  unfold gTN
  rw [Fin.sum_univ_three, dx_zero, dx_one, dx_two]
  have hI : ((conj p.1 * (basis a).1 + conj p.2 * (basis a).2).im) ^ 2 ≤ sqNorm p := by
    rw [hs]
    fin_cases a <;> simp [basis] <;> nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im, sq_nonneg p.2.re, sq_nonneg p.2.im]
  have hth : theta p (basis a) * theta p (basis a) ≤ 4 := by
    unfold theta
    set I := (conj p.1 * (basis a).1 + conj p.2 * (basis a).2).im
    have : 4 * I / sqNorm p * (4 * I / sqNorm p) = 16 * I ^ 2 / sqNorm p ^ 2 := by
      field_simp; ring
    rw [this, div_le_iff₀ (by positivity)]
    nlinarith
  have hsum : (2*((basis a).1.re*p.2.re + p.1.re*(basis a).2.re + (basis a).1.im*p.2.im + p.1.im*(basis a).2.im)) *
      (2*((basis a).1.re*p.2.re + p.1.re*(basis a).2.re + (basis a).1.im*p.2.im + p.1.im*(basis a).2.im)) +
      (-2*((basis a).1.im*p.2.re + p.1.im*(basis a).2.re - (basis a).1.re*p.2.im - p.1.re*(basis a).2.im)) *
      (-2*((basis a).1.im*p.2.re + p.1.im*(basis a).2.re - (basis a).1.re*p.2.im - p.1.re*(basis a).2.im)) +
      (2*(p.1.re*(basis a).1.re + p.1.im*(basis a).1.im - p.2.re*(basis a).2.re - p.2.im*(basis a).2.im)) *
      (2*(p.1.re*(basis a).1.re + p.1.im*(basis a).1.im - p.2.re*(basis a).2.re - p.2.im*(basis a).2.im)) ≤ 4 * sqNorm p := by
    rw [hs]
    fin_cases a <;> simp [basis] <;> nlinarith [sq_nonneg p.1.re, sq_nonneg p.1.im, sq_nonneg p.2.re, sq_nonneg p.2.im]
  refine le_trans (add_le_add (mul_le_of_le_one_left
    (add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)) hV1)
    (?_ : (Vfun p)⁻¹ * theta p (basis a) * theta p (basis a) ≤ 8)) ?_
  · rw [mul_assoc]; nlinarith
  · linarith

end EinsteinSmallDiameter.Construction.AHEndAux
