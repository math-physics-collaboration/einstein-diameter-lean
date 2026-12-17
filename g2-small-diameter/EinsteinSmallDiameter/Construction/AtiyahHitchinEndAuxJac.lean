import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Determinant bound for the pulled-back metric on the end (helper file for `vol_le_of_end`)

With `T` the matrix of the coframe `dx₀, dx₁, dx₂, θ` in the real basis of `ℂ²`: `T Tᵀ = diag(4t,4t,4t,16/t)`,
`g_TN = Tᵀ diag(V,V,V,V⁻¹) T`, so `det g_TN = 1024 (t-2)²`. If `P` is entrywise `ε`-close to `g_TN` with
`ε t⁴ ≲ 1`, then `det P ≤ C t²` (`det_le_of_close`, `jac_det_le`).
-/

open scoped ContDiff ComplexConjugate Matrix

namespace EinsteinSmallDiameter.Construction.AHEndAux
open EinsteinSmallDiameter.Construction AHEndModel

/-- `|(Sᵀ E S)_{kl}| ≤ 16 B² ε`. -/
theorem sandwich_le (S E : Matrix (Fin 4) (Fin 4) ℝ) (B ε : ℝ) (hS : ∀ a k, |S a k| ≤ B)
    (hE : ∀ a b, |E a b| ≤ ε) (k l : Fin 4) : |(Sᵀ * E * S) k l| ≤ 16 * B ^ 2 * ε := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hS 0 0)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hE 0 0)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : ∀ b, |∑ a, S a k * E a b| ≤ 4 * (B * ε) := by
    intro b
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (B * ε) fun a _ => ?_).trans (by simp)
    rw [abs_mul]; exact mul_le_mul (hS a k) (hE a b) (abs_nonneg _) hB
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ (4 * (B * ε) * B) fun b _ => ?_).trans (by simp; nlinarith)
  rw [abs_mul]; exact mul_le_mul (h1 b) (hS b l) (abs_nonneg _) (by positivity)

set_option maxHeartbeats 800000 in
/-- Abstract determinant bound: if `T Tᵀ = diag(4t,4t,4t,16/t)`, `G = Tᵀ diag(Λ) T`, `|Λ| ≤ 2`, `|T| ≤ 4t`
and `P` is entrywise `ε`-close to `G` with `256 ε t⁴ ≤ 1`, then `det P ≤ 1024 t² · 24 · 3⁴`. -/
theorem det_le_of_close (T P : Matrix (Fin 4) (Fin 4) ℝ) (Lam : Fin 4 → ℝ) (t ε : ℝ) (ht : 1 ≤ t)
    (hTT : T * Tᵀ = Matrix.diagonal ![4 * t, 4 * t, 4 * t, 16 / t])
    (hLam : ∀ k, |Lam k| ≤ 2) (hT : ∀ k a, |T k a| ≤ 4 * t)
    (hP : ∀ a b, |P a b - (Tᵀ * Matrix.diagonal Lam * T) a b| ≤ ε) (hε : 256 * ε * t ^ 4 ≤ 1) :
    P.det ≤ 1024 * t ^ 2 * (24 * 3 ^ 4) := by
  have ht0 : 0 < t := by linarith
  set Dg : Fin 4 → ℝ := ![1 / (4 * t), 1 / (4 * t), 1 / (4 * t), t / 16] with hDg
  set S : Matrix (Fin 4) (Fin 4) ℝ := Tᵀ * Matrix.diagonal Dg with hS
  have hTS : T * S = 1 := by
    rw [hS, ← Matrix.mul_assoc, hTT, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext k
    have htne := ht0.ne'
    fin_cases k <;> simp [hDg] <;> (try field_simp) <;> (try exact htne)
  have hST : S * T = 1 := mul_eq_one_comm.1 hTS
  have hPeq : P = Tᵀ * (Sᵀ * P * S) * T := by
    have h1 : Tᵀ * Sᵀ = 1 := by rw [← Matrix.transpose_mul, hST, Matrix.transpose_one]
    have h2 : Sᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTS, Matrix.transpose_one]
    calc P = (Tᵀ * Sᵀ) * P * (S * T) := by rw [h1, hST]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdetT : T.det ^ 2 = 1024 * t ^ 2 := by
    have : (T * Tᵀ).det = T.det ^ 2 := by rw [Matrix.det_mul, Matrix.det_transpose]; ring
    rw [← this, hTT, Matrix.det_diagonal]
    simp [Fin.prod_univ_four]
    field_simp
    ring
  set M := Sᵀ * P * S with hM
  have hdetP : P.det = T.det ^ 2 * M.det := by
    conv_lhs => rw [hPeq]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]; ring
  have hMeq : M = Matrix.diagonal Lam + Sᵀ * (P - Tᵀ * Matrix.diagonal Lam * T) * S := by
    have h2 : Sᵀ * Tᵀ = 1 := by rw [← Matrix.transpose_mul, hTS, Matrix.transpose_one]
    rw [hM, Matrix.mul_sub, Matrix.sub_mul]
    have : Sᵀ * (Tᵀ * Matrix.diagonal Lam * T) * S = Matrix.diagonal Lam := by
      calc Sᵀ * (Tᵀ * Matrix.diagonal Lam * T) * S
          = (Sᵀ * Tᵀ) * Matrix.diagonal Lam * (T * S) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, hTS]; simp
    rw [this]; abel
  have hSb : ∀ a k, |S a k| ≤ 4 * t ^ 2 := by
    intro a k
    rw [hS, Matrix.mul_diagonal]
    simp only [Matrix.transpose_apply, abs_mul]
    have h1 : |(1:ℝ) / (4 * t)| ≤ t := by
      rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]; nlinarith
    have h2 : |t / 16| ≤ t := by rw [abs_of_pos (by positivity)]; linarith
    have hDk : |Dg k| ≤ t := by
      fin_cases k
      · exact h1
      · exact h1
      · exact h1
      · exact h2
    calc |T k a| * |Dg k| ≤ (4 * t) * t := mul_le_mul (hT k a) hDk (abs_nonneg _) (by positivity)
      _ = 4 * t ^ 2 := by ring
  have hF : ∀ k l, |(Sᵀ * (P - Tᵀ * Matrix.diagonal Lam * T) * S) k l| ≤ 1 := by
    intro k l
    refine (sandwich_le S _ (4 * t ^ 2) ε hSb (fun a b => by simpa using hP a b) k l).trans ?_
    nlinarith [pow_pos ht0 4]
  have hMb : ∀ k l, |M k l| ≤ 3 := by
    intro k l
    rw [hMeq, Matrix.add_apply]
    refine (abs_add_le _ _).trans ?_
    have := hF k l
    have h3 : |(Matrix.diagonal Lam) k l| ≤ 2 := by
      by_cases h : k = l
      · subst h; simpa using hLam k
      · simp [Matrix.diagonal_apply, h]
    linarith
  have hdM := Matrix.det_le (abv := AbsoluteValue.abs) (A := M) (x := 3) hMb
  simp at hdM
  rw [hdetP, hdetT]
  have : M.det ≤ 24 * 3 ^ 4 := by
    have := le_abs_self M.det
    simpa [Nat.factorial] using this.trans hdM
  nlinarith

/-- Rows `dx₀, dx₁, dx₂, θ` of the model coframe, in the real basis of `ℂ²`. -/
noncomputable def jacTm (z : C2) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![fun a => dx 0 z (basis a), fun a => dx 1 z (basis a), fun a => dx 2 z (basis a),
    fun a => theta z (basis a)]

/-- The coframe matrix with explicit entries. -/
noncomputable def jacTx (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2*c, 2*d, 2*a, 2*b; 2*d, -2*c, -2*b, 2*a; 2*a, 2*b, -2*c, -2*d;
    4*(-b)/(a^2+b^2+c^2+d^2), 4*a/(a^2+b^2+c^2+d^2), 4*(-d)/(a^2+b^2+c^2+d^2), 4*c/(a^2+b^2+c^2+d^2)]

theorem jacTm_eq (z : C2) : jacTm z = jacTx z.1.re z.1.im z.2.re z.2.im := by
  have hs := sqNorm_eq z
  ext k l
  fin_cases k <;> fin_cases l <;>
  simp [jacTm, jacTx, dx_zero, dx_one, dx_two, theta, basis, hs] <;> ring

theorem jacTx_mul_transpose (a b c d : ℝ) (ht : 0 < a^2+b^2+c^2+d^2) :
    jacTx a b c d * (jacTx a b c d)ᵀ = Matrix.diagonal ![4 * (a^2+b^2+c^2+d^2), 4 * (a^2+b^2+c^2+d^2),
      4 * (a^2+b^2+c^2+d^2), 16 / (a^2+b^2+c^2+d^2)] := by
  ext k l
  fin_cases k <;> fin_cases l <;>
  simp [Matrix.mul_apply, Fin.sum_univ_four, jacTx, Matrix.diagonal_apply] <;> field_simp <;> ring


theorem exp_decay_small (C0 c t : ℝ) (hc : 0 < c) (hC0 : 0 ≤ C0) (ht1 : 1 ≤ t)
    (ht : 30720 * (C0 + 1) / c ^ 5 ≤ t) : 256 * (C0 * Real.exp (-c * t)) * t ^ 4 ≤ 1 := by
  have ht0 : 0 < t := by linarith
  have h1 : (c * t) ^ 5 / 120 ≤ Real.exp (c * t) := by
    have := Real.pow_div_factorial_le_exp (c * t) (by positivity) 5
    simpa [Nat.factorial] using this
  have h2 : 30720 * (C0 + 1) ≤ t * c ^ 5 := by
    rwa [div_le_iff₀ (by positivity)] at ht
  have h3 : 256 * C0 * t ^ 4 ≤ Real.exp (c * t) := by
    refine le_trans ?_ h1
    have : 256 * C0 * t ^ 4 ≤ (c * t) ^ 5 / 120 := by
      rw [mul_pow, le_div_iff₀ (by norm_num)]
      have : t ^ 4 ≥ 0 := by positivity
      nlinarith [mul_nonneg this (sub_nonneg.2 h2)]
    exact this
  have h4 : Real.exp (-c * t) = (Real.exp (c * t))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h4]
  have hpos := Real.exp_pos (c * t)
  calc 256 * (C0 * (Real.exp (c * t))⁻¹) * t ^ 4 = (256 * C0 * t ^ 4) / Real.exp (c * t) := by ring
    _ ≤ 1 := by rw [div_le_one hpos]; exact h3

theorem gTN_eq_TLT (z : C2) :
    (Matrix.of fun a b => gTN z (basis a) (basis b)) =
      (jacTm z)ᵀ * Matrix.diagonal ![Vfun z, Vfun z, Vfun z, (Vfun z)⁻¹] * jacTm z := by
  ext a b
  simp [gTN, jacTm, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.diagonal_apply]
  ring


theorem abs_le_of_sq_le_sqNorm {x t : ℝ} (ht : 1 ≤ t) (hx : x ^ 2 ≤ t) : |x| ≤ t := by
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]

theorem jacTm_abs_le (z : C2) (ht : 1 ≤ sqNorm z) (k a : Fin 4) : |jacTm z k a| ≤ 4 * sqNorm z := by
  have hs := sqNorm_eq z
  have h0 : 0 < sqNorm z := by linarith
  have e1 : |z.1.re| ≤ sqNorm z := abs_le_of_sq_le_sqNorm ht (by rw [hs]; nlinarith [sq_nonneg z.1.im, sq_nonneg z.2.re, sq_nonneg z.2.im])
  have e2 : |z.1.im| ≤ sqNorm z := abs_le_of_sq_le_sqNorm ht (by rw [hs]; nlinarith [sq_nonneg z.1.re, sq_nonneg z.2.re, sq_nonneg z.2.im])
  have e3 : |z.2.re| ≤ sqNorm z := abs_le_of_sq_le_sqNorm ht (by rw [hs]; nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.im])
  have e4 : |z.2.im| ≤ sqNorm z := abs_le_of_sq_le_sqNorm ht (by rw [hs]; nlinarith [sq_nonneg z.1.re, sq_nonneg z.1.im, sq_nonneg z.2.re])
  have th : ∀ x : ℝ, |x| ≤ sqNorm z → |4 * x / sqNorm z| ≤ 4 * sqNorm z := by
    intro x hx
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0, abs_mul]
    norm_num
    nlinarith
  have th2 : ∀ x : ℝ, |x| ≤ sqNorm z → |-(4 * x) / sqNorm z| ≤ 4 * sqNorm z := by
    intro x hx
    have := th x hx
    rwa [← abs_neg, ← neg_div] at this
  rw [jacTm_eq]
  fin_cases k <;> fin_cases a <;> simp [jacTx] <;> simp only [abs_mul, abs_neg, ← hs] at * <;>
    first
    | (have := th _ e1; simpa using this)
    | (have := th _ e2; simpa using this)
    | (have := th _ e3; simpa using this)
    | (have := th _ e4; simpa using this)
    | exact th2 _ e2
    | exact th2 _ e4
    | nlinarith [abs_nonneg z.1.re, abs_nonneg z.1.im, abs_nonneg z.2.re, abs_nonneg z.2.im]

/-- The Gram matrix of the pulled-back metric has `det ≤ 1024 t² · 24 · 3⁴` once `256 C₀ e^{-ct} t⁴ ≤ 1`
(exact model value `det g_TN = 1024 (t-2)²`). -/
theorem jac_det_le (AH : AtiyahHitchinData) (p : C2) (hp : AH.R₁ < sqNorm p) (h4 : 4 ≤ sqNorm p)
    (hε : 256 * (AH.C 0 * Real.exp (-AH.c * sqNorm p)) * sqNorm p ^ 4 ≤ 1) :
    (Matrix.of (pullMetric AH.endMap p)).det ≤ 1024 * sqNorm p ^ 2 * (24 * 3 ^ 4) := by
  have ht1 : 1 ≤ sqNorm p := by linarith
  have ht0 : 0 < sqNorm p := by linarith
  have hs := sqNorm_eq p
  have hV1 : Vfun p ≤ 1 := by
    unfold Vfun; have : 0 ≤ 2 / sqNorm p := by positivity
    linarith
  have hV2 : (1:ℝ)/2 ≤ Vfun p := by
    unfold Vfun
    have : 2 / sqNorm p ≤ 1/2 := by rw [div_le_iff₀ ht0]; linarith
    linarith
  have hV0 : 0 < Vfun p := by linarith
  have hVi : (Vfun p)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hV0 (by norm_num)]; linarith
  apply det_le_of_close (jacTm p) _ ![Vfun p, Vfun p, Vfun p, (Vfun p)⁻¹] (sqNorm p)
    (AH.C 0 * Real.exp (-AH.c * sqNorm p)) ht1 _ _ _ _ hε
  · rw [jacTm_eq, jacTx_mul_transpose _ _ _ _ (by rw [← hs]; exact ht0)]
    rw [← hs]
  · intro k
    fin_cases k <;> simp
    · rw [abs_of_pos hV0]; linarith
    · rw [abs_of_pos hV0]; linarith
    · rw [abs_of_pos hV0]; linarith
    · rw [abs_of_pos hV0]; exact hVi
  · exact jacTm_abs_le p ht1
  · intro a b
    have h := AH.metric_close 0 p hp
    rw [norm_iteratedFDeriv_zero] at h
    have h1 : ‖(pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a b‖ ≤
        AH.C 0 * Real.exp (-AH.c * sqNorm p) := by
      calc _ ≤ ‖(pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a‖ :=
            norm_le_pi_norm ((pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a) b
        _ ≤ ‖pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)‖ :=
            norm_le_pi_norm (pullMetric AH.endMap p - fun a b ↦ gTN p (basis a) (basis b)) a
        _ ≤ _ := h
    have h2 := congrFun (congrFun (gTN_eq_TLT p) a) b
    simp only [Matrix.of_apply] at h2
    rw [← h2]
    simpa [Real.norm_eq_abs] using h1

end EinsteinSmallDiameter.Construction.AHEndAux
