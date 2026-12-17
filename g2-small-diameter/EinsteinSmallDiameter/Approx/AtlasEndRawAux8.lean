import EinsteinSmallDiameter.Approx.AtlasEndRawAux7

/-!
# Phi1RefReadingEnd7: jets of the exponentially small error of the triple along the chart
`E_{jcd}(z) = pullW(W_j)_{cd}(z) − W^TN_j(e_c, e_d)(z)` has all derivatives (orders `≤ 3`) `≤ B e^{−c|z|²}`
(`triple_close`). Its composition with `ghF`, multiplied by `G_{ca} = κ⁻¹ (D ghF e_a)_c`, has bounded jets on the unit ball:
the polynomial growth `(κ|x₀|^{1/2})^k` is absorbed by `e^{−7c|x₀|/8}` (`exists_poly_expG`).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem exists_poly_expG (a : ℝ) (ha : 0 < a) (N : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 ≤ r → r ^ N * Real.exp (-a * r) ≤ M := by
  refine ⟨(N.factorial : ℝ) / a ^ N, by positivity, fun r hr ↦ ?_⟩
  have h := Real.pow_div_factorial_le_exp (a * r) (by positivity) N
  have hN : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  rw [div_le_iff₀ hN] at h
  have he : Real.exp (-a * r) * Real.exp (a * r) = 1 := by rw [← Real.exp_add]; simp
  have hp : 0 < a ^ N := by positivity
  rw [le_div_iff₀ hp]
  calc r ^ N * Real.exp (-a * r) * a ^ N = (a * r) ^ N * Real.exp (-a * r) := by ring
    _ ≤ (Real.exp (a * r) * N.factorial) * Real.exp (-a * r) :=
        mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = N.factorial := by rw [mul_right_comm, mul_comm (Real.exp (a * r)), he, one_mul]

/-- the error of the model triple. -/
noncomputable def EjcdG (AH : AtiyahHitchinData) (j : Fin 3) (c d : Fin 4) (z : C2) : ℝ :=
  pullW (AH.W j) AH.endMap z c d - WTN j z (basis c) (basis d)

theorem Ejcd_smoothG (AH : AtiyahHitchinData) (j : Fin 3) (c d : Fin 4) :
    ContDiffOn ℝ 3 (EjcdG AH j c d) {z | AH.R₁ < sqNorm z} := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have h1 := (pullW_smooth_aux AH j c d).of_le h3
  have hR := AH.two_lt_R₁
  have h2 := (symB_WTN (T := AH.R₁) (by linarith) j c d).1
  exact h1.sub h2

theorem Ejcd_expG (AH : AtiyahHitchinData) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (j : Fin 3) (c d : Fin 4), ∀ k ≤ 3, ∀ z : C2,
    AH.R₁ < sqNorm z → ‖iteratedFDeriv ℝ k (EjcdG AH j c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z) := by
  refine ⟨∑ k ∈ Finset.range 4, max (AH.C k) 0, Finset.sum_nonneg fun k _ ↦ le_max_right _ _,
    fun j c d k hk z hz ↦ ?_⟩
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hR := AH.two_lt_R₁
  set Ef : C2 → Fin 4 → Fin 4 → ℝ := fun z ↦ pullW (AH.W j) AH.endMap z - fun a b ↦ WTN j z (basis a) (basis b)
    with hEf
  have hEfd : ContDiffAt ℝ 3 Ef z := by
    have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
    have hmem : z ∈ {z : C2 | AH.R₁ < sqNorm z} := hz
    refine contDiffAt_pi.2 fun a ↦ contDiffAt_pi.2 fun b ↦ ?_
    have := Ejcd_smoothG AH j a b
    exact (this.contDiffAt (hopen.mem_nhds hmem))
  set L : (Fin 4 → Fin 4 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj d : (Fin 4 → ℝ) →L[ℝ] ℝ).comp (ContinuousLinearMap.proj c) with hL
  have hLEf : EjcdG AH j c d = L ∘ Ef := by
    funext z'; simp [EjcdG, hL, hEf]
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    simp only [hL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, one_mul]
    exact (norm_le_pi_norm (f c) d).trans (norm_le_pi_norm f c)
  rw [hLEf]
  have h1 := L.norm_iteratedFDeriv_comp_left hEfd (n := k) (by exact_mod_cast hk)
  have h2 := AH.triple_close j k z hz
  refine h1.trans ?_
  calc ‖L‖ * ‖iteratedFDeriv ℝ k Ef z‖ ≤ 1 * (AH.C k * Real.exp (-AH.c * sqNorm z)) := by
        apply mul_le_mul hLn h2 (norm_nonneg _) zero_le_one
    _ ≤ (∑ k ∈ Finset.range 4, max (AH.C k) 0) * Real.exp (-AH.c * sqNorm z) := by
        rw [one_mul]
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have hk4 : k ∈ Finset.range 4 := by simp; omega
        calc AH.C k ≤ max (AH.C k) 0 := le_max_left _ _
          _ ≤ _ := Finset.single_le_sum (f := fun k ↦ max (AH.C k) 0) (fun k _ ↦ le_max_right _ _) hk4

/-- `ghF` has bounded jets on the unit ball (`‖D^k ghF‖ ≤ C κ^k √r`). -/
theorem jb_ghFG (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtG P AH north x₀ s hi) {Cg : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg) :
    JB 3 (ball (0 : E4) 1) (ghF P north x₀ ψ₀ s) (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hκ := (ghκ_posG P h.1).le
  refine ⟨fun w hw ↦ ((u1_contDiffAt_ghFG P AH north x₀ ψ₀ s hi h w (by simpa using (mem_ball_zero_iff.1 hw).le)).of_le h3).contDiffWithinAt,
    fun k hk w hw ↦ ?_⟩
  have hw1 : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
  refine (hCg k (by omega) w hw1).trans ?_
  have hr : 0 ≤ ‖x₀‖ ^ (1 / 2 : ℝ) := by positivity
  have hpow : ghκ P s ^ k ≤ (max 1 (ghκ P s)) ^ 3 := by
    calc ghκ P s ^ k ≤ (max 1 (ghκ P s)) ^ k := by gcongr; exact le_max_right _ _
      _ ≤ (max 1 (ghκ P s)) ^ 3 := pow_le_pow_right₀ (le_max_left _ _) hk
  gcongr

end Phi1RR2
end Approx
end EinsteinSmallDiameter
