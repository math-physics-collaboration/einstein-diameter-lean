import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd18

/-!
# Phi1RefReadingEnd19: bounded jets of `Terr`, `Xerr`, hence of the readings of `μ_i` and `ξ₀^♭`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- composition of a smooth function with exponentially small jets with `ghF` (generic version of `jb_Ejcd_comp`). -/
theorem jb_Egen_comp (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPt P AH north x₀ s hi) {Cg B : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg)
    (hB0 : 0 ≤ B) (E : C2 → ℝ) (hEs : ContDiffOn ℝ 3 E {z : C2 | AH.R₁ < sqNorm z})
    (hB : ∀ k ≤ 3, ∀ z : C2, AH.R₁ < sqNorm z → ‖iteratedFDeriv ℝ k E z‖ ≤ B * Real.exp (-AH.c * sqNorm z)) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ E (ghF P north x₀ ψ₀ s w))
      ((Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
        (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3) := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hmaps : Set.MapsTo (ghF P north x₀ ψ₀ s) (ball (0 : E4) 1) {z : C2 | AH.R₁ < sqNorm z} := by
    intro w hw
    have := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h (by simpa using (mem_ball_zero_iff.1 hw).le)).1
    exact (by linarith : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w))
  have hexp : ∀ w ∈ ball (0 : E4) 1, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k E (ghF P north x₀ ψ₀ s w)‖ ≤ B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖)) := by
    intro w hw k hk
    have hw1 : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
    have ht := (ghF_sqNorm_bounds P AH north x₀ ψ₀ s hi h hw1).1
    refine (hB k hk _ (hmaps hw)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB0
    apply Real.exp_le_exp.2
    have := AH.c_pos
    nlinarith
  exact JB.comp (n := 3) isOpen_ball hopen hEs (jb_ghF P AH north x₀ ψ₀ s hi h hCg hC0) hmaps
    (mul_nonneg hB0 (Real.exp_pos _).le) hexp

set_option synthInstance.maxHeartbeats 400000 in
/-- the three-factor product `X · E · G` summed over `c, d`: bounded jets (generic in the error entries `E` and the linear
field `Xl`). -/
theorem jb_err_general (AH : AtiyahHitchinData) {Cg B LL K0 : ℝ} (hC0 : 0 ≤ Cg) (hB0 : 0 ≤ B) (hLL : 0 ≤ LL)
    (hK0 : 0 ≤ K0)
    (hK : ∀ r κ : ℝ, 1 ≤ r → 0 < κ → κ ≤ r / 8 →
      (Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * r))) *
        (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 *
        (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2 ≤ K0)
    (E : Fin 4 → Fin 4 → C2 → ℝ) (hEs : ∀ c d, ContDiffOn ℝ 3 (E c d) {z : C2 | AH.R₁ < sqNorm z})
    (hEb : ∀ c d, ∀ k ≤ 3, ∀ z : C2, AH.R₁ < sqNorm z →
      ‖iteratedFDeriv ℝ k (E c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z))
    (Xl : C2 →L[ℝ] C2) (hLX : ∀ c, ‖(ucoordCLM c).comp Xl‖ ≤ LL)
    (hLG : ∀ c a, ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ ≤ LL)
    (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ))
    (h : GHPt P AH north x₀ s hi) (a : Fin 4) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ ∑ c : Fin 4, ∑ d : Fin 4, ucoord c (Xl (ghF P north x₀ ψ₀ s w)) *
        E c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s d a w)
      (1024 * ‖ContinuousLinearMap.mul ℝ ℝ‖ ^ 2 * K0) := by
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hκ := ghκ_pos P h.1
  have hKK := hK ‖x₀‖ (ghκ P s) hr1 hκ (ghκ_le P AH north x₀ s hi h)
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  set ρ := ‖x₀‖ ^ (1 / 2 : ℝ) with hρ
  set M := (max 1 (ghκ P s)) ^ 3 with hM
  set cE := (Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) * (max (Cg * M * ρ) 1) ^ 3 with hcE
  set G := LL * Cg * M * ρ with hG
  have hρ0 : 0 ≤ ρ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hcE0 : 0 ≤ cE := by positivity
  have hG0 : 0 ≤ G := by positivity
  have hterm : ∀ c d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ ucoord c (Xl (ghF P north x₀ ψ₀ s w)) * E c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s d a w)
      (BM * 2 ^ 3 * (BM * 2 ^ 3 * G * cE) * G) := by
    intro c d
    have hGh := jb_ghF P AH north x₀ ψ₀ s hi h hCg hC0
    have hX0 := hGh.clm isOpen_ball ((ucoordCLM c).comp Xl)
    have hX1 : JB 3 (ball (0 : E4) 1) (fun w ↦ ucoord c (Xl (ghF P north x₀ ψ₀ s w))) G := (hX0.mono le_rfl (by
      calc ‖(ucoordCLM c).comp Xl‖ * (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) ≤
            LL * (Cg * M * ρ) := by gcongr; exact hLX c
        _ = G := by rw [hG]; ring)).congr isOpen_ball (fun w _ ↦ by simp [ucoordCLM_apply])
    have hE1 := jb_Egen_comp P AH north x₀ ψ₀ s hi h hCg hC0 hB0 (E c d) (hEs c d) (hEb c d)
    have hG1 := (jb_Gca P AH north x₀ ψ₀ s hi h hCg hC0 d a).mono le_rfl (by
      calc ‖((ucoordCLM d).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ * Cg *
            (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ) ≤ LL * Cg * M * ρ := by
            gcongr; exact hLG d a
        _ = G := rfl)
    have p1 := JB.bilin (n := 3) isOpen_ball hG0 hcE0 (ContinuousLinearMap.mul ℝ ℝ) hX1 hE1
    have p2 := JB.bilin (n := 3) isOpen_ball (by positivity) hG0 (ContinuousLinearMap.mul ℝ ℝ) p1 hG1
    refine p2.congr isOpen_ball (fun w _ ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply']
  have hsum := jb_finset_sum isOpen_ball (Finset.univ : Finset (Fin 4))
    (fun c w ↦ ∑ d : Fin 4, ucoord c (Xl (ghF P north x₀ ψ₀ s w)) * E c d (ghF P north x₀ ψ₀ s w) *
      Gca P north x₀ ψ₀ s d a w) (fun _ ↦ ∑ _d : Fin 4, BM * 2 ^ 3 * (BM * 2 ^ 3 * G * cE) * G)
    (fun c _ ↦ jb_finset_sum isOpen_ball (Finset.univ : Finset (Fin 4)) _ (fun _ ↦ BM * 2 ^ 3 * (BM * 2 ^ 3 * G * cE) * G)
      (fun d _ ↦ hterm c d))
  refine (hsum.mono le_rfl ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have : cE * G ^ 2 ≤ K0 := hKK
  nlinarith [mul_nonneg (mul_nonneg hBM0 hBM0) (sub_nonneg.2 this)]

end Phi1RR2
end Approx
end EinsteinSmallDiameter
