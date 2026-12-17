import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd29
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd26
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux23

/-!
# X3: smallness of the exponentially small error parts `Terr`, `Xerr`, `Qab` on the shell

For every `δ > 0` there is `R₀` such that for `‖x₀‖ ≥ R₀` the `JB 3` jets of `Terr`, `Xerr`, `Qab` on the unit ball of `ℝ⁴` are `≤ δ`
(the universal bounds of `Phi1RefReadingEnd19/20/26` are only bounded; here the decay `η/r²` of `error_small` is kept).
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

set_option synthInstance.maxHeartbeats 400000 in
/-- instance-wise version of `jb_err_general` (the hypothesis `hK` is only needed at `r = ‖x₀‖`, `κ = ghκ P s`). -/
theorem jb_err_general_X3 (AH : AtiyahHitchinData) {Cg B LL K0 : ℝ} (hC0 : 0 ≤ Cg) (hB0 : 0 ≤ B) (hLL : 0 ≤ LL)
    (hK0 : 0 ≤ K0)
    (E : Fin 4 → Fin 4 → C2 → ℝ) (hEs : ∀ c d, ContDiffOn ℝ 3 (E c d) {z : C2 | AH.R₁ < sqNorm z})
    (hEb : ∀ c d, ∀ k ≤ 3, ∀ z : C2, AH.R₁ < sqNorm z →
      ‖iteratedFDeriv ℝ k (E c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z))
    (Xl : C2 →L[ℝ] C2) (hLX : ∀ c, ‖(ucoordCLM c).comp Xl‖ ≤ LL)
    (hLG : ∀ c a, ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ ≤ LL)
    (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ))
    (h : GHPt P AH north x₀ s hi)
    (hKK : (Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
        (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3 *
        (LL * Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) ^ 2 ≤ K0) (a : Fin 4) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ ∑ c : Fin 4, ∑ d : Fin 4, ucoord c (Xl (ghF P north x₀ ψ₀ s w)) *
        E c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s d a w)
      (1024 * ‖ContinuousLinearMap.mul ℝ ℝ‖ ^ 2 * K0) := by
  have hR := AH.two_lt_R₁
  have hr1 : 1 ≤ ‖x₀‖ := by have := h.2.1; linarith
  have hκ := ghκ_pos P h.1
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

/-- small `Terr` -/
theorem jb_Terr_small (AH : AtiyahHitchinData) : ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (P : Params) (north : Bool)
    (x₀ : E3) (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → R₀ ≤ ‖x₀‖ → ∀ (k m : Fin 3) (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (Terr P AH north x₀ ψ₀ s k m a) δ := by
  intro δ hδ
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := Ejcd_exp AH
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  set η : ℝ := δ / (1024 * BM ^ 2 + 1) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨R₀, hR1, hR⟩ := error_small Cg B AH.c LLconst η hC0 hB0 AH.c_pos LLconst_nonneg hηpos
  refine ⟨R₀, hR1, fun P north x₀ ψ₀ s hi h hr k m a ↦ ?_⟩
  have hr1 : 1 ≤ ‖x₀‖ := hR1.trans hr
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hErr := hR ‖x₀‖ (ghκ P s) hr (ghκ_pos P h.1) (ghκ_le P AH north x₀ s hi h)
  have hK0 : 0 ≤ η / ‖x₀‖ ^ 2 := by positivity
  have := jb_err_general_X3 AH hC0 hB0 LLconst_nonneg hK0 (fun c d ↦ Ejcd AH k c d)
    (fun c d ↦ Ejcd_smooth AH k c d) (fun c d ↦ hB k c d) (Phi1Bounds.Xlin m) (fun c ↦ LLconst_X c m) LLconst_G
    P north x₀ ψ₀ s hi (hCg P AH north x₀ ψ₀ s hi h) h hErr a
  refine (this.congr isOpen_ball (fun w _ ↦ ?_)).mono le_rfl ?_
  · simp only [Terr, Phi1Bounds.Xlin_apply]
  · have h1 : η / ‖x₀‖ ^ 2 ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ ‖x₀‖ ^ 2 := one_le_pow₀ hr1
      nlinarith
    have h2 : 0 ≤ 1024 * BM ^ 2 := by positivity
    calc 1024 * BM ^ 2 * (η / ‖x₀‖ ^ 2) ≤ 1024 * BM ^ 2 * η := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ δ := by
        rw [hη, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- small `Xerr` -/
theorem jb_Xerr_small (AH : AtiyahHitchinData) : ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (P : Params) (north : Bool)
    (x₀ : E3) (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → R₀ ≤ ‖x₀‖ → ∀ (a : Fin 4),
      JB 3 (ball (0 : E4) 1) (Xerr P AH north x₀ ψ₀ s a) δ := by
  intro δ hδ
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := EPcd_exp AH
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  set η : ℝ := δ / (1024 * BM ^ 2 + 1) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨R₀, hR1, hR⟩ := error_small Cg B AH.c LLconst η hC0 hB0 AH.c_pos LLconst_nonneg hηpos
  refine ⟨R₀, hR1, fun P north x₀ ψ₀ s hi h hr a ↦ ?_⟩
  have hr1 : 1 ≤ ‖x₀‖ := hR1.trans hr
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hErr := hR ‖x₀‖ (ghκ P s) hr (ghκ_pos P h.1) (ghκ_le P AH north x₀ s hi h)
  have hK0 : 0 ≤ η / ‖x₀‖ ^ 2 := by positivity
  have := jb_err_general_X3 AH hC0 hB0 LLconst_nonneg hK0 (fun c d ↦ EPcd AH c d)
    (fun c d ↦ EPcd_smooth AH c d) (fun c d ↦ hB c d) (Phi1Bounds.Xlin 0) (fun c ↦ LLconst_X c 0) LLconst_G
    P north x₀ ψ₀ s hi (hCg P AH north x₀ ψ₀ s hi h) h hErr a
  refine (this.congr isOpen_ball (fun w _ ↦ ?_)).mono le_rfl ?_
  · simp only [Xerr, Phi1Bounds.Xlin_apply]
  · have h1 : η / ‖x₀‖ ^ 2 ≤ η := by
      rw [div_le_iff₀ (by positivity)]
      have : 1 ≤ ‖x₀‖ ^ 2 := one_le_pow₀ hr1
      nlinarith
    have h2 : 0 ≤ 1024 * BM ^ 2 := by positivity
    calc 1024 * BM ^ 2 * (η / ‖x₀‖ ^ 2) ≤ 1024 * BM ^ 2 * η := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ δ := by
        rw [hη, mul_div_assoc']
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- small `Qab` -/
theorem jb_Qab_small (AH : AtiyahHitchinData) : ∀ δ : ℝ, 0 < δ → ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ (P : Params) (north : Bool)
    (x₀ : E3) (ψ₀ s hi : ℝ), GHPt P AH north x₀ s hi → R₀ ≤ ‖x₀‖ → ∀ (j : Fin 3) (a b : Fin 4),
      JB 3 (ball (0 : E4) 1) (Qab P AH north x₀ ψ₀ s j a b) (δ / ‖x₀‖) := by
  intro δ hδ
  obtain ⟨Cg, hC0, hCg⟩ := ghF_iteratedFDeriv_le
  obtain ⟨B, hB0, hB⟩ := Ejcd_exp AH
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  set η : ℝ := δ / (1024 * BM ^ 2 + 1) with hη
  have hηpos : 0 < η := by positivity
  obtain ⟨R₀, hR1, hR⟩ := error_small Cg B AH.c LLconst η hC0 hB0 AH.c_pos LLconst_nonneg hηpos
  refine ⟨R₀, hR1, fun P north x₀ ψ₀ s hi h hr j a b ↦ ?_⟩
  have hr1 : 1 ≤ ‖x₀‖ := hR1.trans hr
  have hr0 : 0 < ‖x₀‖ := by linarith
  have hErr := hR ‖x₀‖ (ghκ P s) hr (ghκ_pos P h.1) (ghκ_le P AH north x₀ s hi h)
  have := jb_Qab_explicit AH hC0 hB0 hB P north x₀ ψ₀ s hi h (hCg P AH north x₀ ψ₀ s hi h) j a b
  refine this.mono le_rfl ?_
  have h1 : η / ‖x₀‖ ^ 2 ≤ η / ‖x₀‖ := by
    rw [div_le_div_iff₀ (by positivity) hr0]
    have : ‖x₀‖ ≤ ‖x₀‖ ^ 2 := by nlinarith
    nlinarith [hηpos]
  have h2 : 0 ≤ 1024 * BM ^ 2 := by positivity
  calc 1024 * BM ^ 2 * ((Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
          (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3 *
          (LLconst * Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) ^ 2)
      ≤ 1024 * BM ^ 2 * (η / ‖x₀‖ ^ 2) := mul_le_mul_of_nonneg_left hErr h2
    _ ≤ 1024 * BM ^ 2 * (η / ‖x₀‖) := mul_le_mul_of_nonneg_left h1 h2
    _ ≤ δ / ‖x₀‖ := by
        rw [hη, ← mul_div_assoc]
        apply div_le_div_of_nonneg_right _ hr0.le
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

end Phi1RR2
end Approx
end EinsteinSmallDiameter
