import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd25
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd20

/-!
# Phi1RefReadingEnd26: matching — explicit decay of the error part and jets of `Yend W_j − Yend WT_j`
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate
open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

set_option synthInstance.maxHeartbeats 400000 in
theorem jb_Qab_explicit (AH : AtiyahHitchinData) {Cg B : ℝ} (hC0 : 0 ≤ Cg) (hB0 : 0 ≤ B)
    (hB : ∀ (j : Fin 3) (c d : Fin 4), ∀ k ≤ 3, ∀ z : C2, AH.R₁ < sqNorm z →
      ‖iteratedFDeriv ℝ k (Ejcd AH j c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z))
    (P : Params) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ) (h : GHPt P AH north x₀ s hi)
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ))
    (j : Fin 3) (a b : Fin 4) :
    JB 3 (ball (0 : E4) 1) (Qab P AH north x₀ ψ₀ s j a b)
      (1024 * ‖ContinuousLinearMap.mul ℝ ℝ‖ ^ 2 *
        (((Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
          (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3) *
          (LLconst * Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) ^ 2)) := by
  set BM : ℝ := ‖ContinuousLinearMap.mul ℝ ℝ‖ with hBM
  have hBM0 : 0 ≤ BM := by rw [hBM]; exact ContinuousLinearMap.opNorm_nonneg _
  set ρ := ‖x₀‖ ^ (1 / 2 : ℝ) with hρ
  set M := (max 1 (ghκ P s)) ^ 3 with hM
  set cE := (Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) * (max (Cg * M * ρ) 1) ^ 3 with hcE
  set G := LLconst * Cg * M * ρ with hG
  have hρ0 : 0 ≤ ρ := by positivity
  have hM0 : 0 ≤ M := by positivity
  have hcE0 : 0 ≤ cE := by positivity
  have hG0 : 0 ≤ G := by have := LLconst_nonneg; positivity
  have hterm : ∀ c d : Fin 4, JB 3 (ball (0 : E4) 1)
      (fun w ↦ Ejcd AH j c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s c a w * Gca P north x₀ ψ₀ s d b w)
      (BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G) := by
    intro c d
    have hE := jb_Ejcd_comp P AH north x₀ ψ₀ s hi h hCg hC0 hB0 hB j c d
    have hGl : ∀ c a, ‖((ucoordCLM c).comp (ContinuousLinearMap.apply ℝ C2 (e4 a)) : (E4 →L[ℝ] C2) →L[ℝ] ℝ)‖ *
        Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ) ≤ G := fun c a ↦ by
      calc _ ≤ LLconst * Cg * M * ρ := by gcongr; exact LLconst_G c a
        _ = G := rfl
    have hG1 := (jb_Gca P AH north x₀ ψ₀ s hi h hCg hC0 c a).mono le_rfl (hGl c a)
    have hG2 := (jb_Gca P AH north x₀ ψ₀ s hi h hCg hC0 d b).mono le_rfl (hGl d b)
    have p1 := JB.bilin (n := 3) isOpen_ball hcE0 hG0 (ContinuousLinearMap.mul ℝ ℝ) hE hG1
    have p2 := JB.bilin (n := 3) isOpen_ball (by positivity) hG0 (ContinuousLinearMap.mul ℝ ℝ) p1 hG2
    refine p2.congr isOpen_ball (fun w _ ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply']
  have hsum := jb_finset_sum isOpen_ball (Finset.univ : Finset (Fin 4))
    (fun c w ↦ ∑ d : Fin 4, Ejcd AH j c d (ghF P north x₀ ψ₀ s w) * Gca P north x₀ ψ₀ s c a w *
      Gca P north x₀ ψ₀ s d b w) (fun _ ↦ ∑ _d : Fin 4, BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G)
    (fun c _ ↦ jb_finset_sum isOpen_ball (Finset.univ : Finset (Fin 4)) _ (fun _ ↦ BM * 2 ^ 3 * (BM * 2 ^ 3 * cE * G) * G)
      (fun d _ ↦ hterm c d))
  refine (hsum.mono le_rfl ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  apply le_of_eq
  ring

theorem error_universal_r (Cg B cc LL : ℝ) (hC0 : 0 ≤ Cg) (hB0 : 0 ≤ B) (hLL : 0 ≤ LL) :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ r κ : ℝ, 1 ≤ r → 0 < κ → κ ≤ r / 8 →
      (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) *
        (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 *
        (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2 ≤ K1 * (r ^ 20 * Real.exp (-cc * (7 / 8 * r))) := by
  refine ⟨6 * B * (Cg + 1) ^ 3 * (LL * Cg) ^ 2, by positivity, fun r κ hr hκ hκr ↦ ?_⟩
  have hr0 : 0 < r := by linarith
  have hmax : max 1 κ ≤ r := max_le hr (by linarith)
  have hmax1 : 1 ≤ max 1 κ := le_max_left _ _
  have hρ := rpow_half_le r hr
  have hρ0 : 0 ≤ r ^ (1 / 2 : ℝ) := by positivity
  have hM3 : (max 1 κ) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by linarith) hmax 3
  have hd : Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ Cg * r ^ 4 := by
    calc Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ Cg * r ^ 3 * r := by gcongr
      _ = Cg * r ^ 4 := by ring
  have hmx : max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1 ≤ (Cg + 1) * r ^ 4 := by
    refine max_le (hd.trans (by nlinarith [pow_pos hr0 4])) ?_
    have : 1 ≤ r ^ 4 := one_le_pow₀ hr
    nlinarith
  have hmx0 : 0 ≤ max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1 := (zero_le_one).trans (le_max_right _ _)
  have h1 : (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 ≤ ((Cg + 1) * r ^ 4) ^ 3 :=
    pow_le_pow_left₀ hmx0 hmx 3
  have hG : LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ LL * Cg * r ^ 4 := by
    calc LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) ≤ LL * Cg * r ^ 3 * r := by gcongr
      _ = LL * Cg * r ^ 4 := by ring
  have hG0 : 0 ≤ LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ) := by positivity
  have h2 : (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2 ≤ (LL * Cg * r ^ 4) ^ 2 := pow_le_pow_left₀ hG0 hG 2
  have hE : 0 ≤ Real.exp (-cc * (7 / 8 * r)) := (Real.exp_pos _).le
  calc (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) *
        (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 * (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2
      ≤ (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) * (((Cg + 1) * r ^ 4) ^ 3) *
        ((LL * Cg * r ^ 4) ^ 2) := by gcongr
    _ = 6 * B * (Cg + 1) ^ 3 * (LL * Cg) ^ 2 * (r ^ 20 * Real.exp (-cc * (7 / 8 * r))) := by
        simp [Nat.factorial]; ring

theorem error_small (Cg B cc LL η : ℝ) (hC0 : 0 ≤ Cg) (hB0 : 0 ≤ B) (hcc : 0 < cc) (hLL : 0 ≤ LL) (hη : 0 < η) :
    ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r κ : ℝ, R₀ ≤ r → 0 < κ → κ ≤ r / 8 →
      (Nat.factorial 3 : ℝ) * (B * Real.exp (-cc * (7 / 8 * r))) *
        (max (Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) 1) ^ 3 *
        (LL * Cg * (max 1 κ) ^ 3 * r ^ (1 / 2 : ℝ)) ^ 2 ≤ η / r ^ 2 := by
  obtain ⟨K1, hK10, hK1⟩ := error_universal_r Cg B cc LL hC0 hB0 hLL
  have ha : 0 < cc * (7 / 8) := by positivity
  obtain ⟨M, hM0, hM⟩ := exists_poly_exp (cc * (7 / 8) / 2) (by positivity) 22
  refine ⟨max 1 (2 * (K1 * M) / (cc * (7 / 8) * η)), le_max_left _ _, fun r κ hr hκ hκr ↦ ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrR : 2 * (K1 * M) / (cc * (7 / 8) * η) ≤ r := (le_max_right _ _).trans hr
  refine (hK1 r κ hr1 hκ hκr).trans ?_
  rw [le_div_iff₀ (by positivity)]
  have hMr := hM r hr0.le
  have he : Real.exp (-(cc * (7 / 8)) * r) = Real.exp (-(cc * (7 / 8) / 2) * r) * Real.exp (-(cc * (7 / 8) / 2) * r) := by
    rw [← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (-cc * (7 / 8 * r)) = Real.exp (-(cc * (7 / 8)) * r) := by congr 1; ring
  have hbound : Real.exp (-(cc * (7 / 8) / 2) * r) ≤ 1 / (1 + cc * (7 / 8) / 2 * r) := by
    rw [le_div_iff₀ (by positivity)]
    have := Real.add_one_le_exp ((cc * (7 / 8) / 2) * r)
    have h0 : Real.exp (-(cc * (7 / 8) / 2) * r) * Real.exp ((cc * (7 / 8) / 2) * r) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-(cc * (7 / 8) / 2) * r)]
  have hbound2 : 1 / (1 + cc * (7 / 8) / 2 * r) ≤ 2 / (cc * (7 / 8) * r) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hE0 : 0 ≤ Real.exp (-(cc * (7 / 8) / 2) * r) := (Real.exp_pos _).le
  rw [he2, he]
  calc K1 * (r ^ 20 * (Real.exp (-(cc * (7 / 8) / 2) * r) * Real.exp (-(cc * (7 / 8) / 2) * r))) * r ^ 2
      = K1 * ((r ^ 22 * Real.exp (-(cc * (7 / 8) / 2) * r)) * Real.exp (-(cc * (7 / 8) / 2) * r)) := by ring
    _ ≤ K1 * (M * (2 / (cc * (7 / 8) * r))) := by
        apply mul_le_mul_of_nonneg_left _ hK10
        have : r ^ 22 * Real.exp (-(cc * (7 / 8) / 2) * r) ≤ M := by
          have e3 : -(cc * (7 / 8) / 2) * r = -(cc * (7 / 8) / 2 * r) := by ring
          simpa [e3] using hMr
        calc (r ^ 22 * Real.exp (-(cc * (7 / 8) / 2) * r)) * Real.exp (-(cc * (7 / 8) / 2) * r)
            ≤ M * Real.exp (-(cc * (7 / 8) / 2) * r) := by gcongr
          _ ≤ M * (2 / (cc * (7 / 8) * r)) := by gcongr; exact hbound.trans hbound2
    _ ≤ η := by
        have h5 : 2 * (K1 * M) / (cc * (7 / 8) * η) ≤ r := hrR
        rw [div_le_iff₀ (by positivity)] at h5
        calc K1 * (M * (2 / (cc * (7 / 8) * r))) = 2 * (K1 * M) / (cc * (7 / 8) * r) := by field_simp
          _ ≤ η := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith

end Phi1RR2
end Approx
end EinsteinSmallDiameter
