import EinsteinSmallDiameter.Approx.AtlasEndRawAux11
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E10

/-!
# AtlasModelsCoreReadingCrudeAuxW4E11: copy of the `GHPtG`-dependent part of `AtlasEndRawAux11` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

theorem jb_Ejcd_compW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {Cg B : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg)
    (hB0 : 0 ≤ B) (hB : ∀ (j : Fin 3) (c d : Fin 4), ∀ k ≤ 3, ∀ z : C2,
      AH.R₁ < sqNorm z → ‖iteratedFDeriv ℝ k (EjcdG AH j c d) z‖ ≤ B * Real.exp (-AH.c * sqNorm z))
    (j : Fin 3) (c d : Fin 4) :
    JB 3 (ball (0 : E4) 1) (fun w ↦ EjcdG AH j c d (ghF P north x₀ ψ₀ s w))
      ((Nat.factorial 3 : ℝ) * (B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖))) *
        (max (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) 1) ^ 3) := by
  have hR := AH.two_lt_R₁
  have hr := h.2.1.1
  have hopen : IsOpen {z : C2 | AH.R₁ < sqNorm z} := isOpen_lt continuous_const sqNorm_cont
  have hmaps : Set.MapsTo (ghF P north x₀ ψ₀ s) (ball (0 : E4) 1) {z : C2 | AH.R₁ < sqNorm z} := by
    intro w hw
    have := (ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h (by simpa using (mem_ball_zero_iff.1 hw).le)).1
    have := (w4_sqNorm ψ₀ h w (by linarith [(mem_ball_zero_iff.1 hw)])).1
    exact (by linarith : AH.R₁ < sqNorm (ghF P north x₀ ψ₀ s w))
  have hexp : ∀ w ∈ ball (0 : E4) 1, ∀ k ≤ 3,
      ‖iteratedFDeriv ℝ k (EjcdG AH j c d) (ghF P north x₀ ψ₀ s w)‖ ≤ B * Real.exp (-AH.c * (7 / 8 * ‖x₀‖)) := by
    intro w hw k hk
    have hw1 : ‖w‖ ≤ 1 := by simpa using (mem_ball_zero_iff.1 hw).le
    have ht := (ghF_sqNorm_boundsW4 P AH north x₀ ψ₀ s hi h hw1).1
    refine (hB j c d k hk _ (hmaps hw)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hB0
    apply Real.exp_le_exp.2
    have := AH.c_pos
    nlinarith
  exact JB.comp (n := 3) isOpen_ball hopen (Ejcd_smoothG AH j c d) (jb_ghFW4 P AH north x₀ ψ₀ s hi h hCg hC0) hmaps
    (mul_nonneg hB0 (Real.exp_pos _).le) hexp


end Phi1RR2

end Approx

end EinsteinSmallDiameter
