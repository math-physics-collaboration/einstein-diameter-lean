import EinsteinSmallDiameter.Approx.AtlasEndRawAux8
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingCrudeAuxW4E7

/-!
# AtlasModelsCoreReadingCrudeAuxW4E8: copy of the `GHPtG`-dependent part of `AtlasEndRawAux8` for the centres
`GHPtW4` (lower radius `R₁ + 1`, scale `s ≤ g_s|x₀|/(8(R₁+2))`); declarations renamed `…G` → `…W4`.
-/

open scoped ContDiff Manifold ENNReal NNReal ComplexConjugate

open Filter Metric Bundle Topology

namespace EinsteinSmallDiameter

namespace Approx

namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux CoreFrame AHEndAux

local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- `ghF` has bounded jets on the unit ball (`‖D^k ghF‖ ≤ C κ^k √r`). -/
theorem jb_ghFW4 (P : Params) (AH : AtiyahHitchinData) (north : Bool) (x₀ : E3) (ψ₀ s hi : ℝ)
    (h : GHPtW4 P AH north x₀ s hi) {Cg : ℝ}
    (hCg : ∀ k : ℕ, k ≤ 4 → ∀ w : E4, ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (ghF P north x₀ ψ₀ s) w‖ ≤ Cg * ghκ P s ^ k * ‖x₀‖ ^ (1 / 2 : ℝ)) (hC0 : 0 ≤ Cg) :
    JB 3 (ball (0 : E4) 1) (ghF P north x₀ ψ₀ s) (Cg * (max 1 (ghκ P s)) ^ 3 * ‖x₀‖ ^ (1 / 2 : ℝ)) := by
  have h3 : ((3 : ℕ) : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := WithTop.coe_le_coe.2 (by exact_mod_cast le_top)
  have hκ := (ghκ_posG P h.1).le
  refine ⟨fun w hw ↦ ((u1_contDiffAt_ghFW4 P AH north x₀ ψ₀ s hi h w (by simpa using (mem_ball_zero_iff.1 hw).le)).of_le h3).contDiffWithinAt,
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
