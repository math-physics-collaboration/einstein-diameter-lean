import EinsteinSmallDiameter.Approx.Phi1RefReadingAux8
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux3

/-!
# Phi1RefReadingAux12: constants uniform over the finite atlas of the compact part
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric Bundle

namespace EinsteinSmallDiameter
namespace Approx
namespace Phi1RR2

open Construction Existence Nil AHEndModel Models ShellReduceAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

/-- jets of the readings `Ycf` of a smooth `Y`-form, uniformly over the finite atlas `D`, the centres `a` and the
dilations `0 < κ ≤ ρ0/2`. -/
theorem exists_ycf_bound (AH : AtiyahHitchinData) (D : CptData AH (2 * AH.R₁)) {k : ℕ}
    {om : TauCeti.RoughForm 𝓘₄ AH.Y ℝ k} (hom : TauCeti.IsSmoothForm 𝓘₄ ∞ om) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ∈ D.S, ∀ a ∈ ball (atlasC AH i) (atlasρ AH i), ∀ κ : ℝ, 0 < κ → κ ≤ D.ρ0 / 2 →
      JB 3 (ball (0 : E7) 1) (Ycf AH i om a κ) C := by
  classical
  choose C hC0 hC using fun i : AH.Y ↦ ycoef_jb AH i hom
  refine ⟨∑ i ∈ D.S, C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i hi a ha κ hκ hκl ↦ ?_⟩
  have := hC i a ha κ hκ (hκl.trans (by linarith [D.ρ0_le i hi]))
  exact this.mono le_rfl (Finset.single_le_sum (f := C) (fun j _ ↦ hC0 j) hi)

/-- a uniform lower bound of the metric of `Y` in the charts of the finite atlas. -/
theorem exists_ymetric (AH : AtiyahHitchinData) (D : CptData AH (2 * AH.R₁)) :
    ∃ m : ℝ, 0 < m ∧ ∀ i ∈ D.S, ∀ b ∈ closedBall (atlasC AH i) (3 / 2 * atlasρ AH i), ∀ u : E4,
      m * ‖u‖ ^ 2 ≤ ‖(mfderiv 𝓘₄ 𝓘₄ (atlasχ AH i) b) u‖ ^ 2 := by
  classical
  choose m hm0 hm using fun i : AH.Y ↦ ymetric_lower AH i
  have hsum : 0 ≤ ∑ j ∈ D.S, (m j)⁻¹ := Finset.sum_nonneg fun j _ ↦ (inv_pos.2 (hm0 j)).le
  refine ⟨(1 + ∑ j ∈ D.S, (m j)⁻¹)⁻¹, inv_pos.2 (by linarith), fun i hi b hb u ↦ ?_⟩
  have h1 : (1 + ∑ j ∈ D.S, (m j)⁻¹)⁻¹ ≤ m i := by
    rw [inv_le_comm₀ (by linarith) (hm0 i)]
    have := Finset.single_le_sum (f := fun j ↦ (m j)⁻¹) (fun j _ ↦ (inv_pos.2 (hm0 j)).le) hi
    linarith
  exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans (hm i _ hb u)

end Phi1RR2
end Approx
end EinsteinSmallDiameter
