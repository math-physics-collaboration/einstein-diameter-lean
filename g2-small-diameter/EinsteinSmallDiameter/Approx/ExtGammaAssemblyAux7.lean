import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux5
import EinsteinSmallDiameter.Approx.ExtGammaAssemblyAux6

/-!
# `ExtGammaAssemblyAux7`: family fact `ε ≤ 1/3` for `N ≥ 2` (used to wire `gammaCore_readU`, `dGammaCore_readU`, `DW_readU`)
-/

open scoped ContDiff Manifold ENNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace X6

open Construction Existence Nil AHEndModel Models
open EndDefs

/-- Along the family `ε = g_s/L_T = 3/(2π(N+N₁)) ≤ 1/3` for `N ≥ 2`. -/
theorem fam_eps_X6 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Scales.ε (Is N).P ≤ 1 / 3 := by
  obtain ⟨N₁, hN₁⟩ := hI.L2_sq
  refine ⟨2, fun N hN ↦ ?_⟩
  set P := (Is N).P with hP
  have hLT := P.LT_pos
  have hL2 := P.L2_pos
  have hL3 : P.L3 = P.L2 := (hI.L2_eq_L3 N).symm
  have hn : (2 : ℝ) ≤ ((N + N₁ : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ N + N₁)
  set n : ℝ := ((N + N₁ : ℕ) : ℝ) with hnn
  have hnpos : 0 < n := by linarith
  have hmt : Scales.mt P = P.LT / (2 * P.L2 ^ 2) := by
    unfold Scales.mt; rw [hL3]; ring
  have hsq : P.L2 ^ 2 = 5 / 3 * n * P.LT ^ 2 := hN₁ N
  have hgs : P.gs = 3 * P.LT / (2 * Real.pi * n) := by
    rw [hI.gs_eq N, hmt, hsq]
    have := Real.pi_pos
    field_simp
    ring
  unfold Scales.ε
  rw [hgs]
  have : 3 * P.LT / (2 * Real.pi * n) / P.LT = 3 / (2 * Real.pi * n) := by field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [Real.pi_gt_three, hn]

end X6
end Approx
end EinsteinSmallDiameter
