import EinsteinSmallDiameter.Approx.ExtGammaMatchAux4
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux5
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux6
import EinsteinSmallDiameter.Approx.ExtGammaMatchAux7

/-!
# `ExtGammaMatchAux8`: `endPsiDiff_exact`

`d β_j = a_j − a_{j+1}` (`j = 0, 1`) on `ℂ²` from the frame-triple identities of `ExtGammaMatchAux4–7` and `alt3_eq_zero`
(a 3-form on `ℂ²` vanishing on the sorted triples of the frame vanishes), then `d β_Ψ = −4(2dβ₀ + dβ₁) = Ψ_P − Ψ_L`, and the
pull-back by `snd` (`extDeriv_endBetaPsi`, `endPsiP_eq`, `endPsiL_eq`).  Final statement: `endPsiDiff_exact_X2`
(= `ExtGammaSkel.endPsiDiff_exact`).
-/

open scoped ContDiff ComplexConjugate
namespace EinsteinSmallDiameter
namespace Approx
namespace ExtGammaMatch
open Construction Nil AHEndModel EndDefs AHEndAux

set_option maxHeartbeats 800000 in
theorem d_b2_eq (j : Fin 3) (hj : j = 0 ∨ j = 1) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun y => b2 j y) z = aC j z - aC (j + 1) z := by
  have h0 : sqNorm z ≠ 0 := by linarith
  have key : extDeriv (fun y => b2 j y) z - (aC j z - aC (j + 1) z) = 0 := by
    refine alt3_eq_zero _ (fun p => Fv p z) (frame_indep z h0) ?_ ?_ ?_ ?_
    · rcases hj with rfl | rfl
      · exact trip_0_012 z hz
      · exact trip_1_012 z hz
    · rcases hj with rfl | rfl
      · exact trip_0_013 z hz
      · exact trip_1_013 z hz
    · rcases hj with rfl | rfl
      · exact trip_0_023 z hz
      · exact trip_1_023 z hz
    · rcases hj with rfl | rfl
      · exact trip_0_123 z hz
      · exact trip_1_123 z hz
  exact sub_eq_zero.mp key

theorem extDeriv_bt (z : C2) (hz : 2 < sqNorm z) : extDeriv bt z = psiP2 z - psiL2 z := by
  have h0b := differentiableAt_b2 0 z hz
  have h1b := differentiableAt_b2 1 z hz
  have hbt : bt = (-4 : ℝ) • ((2 : ℝ) • (fun y => b2 0 y) + (fun y => b2 1 y)) := by
    funext y; rfl
  have e : extDeriv bt z = (-4 : ℝ) • ((2 : ℝ) • extDeriv (fun y => b2 0 y) z + extDeriv (fun y => b2 1 y) z) := by
    rw [hbt, extDeriv_smul, extDeriv_add (h0b.const_smul (2 : ℝ)) h1b, extDeriv_smul]
  rw [e, d_b2_eq 0 (Or.inl rfl) z hz, d_b2_eq 1 (Or.inr rfl) z hz]
  unfold psiP2 psiL2
  ext v
  simp
  ring

/-- **`endPsiDiff_exact` (X2).** `d β_Ψ = Ψ_P − Ψ_L` for the Taub–NUT model of the end. -/
theorem endPsiDiff_exact_X2 (n : E3) (z : C2) (hz : 2 < sqNorm z) :
    extDeriv (fun q : W ↦ endBetaPsi q.2) (n, z) = endPsiP z - endPsiL z := by
  rw [extDeriv_endBetaPsi n z hz, extDeriv_bt z hz, endPsiP_eq z hz, endPsiL_eq z hz]
  ext v
  simp

end ExtGammaMatch
end Approx
end EinsteinSmallDiameter
