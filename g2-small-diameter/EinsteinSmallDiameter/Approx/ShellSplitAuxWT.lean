import EinsteinSmallDiameter.Construction.AtiyahHitchinEndAuxModel
open scoped ContDiff ComplexConjugate
/-!
# Helpers of `ShellSplit.exists_WTNY`: invariance of the Taub–NUT triple `W^TN` under the
deck transformations `z ↦ iz` and `z ↦ Jz` of `endMap` (explicit coordinate algebra).
-/

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellWT
open Construction AHEndModel AHEndAux

/-- multiplication by `i` on `ℂ²`. -/
def iMul (z : C2) : C2 := (Complex.I * z.1, Complex.I * z.2)

theorem sqNorm_iMul (z : C2) : sqNorm (iMul z) = sqNorm z := by
  simp [sqNorm, iMul, Complex.normSq_mul]

theorem sqNorm_J (z : C2) : sqNorm (Jq z) = sqNorm z := by
  simp [sqNorm, Jq, EndModel.J, Complex.normSq_neg, Complex.normSq_conj]; ring

theorem theta_iMul (z w : C2) : theta (iMul z) (iMul w) = theta z w := by
  simp only [theta, sqNorm_iMul]
  congr 2
  simp [iMul]

theorem theta_J (z w : C2) : theta (Jq z) (Jq w) = - theta z w := by
  simp only [theta, sqNorm_J]
  have : (conj (Jq z).1 * (Jq w).1 + conj (Jq z).2 * (Jq w).2).im = -(conj z.1 * w.1 + conj z.2 * w.2).im := by
    simp [Jq, EndModel.J]
    ring
  rw [this]; ring

theorem dx_iMul (j : Fin 3) (z v : C2) : dx j (iMul z) (iMul v) = dx j z v := by
  fin_cases j
  · simp [dx_zero, iMul]; ring
  · simp [dx_one, iMul]; ring
  · simp [dx_two, iMul]; ring

theorem dx_J (j : Fin 3) (z v : C2) : dx j (Jq z) (Jq v) = - dx j z v := by
  fin_cases j
  · simp [dx_zero, Jq, EndModel.J]; ring
  · simp [dx_one, Jq, EndModel.J]; ring
  · simp [dx_two, Jq, EndModel.J]; ring

theorem WTN_iMul (j : Fin 3) (z v w : C2) : WTN j (iMul z) (iMul v) (iMul w) = WTN j z v w := by
  simp only [WTN, Vfun, sqNorm_iMul, theta_iMul, dx_iMul]

theorem WTN_J (j : Fin 3) (z v w : C2) : WTN j (Jq z) (Jq v) (Jq w) = WTN j z v w := by
  simp only [WTN, Vfun, sqNorm_J, theta_J, dx_J]; ring
end ShellWT
end Approx
end EinsteinSmallDiameter
