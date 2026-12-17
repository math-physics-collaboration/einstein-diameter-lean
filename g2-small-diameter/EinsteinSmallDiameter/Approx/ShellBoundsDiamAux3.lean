import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Pure algebra of the band comparison `prod_coframe_band'`

`pcb_algebra`: step 4 of the plan: the quadratic forms `Σ(eⁱ)² + θ̃²` (product-frame coframe and
`θ̃ = g_sθ_model + θ_lin + A` in the end chart) and `Σλ² + g_s²g_TN` are comparable with constant `13 + 24B` when the perturbation `A`
satisfies `A² ≤ B(Σλ² + Σ(g_sdx)²)` (`B ~ C_A²`, from `gauge8_bound_weak`).
-/

namespace EinsteinSmallDiameter
namespace Approx

namespace ShellBoundsDiamAux3

lemma pcb_sq2 (x y : ℝ) : (x + y)^2 ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg (x - y)]
lemma pcb_sq3 (x y z : ℝ) : (x + y + z)^2 ≤ 3 * x^2 + 3 * y^2 + 3 * z^2 := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]
lemma pcb_cs (c : ℝ) (h : |c| ≤ 1/8) : c^2 ≤ 1/64 := by nlinarith [abs_le.mp h]

/-- Pure algebra of the band comparison (`prod_coframe_band'`, step 4): reals `a₁a₂a₃` (= `λⁱ(w)`), `d₄d₅d₆` (= `dX⁴,⁵,⁶(w)`), `s` (= `g_sθ_model(w)`),
coefficients `c₁c₂c₃`, `b₁b₂b₃` of size `≤ 1/8` (the `m̃X` terms of the product-frame lemma and `θ_lin`), `V ∈ [1/2,1]`, a perturbation `α` with
`α² ≤ B (Σa² + Σd²)`.  `Q₁ = Σeⁱ² + θ̃²`, `Q₂ = Σa² + VΣd² + s²/V`; then `Q₁ ≤ (13+6B)Q₂` and `Q₂ ≤ (12+24B)Q₁`. -/
theorem pcb_algebra (a1 a2 a3 d4 d5 d6 s c1 c2 c3 b1 b2 b3 V α B : ℝ)
    (hc1 : |c1| ≤ 1/8) (hc2 : |c2| ≤ 1/8) (hc3 : |c3| ≤ 1/8)
    (hb1 : |b1| ≤ 1/8) (hb2 : |b2| ≤ 1/8) (hb3 : |b3| ≤ 1/8)
    (hV1 : 1/2 ≤ V) (hV2 : V ≤ 1) (hB : 0 ≤ B)
    (hα : α ^ 2 ≤ B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2)) :
    ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 +
        (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2) ≤
      (13 + 6 * B) * (a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V) ∧
    (a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V) ≤
      (12 + 24 * B) * ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 +
        (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2) := by
  have hV0 : 0 < V := by linarith
  have c1s := pcb_cs c1 hc1
  have c2s := pcb_cs c2 hc2
  have c3s := pcb_cs c3 hc3
  have b1s := pcb_cs b1 hb1
  have b2s := pcb_cs b2 hb2
  have b3s := pcb_cs b3 hb3
  have p1 : 0 ≤ a1^2 := sq_nonneg _
  have p2 : 0 ≤ a2^2 := sq_nonneg _
  have p3 : 0 ≤ a3^2 := sq_nonneg _
  have p4 : 0 ≤ d4^2 := sq_nonneg _
  have p5 : 0 ≤ d5^2 := sq_nonneg _
  have p6 : 0 ≤ d6^2 := sq_nonneg _
  have e1 : c1^2 * d5^2 ≤ 1/64 * d5^2 := mul_le_mul_of_nonneg_right c1s p5
  have e2 : c2^2 * a2^2 ≤ 1/64 * a2^2 := mul_le_mul_of_nonneg_right c2s p2
  have e3 : c3^2 * a3^2 ≤ 1/64 * a3^2 := mul_le_mul_of_nonneg_right c3s p3
  have f1 : b1^2 * a1^2 ≤ 1/64 * a1^2 := mul_le_mul_of_nonneg_right b1s p1
  have f2 : b2^2 * a2^2 ≤ 1/64 * a2^2 := mul_le_mul_of_nonneg_right b2s p2
  have f3 : b3^2 * a3^2 ≤ 1/64 * a3^2 := mul_le_mul_of_nonneg_right b3s p3
  have q1 := pcb_sq2 a1 (-(c1 * d5))
  have q1' := pcb_sq2 (a1 - c1 * d5) (c1 * d5)
  have q2 := pcb_sq3 d6 (c2 * a2) (c3 * a3)
  have q2' := pcb_sq3 (d6 + c2 * a2 + c3 * a3) (-(c2 * a2)) (-(c3 * a3))
  have q3 := pcb_sq3 (b1 * a1) (b2 * a2) (b3 * a3)
  have hSe_le : (a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 ≤
      4 * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) := by
    have : (a1 - c1 * d5)^2 ≤ 2 * a1^2 + 2 * (c1^2 * d5^2) := by
      have := pcb_sq2 a1 (-(c1 * d5)); linarith
    have h2 : (d6 + c2 * a2 + c3 * a3)^2 ≤ 3 * d6^2 + 3 * (c2^2 * a2^2) + 3 * (c3^2 * a3^2) := by
      have := pcb_sq3 d6 (c2 * a2) (c3 * a3); linarith
    linarith
  have hS_le : a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2 ≤
      4 * ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2) := by
    have h1 : a1^2 ≤ 2 * (a1 - c1 * d5)^2 + 2 * (c1^2 * d5^2) := by
      have := pcb_sq2 (a1 - c1 * d5) (c1 * d5); linarith
    have h2 : d6^2 ≤ 3 * (d6 + c2 * a2 + c3 * a3)^2 + 3 * (c2^2 * a2^2) + 3 * (c3^2 * a3^2) := by
      have := pcb_sq3 (d6 + c2 * a2 + c3 * a3) (-(c2 * a2)) (-(c3 * a3)); linarith
    linarith
  have hba : (b1 * a1 + b2 * a2 + b3 * a3)^2 ≤ (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 21 := by
    linarith
  have hth_le : (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 ≤ 3 * s^2 +
      (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 7 + 3 * (B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2)) := by
    have := pcb_sq3 s (b1 * a1 + b2 * a2 + b3 * a3) α
    have e : s + b1 * a1 + b2 * a2 + b3 * a3 + α = s + (b1 * a1 + b2 * a2 + b3 * a3) + α := by ring
    rw [e]; linarith
  have hs_le : s^2 ≤ 3 * (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 +
      (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 7 + 3 * (B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2)) := by
    have := pcb_sq3 (s + b1 * a1 + b2 * a2 + b3 * a3 + α) (-(b1 * a1 + b2 * a2 + b3 * a3)) (-α)
    have e : s = (s + b1 * a1 + b2 * a2 + b3 * a3 + α) + (-(b1 * a1 + b2 * a2 + b3 * a3)) + (-α) := by ring
    rw [e]; linarith
  have hQ2a : (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) / 2 ≤
      a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V := by
    have : 0 ≤ s^2 / V := by positivity
    linarith [mul_le_mul_of_nonneg_right hV1 (by positivity : 0 ≤ d4^2 + d5^2 + d6^2)]
  have hQ2b : s^2 ≤ s^2 / V := by
    rw [le_div_iff₀ hV0]; exact mul_le_of_le_one_right (sq_nonneg s) hV2
  have hQ2c : a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V ≤
      (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) + 2 * s^2 := by
    have : s^2 / V ≤ 2 * s^2 := by
      rw [div_le_iff₀ hV0]; linarith [mul_le_mul_of_nonneg_left hV1 (sq_nonneg s)]
    linarith [mul_le_mul_of_nonneg_right hV2 (by positivity : 0 ≤ d4^2 + d5^2 + d6^2)]
  have hBS : 0 ≤ B * (a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2) := mul_nonneg hB (by positivity)
  have hSd : 0 ≤ a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2 := by positivity
  have hth0 := sq_nonneg (s + b1 * a1 + b2 * a2 + b3 * a3 + α)
  have hQ2d : s^2 ≤ a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V := by
    have : 0 ≤ V * (d4^2 + d5^2 + d6^2) := by positivity
    linarith
  have hBa := mul_le_mul_of_nonneg_left (hQ2a) hB
  have hBb := mul_le_mul_of_nonneg_left hS_le hB
  have hBt : 0 ≤ B * (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 := mul_nonneg hB hth0
  have hBe : 0 ≤ B * ((a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2) :=
    mul_nonneg hB (by positivity)
  generalize a1^2 + a2^2 + a3^2 + d4^2 + d5^2 + d6^2 = S at *
  generalize (a1 - c1 * d5)^2 + a2^2 + a3^2 + d4^2 + d5^2 + (d6 + c2 * a2 + c3 * a3)^2 = Se at *
  generalize (s + b1 * a1 + b2 * a2 + b3 * a3 + α)^2 = th at *
  generalize a1^2 + a2^2 + a3^2 + V * (d4^2 + d5^2 + d6^2) + s^2 / V = Q2 at *
  generalize s^2 / V = sV at *
  generalize s^2 = s2 at *
  constructor
  · linarith
  · linarith

end ShellBoundsDiamAux3
end Approx
end EinsteinSmallDiameter
