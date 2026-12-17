import EinsteinSmallDiameter.AHL2.Defs
import EinsteinSmallDiameter.AHL2.GroupLeavesGR3Aux1
import EinsteinSmallDiameter.AHL2.GroupLeavesGR1Aux1

/-!
# Lemmas GR: facts about the explicit lifts `Ls` and the rotations `rotSO3` (no manifold)

All statements are about explicit functions on `ℂ²` and `SO(3)` (`Construction/AtiyahHitchin.lean`,
`AHClassical/Defs.lean`, `AHL2/Defs.lean`).

`Ls j s z = cos(s/2) z + 2 sin(s/2) Xgen j z`; in coordinates
`Ls 2 s (z₁, z₂) = (e^{is/2} z₁, e^{−is/2} z₂)`, `Ls 1 s (z₁, z₂) = (c z₁ + s' z₂, −s' z₁ + c z₂)` with
`c = cos(s/2)`, `s' = sin(s/2)`.
-/

open scoped ComplexConjugate

namespace EinsteinSmallDiameter.AHL2.GroupLeaves

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction
  EinsteinSmallDiameter.Construction.AHEndModel

/-- **Lemma GR1.** The rotations about one axis form a one-parameter group:
`rotSO3 j (a + b) = rotSO3 j a * rotSO3 j b`. Route: `Subtype.ext`, `Matrix.ext`, `fin_cases` on `j` and
on the entries, `Real.cos_add`, `Real.sin_add`, `Matrix.mul_apply`, `Fin.sum_univ_three`, `ring`.
Test: classical (addition formulas); `rotAxis` is the matrix of `Construction/AtiyahHitchin.lean`. -/
theorem rotSO3_add (j : Fin 3) (a b : ℝ) : rotSO3 j (a + b) = rotSO3 j a * rotSO3 j b := by
  exact GroupLeavesGR1Aux1.rotSO3_add j a b

/-- **Lemma GR2.** `Ls j s` is invertible with inverse `Ls j (−s)`: `Ls j s (Ls j (−s) z) = z`.
Route: `Xgen j (Xgen j z) = −z/4` (componentwise, `Complex.I_mul_I`), linearity of `Xgen j`,
`cos² + sin² = 1`. -/
theorem Ls_neg (j : Fin 3) (s : ℝ) (z : C2) : Ls j s (Ls j (-s) z) = z := by
  exact GroupLeavesGR1Aux1.Ls_neg j s z

/-- **Lemma GR3 (Euler angles on the sphere).** Every `z ≠ 0` is `Ls 2 s₁ (Ls 1 s₂ (Ls 2 s₃ z₀))` with
`z₀ = (√|z|², 0)`. Route: write `z₁ = |z₁| e^{iφ₁}`, `−z₂ = |z₂| e^{iφ₂}` (`Complex.abs_mul_exp_arg_mul_I`),
take `s₂/2 = arccos(|z₁|/√t)` (so `sin(s₂/2) = |z₂|/√t`), `s₁ = φ₁ − φ₂`, `s₃ = φ₁ + φ₂`; then
`Ls 2 s₁ (Ls 1 s₂ (Ls 2 s₃ (a, 0))) = (e^{i(s₁+s₃)/2} cos(s₂/2) a, −e^{i(s₃−s₁)/2} sin(s₂/2) a)`. -/
theorem euler_point {z : C2} (hz : 0 < sqNorm z) :
    ∃ s₁ s₂ s₃ : ℝ, Ls 2 s₁ (Ls 1 s₂ (Ls 2 s₃ (zSlice (sqNorm z)))) = z := by
  exact GroupLeavesGR3Aux1.euler hz

/-- **Lemma GR4 (the slice relations).** At `z₀ = (√t, 0)`: `Ls 2 π z₀ = i z₀`, `Ls 1 π z₀ = i² J z₀`, and the
involutions `T₁ = i⁻¹ ∘ Ls 2 π`, `T₂ = (i²J)⁻¹ ∘ Ls 1 π`, written without inverses:
`i T₁ v = Ls 2 π v`, `i² J (T₂ v) = Ls 1 π v`. Route: `Real.cos_pi_div_two`, `Real.sin_pi_div_two`,
`Prod.ext`, `Complex.ext` and `simp` with `Jq`, `EndModel.J`, `T1`, `T2`, `Xgen`. -/
theorem slice_relations (t : ℝ) (v : C2) :
    Ls 2 Real.pi (zSlice t) = Complex.I • zSlice t ∧
      Ls 1 Real.pi (zSlice t) = Complex.I ^ 2 • Jq (zSlice t) ∧
      Complex.I • T1 v = Ls 2 Real.pi v ∧ Complex.I ^ 2 • Jq (T2 v) = Ls 1 Real.pi v := by
  exact GroupLeavesGR1Aux1.slice_relations t v

end EinsteinSmallDiameter.AHL2.GroupLeaves
