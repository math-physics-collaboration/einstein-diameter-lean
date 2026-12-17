import EinsteinSmallDiameter.Existence.PairChartFactor
import EinsteinSmallDiameter.Existence.SolvInstSymbSqModel

/-!
# Backward operators, Dirac pair: injectivity of the model symbol of `𝔻̂`

`pair_symDH_injective`: at a positive `w` and `ξ ≠ 0` the symbol `x ↦ ∑ⱼ ξⱼ symDH w j x` of `𝔻̂ = (𝔻, d*)`
on `Λ¹ × Λ⁰` is injective (factor identity `pb_factor_identity`, `symAt_injective`).
-/
open Metric Set
open scoped RealInnerProductSpace
namespace EinsteinSmallDiameter
namespace Existence

local notation "V8" => EuclideanSpace ℝ (Fin 8)

/-- **Model level, Dirac pair.** -/
theorem pair_symDH_injective (w : Alt 3) (hw : IsPositive w) (ξ : Fin 7 → ℝ) (hξ : ξ ≠ 0) :
    Function.Injective (fun x : Alt 1 × Alt 0 => ∑ j, ξ j • symDH w j x) := by
  obtain ⟨symA, symB, hA, -, -, -⟩ := pcs_symbols
  let A : Fin 7 → V8 →ₗ[ℝ] V8 := fun j => (symA w j : V8 →ₗ[ℝ] V8)
  let K : Fin 7 → V8 →ₗ[ℝ] V8 := fun j => (pbMat (kEnt w (symGw w) j) : V8 →ₗ[ℝ] V8)
  have hfac : ∀ i j v, K i (A j v) + K j (A i v) = (2 * symGw w i j) • v := by
    intro i j v
    have := pb_factor_identity symA hA w hw i j
    exact congrArg (fun L : V8 →L[ℝ] V8 => L v) this
  have hq : SolvSymbSqLin.quad (symGw w) ξ ≠ 0 := (sq_symGw_quad_pos w ξ hξ).ne'
  have hinj := SolvSymbSqLin.symAt_injective A K (symGw w) hfac hq
  intro a b hab
  have e : ∀ c : Alt 1 × Alt 0, SolvSymbSqLin.symAt A ξ (pcCoord c) =
      pcCoord (∑ j, ξ j • symDH w j c) := by
    intro c
    simp only [SolvSymbSqLin.symAt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, A]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun y => ξ j • y) (hA w hw j c)
  have := @hinj (pcCoord a) (pcCoord b) (by rw [e a, e b]; exact congrArg pcCoord hab)
  exact pcCoord.injective this

end Existence
end EinsteinSmallDiameter
