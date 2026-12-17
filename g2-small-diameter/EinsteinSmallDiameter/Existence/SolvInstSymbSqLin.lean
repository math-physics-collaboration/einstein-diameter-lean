import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
open scoped BigOperators

/-!
# Square-ization, linear algebra (items 5-6)

Pure linear algebra behind the symbol bookkeeping: from the polarised
factor identity `Kᵢ Aⱼ + Kⱼ Aᵢ = 2 Gᵢⱼ id` (model: `symKw_factor`) to `K(ξ) A(ξ) = (ξᵀGξ) id`,
injectivity of `A(ξ)` and bijectivity of the square composite.
-/
namespace EinsteinSmallDiameter
namespace Existence
namespace SolvSymbSqLin

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {ι : Type*} [Fintype ι]

/-- Symbol at a covector `ξ`: `A(ξ) = ∑ⱼ ξⱼ Aⱼ`. -/
def symAt (A : ι → V →ₗ[ℝ] W) (ξ : ι → ℝ) : V →ₗ[ℝ] W := ∑ j, ξ j • A j

/-- The quadratic form `ξᵀ G ξ`. -/
def quad (G : ι → ι → ℝ) (ξ : ι → ℝ) : ℝ := ∑ i, ∑ j, G i j * ξ i * ξ j

/-- **Factor identity at a covector.** If `Kᵢ Aⱼ + Kⱼ Aᵢ = 2 Gᵢⱼ id`, then
`K(ξ) A(ξ) = (ξᵀGξ) id`. -/
theorem symAt_comp_symAt (A : ι → V →ₗ[ℝ] W) (K : ι → W →ₗ[ℝ] V) (G : ι → ι → ℝ)
    (h : ∀ i j v, K i (A j v) + K j (A i v) = (2 * G i j) • v) (ξ : ι → ℝ) (v : V) :
    symAt K ξ (symAt A ξ v) = quad G ξ • v := by
  have h1 : symAt K ξ (symAt A ξ v) = ∑ i, ∑ j, (ξ i * ξ j) • K i (A j v) := by
    simp only [symAt, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (ξ j) (ξ i)]
  have h2 : ∑ i, ∑ j, (ξ i * ξ j) • K i (A j v) = ∑ i, ∑ j, (ξ i * ξ j) • K j (A i v) := by
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (ξ j) (ξ i)]
  have h3 : (2 : ℝ) • ∑ i, ∑ j, (ξ i * ξ j) • K i (A j v) =
      ∑ i, ∑ j, (ξ i * ξ j) • ((2 * G i j) • v) := by
    rw [two_smul ℝ]
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add, h i j v]
  have h4 : ∑ i, ∑ j, (ξ i * ξ j) • ((2 * G i j) • v) = ((2 : ℝ) * quad G ξ) • v := by
    have e1 : ∑ i, ∑ j, (ξ i * ξ j) • ((2 * G i j) • v) =
        (∑ i, ∑ j, (ξ i * ξ j) * (2 * G i j)) • v := by
      simp only [smul_smul, Finset.sum_smul]
    rw [e1]
    congr 1
    simp only [quad, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have h5 : (2 : ℝ) • (∑ i, ∑ j, (ξ i * ξ j) • K i (A j v)) = (2 : ℝ) • (quad G ξ • v) := by
    rw [h3, h4, smul_smul]
  rw [h1]
  exact smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) h5

/-- **Injectivity of the symbol.** If `Kᵢ Aⱼ + Kⱼ Aᵢ = 2 Gᵢⱼ id` and `ξᵀGξ ≠ 0` then `A(ξ)` is injective
with left inverse `(ξᵀGξ)⁻¹ K(ξ)`. -/
theorem symAt_injective (A : ι → V →ₗ[ℝ] W) (K : ι → W →ₗ[ℝ] V) (G : ι → ι → ℝ)
    (h : ∀ i j v, K i (A j v) + K j (A i v) = (2 * G i j) • v) {ξ : ι → ℝ}
    (hξ : quad G ξ ≠ 0) : Function.Injective (symAt A ξ) := by
  intro v v' hv
  have := symAt_comp_symAt A K G h ξ (v - v')
  rw [map_sub, hv, sub_self, map_zero] at this
  have h0 : quad G ξ • (v - v') = 0 := this.symm
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact absurd h1 hξ
  · exact sub_eq_zero.1 h1

/-- **Square case:** if `V = W`-sized (`K(ξ)A(ξ) = q id` with `q ≠ 0`) then `K(ξ)A(ξ)` is bijective. -/
theorem symAt_comp_bijective (A : ι → V →ₗ[ℝ] W) (K : ι → W →ₗ[ℝ] V) (G : ι → ι → ℝ)
    (h : ∀ i j v, K i (A j v) + K j (A i v) = (2 * G i j) • v) {ξ : ι → ℝ}
    (hξ : quad G ξ ≠ 0) : Function.Bijective (symAt K ξ ∘ₗ symAt A ξ) := by
  have e : symAt K ξ ∘ₗ symAt A ξ = quad G ξ • LinearMap.id := by
    ext v; exact symAt_comp_symAt A K G h ξ v
  rw [e]
  refine ⟨fun a b hab => ?_, fun b => ⟨(quad G ξ)⁻¹ • b, ?_⟩⟩
  · simpa [hξ] using hab
  · simp [hξ]

section TestSide

variable {V D Y₁ Y₂ Y₃ : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [AddCommGroup D] [Module ℝ D] [TopologicalSpace D] [IsTopologicalAddGroup D] [ContinuousConstSMul ℝ D]
  [AddCommGroup Y₁] [Module ℝ Y₁] [TopologicalSpace Y₁]
  [AddCommGroup Y₂] [Module ℝ Y₂] [TopologicalSpace Y₂]
  [AddCommGroup Y₃] [Module ℝ Y₃] [TopologicalSpace Y₃]

/-- **Symbol of the squared test-side operator (three terms).** If the test-side symbols are
`σ(Pₖ) ψ = -(ψ ∘ Aₖ)` (the transpose of the primal symbol `Aₖ`, `ExplT.symb_eq`) and
`σ(Bₖ) χ = -(χ ∘ Kₖ)`, and `∑ Kₖ Aₖ = q • id` on the primal fibre, then
`∑ σ(Pₖ) σ(Bₖ) = q • id` on the test fibre `V →L D`; in particular it is bijective for `q ≠ 0`. -/
theorem sum_symbol_eq_smul
    (A₁ : V →L[ℝ] Y₁) (A₂ : V →L[ℝ] Y₂) (A₃ : V →L[ℝ] Y₃)
    (K₁ : Y₁ →L[ℝ] V) (K₂ : Y₂ →L[ℝ] V) (K₃ : Y₃ →L[ℝ] V) (q : ℝ)
    (hK : ∀ v, K₁ (A₁ v) + K₂ (A₂ v) + K₃ (A₃ v) = q • v)
    (SP₁ : (Y₁ →L[ℝ] D) →ₗ[ℝ] (V →L[ℝ] D)) (SP₂ : (Y₂ →L[ℝ] D) →ₗ[ℝ] (V →L[ℝ] D))
    (SP₃ : (Y₃ →L[ℝ] D) →ₗ[ℝ] (V →L[ℝ] D))
    (SB₁ : (V →L[ℝ] D) →ₗ[ℝ] (Y₁ →L[ℝ] D)) (SB₂ : (V →L[ℝ] D) →ₗ[ℝ] (Y₂ →L[ℝ] D))
    (SB₃ : (V →L[ℝ] D) →ₗ[ℝ] (Y₃ →L[ℝ] D))
    (hP₁ : ∀ ψ v, SP₁ ψ v = -(ψ (A₁ v))) (hP₂ : ∀ ψ v, SP₂ ψ v = -(ψ (A₂ v)))
    (hP₃ : ∀ ψ v, SP₃ ψ v = -(ψ (A₃ v)))
    (hB₁ : ∀ χ y, SB₁ χ y = -(χ (K₁ y))) (hB₂ : ∀ χ y, SB₂ χ y = -(χ (K₂ y)))
    (hB₃ : ∀ χ y, SB₃ χ y = -(χ (K₃ y))) :
    SP₁ ∘ₗ SB₁ + SP₂ ∘ₗ SB₂ + SP₃ ∘ₗ SB₃ = q • LinearMap.id := by
  ext χ v : 2
  simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.add_apply,
    hP₁, hP₂, hP₃, hB₁, hB₂, hB₃, neg_neg, LinearMap.smul_apply, LinearMap.id_apply,
    ContinuousLinearMap.smul_apply]
  rw [← map_add, ← map_add, hK, map_smul]

/-- The symbol sum is bijective when `q ≠ 0`. -/
theorem sum_symbol_bijective
    (q : ℝ) (hq : q ≠ 0) (S : (V →L[ℝ] D) →ₗ[ℝ] (V →L[ℝ] D)) (hS : S = q • LinearMap.id) :
    Function.Bijective S := by
  subst hS
  refine ⟨fun a b hab => ?_, fun b => ⟨q⁻¹ • b, ?_⟩⟩
  · simpa [hq] using hab
  · simp [hq]


end TestSide

end SolvSymbSqLin
end Existence
end EinsteinSmallDiameter
