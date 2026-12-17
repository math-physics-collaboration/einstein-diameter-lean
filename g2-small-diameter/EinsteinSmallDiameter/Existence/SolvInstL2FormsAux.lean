import EinsteinSmallDiameter.Existence.SolvInstSpaces
import EinsteinSmallDiameter.Existence.SolvInstL2Aux

/-!
# Helper material for `SolvInstL2Forms`

The definitions `altInnerK`, `innerKφ`, `pairK`
and their algebra; the measure/chart comparison lemmas for `l2form_comparison` follow in
`SolvInstL2FormsAux2.lean` etc.
-/

open scoped Manifold ContDiff Distributions CompactConvergenceCLM RealInnerProductSpace
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

/-- The Euclidean inner product of `k`-forms on `ℝ⁷`, `(1/k!) ∑_{f : Fin k → Fin 7} η(e_f) ζ(e_f)`
(for `k = 3` this is `altInner3`). -/
noncomputable def altInnerK (k : ℕ) (η ζ : Alt k) : ℝ :=
  (1 / (k.factorial : ℝ)) *
    ∑ f : Fin k → Fin 7, η (fun i => E7.e (f i)) * ζ (fun i => E7.e (f i))

/-- The inner product of `k`-forms in the metric of the positive 3-form `w` (as `inner3φ`). -/
noncomputable def innerKφ {k : ℕ} (w : Alt 3) (η ζ : Alt k) : ℝ :=
  altInnerK k (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) η)
    (pullAlt (((frame w).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) ζ)

/-- The integrand of the `g_φ`-pairing of two `k`-forms, on the metric copy of `M`. -/
noncomputable def pairK (D : G2Datum) {k : ℕ} (w w' : TauCeti.RoughForm 𝓘₇ D.M ℝ k) :
    TauCeti.WithMetric (Assembly.formMetric D) → ℝ :=
  fun z => innerKφ (D.φ z.ofWithMetric) (w z.ofWithMetric) (w' z.ofWithMetric)

namespace L2FormsAux

theorem pullAlt_add {k : ℕ} (A : E7 →L[ℝ] E7) (η ζ : Alt k) :
    pullAlt A (η + ζ) = pullAlt A η + pullAlt A ζ := by
  ext v; simp [pullAlt]

theorem pullAlt_smul {k : ℕ} (A : E7 →L[ℝ] E7) (r : ℝ) (η : Alt k) :
    pullAlt A (r • η) = r • pullAlt A η := by
  ext v; simp [pullAlt]

theorem altInnerK_comm (k : ℕ) (η ζ : Alt k) : altInnerK k η ζ = altInnerK k ζ η := by
  unfold altInnerK; simp only [mul_comm]

theorem altInnerK_add_left (k : ℕ) (η η' ζ : Alt k) :
    altInnerK k (η + η') ζ = altInnerK k η ζ + altInnerK k η' ζ := by
  unfold altInnerK
  simp only [ContinuousAlternatingMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

theorem altInnerK_smul_left (k : ℕ) (r : ℝ) (η ζ : Alt k) :
    altInnerK k (r • η) ζ = r * altInnerK k η ζ := by
  unfold altInnerK
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc,
    mul_left_comm (1 / (k.factorial : ℝ)) r]

theorem innerKφ_comm {k : ℕ} (w : Alt 3) (η ζ : Alt k) : innerKφ w η ζ = innerKφ w ζ η := by
  unfold innerKφ; exact altInnerK_comm _ _ _

theorem innerKφ_add_left {k : ℕ} (w : Alt 3) (η η' ζ : Alt k) :
    innerKφ w (η + η') ζ = innerKφ w η ζ + innerKφ w η' ζ := by
  unfold innerKφ; rw [pullAlt_add, altInnerK_add_left]

theorem innerKφ_smul_left {k : ℕ} (w : Alt 3) (r : ℝ) (η ζ : Alt k) :
    innerKφ w (r • η) ζ = r * innerKφ w η ζ := by
  unfold innerKφ; rw [pullAlt_smul, altInnerK_smul_left]

theorem innerKφ_add_right {k : ℕ} (w : Alt 3) (η ζ ζ' : Alt k) :
    innerKφ w η (ζ + ζ') = innerKφ w η ζ + innerKφ w η ζ' := by
  rw [innerKφ_comm, innerKφ_add_left, innerKφ_comm w ζ, innerKφ_comm w ζ']

theorem innerKφ_smul_right {k : ℕ} (w : Alt 3) (r : ℝ) (η ζ : Alt k) :
    innerKφ w η (r • ζ) = r * innerKφ w η ζ := by
  rw [innerKφ_comm, innerKφ_smul_left, innerKφ_comm w ζ]

/-- Smooth `k`-forms, as a linear subspace of the rough forms. -/
def smoothK (D : G2Datum) (k : ℕ) : Submodule ℝ (TauCeti.RoughForm 𝓘₇ D.M ℝ k) where
  carrier := {w | TauCeti.IsSmoothForm 𝓘₇ ∞ w}
  zero_mem' := TauCeti.IsSmoothForm.zero (I := 𝓘₇) ∞
  add_mem' := fun hu hv => hu.add hv
  smul_mem' := fun c _ hu => hu.smul c

end L2FormsAux

end Existence
end EinsteinSmallDiameter
