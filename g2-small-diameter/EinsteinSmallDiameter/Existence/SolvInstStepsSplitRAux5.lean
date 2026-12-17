import EinsteinSmallDiameter.Existence.SolvInstStepsSplitRAux3

/-!
# Helpers 5: `⋆⋆ = 1`, smooth classes of vector fields in `H¹ ⊂ H²`, vanishing against `Z♭`

Proofs for `SolvInstStepsSplitR.lean`.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set MeasureTheory

set_option warn.classDefReducibility false
set_option synthInstance.maxHeartbeats 400000

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

attribute [local instance] charted7 isManifold7

variable {D : G2Datum}

/-- Helper `grpD_eq_zero_of_flat` (statement and use: see the module docstring). -/
theorem grpD_eq_zero_of_flat (u : L2F D 1)
    (h : ∀ Z : (x : D.M) → TangentSpace 𝓘₇ x, SmoothVF D.toSevenManifold Z →
      ⟪u, smL D 1 (flatφ D.φ Z)⟫ = 0) : u = 0 := by
  have hcl : IsClosed {x : HF D.toSevenManifold 1 0 | ⟪u, toL2 D 1 x⟫ = 0} :=
    isClosed_eq (continuous_const.inner (toL2 D 1).continuous) continuous_const
  have hall : ∀ x : HF D.toSevenManifold 1 0, ⟪u, toL2 D 1 x⟫ = 0 := fun x => by
    refine closure_minimal ?_ hcl (smH_dense D.toSevenManifold 1 0 x)
    rintro _ ⟨α, hα, rfl⟩
    have hZ : SmoothVF D.toSevenManifold
        (fun y => pcSharp (atPoint (k := 3) D.φ y) (atPoint (k := 1) α y)) :=
      cpcA_sharp_smooth D.φ D.smooth D.positive α hα
    have e : flatφ D.φ (fun y => pcSharp (atPoint (k := 3) D.φ y) (atPoint (k := 1) α y)) = α := by
      funext y
      exact pcFlat_pcSharp _ _
    show ⟪u, smL D 1 α⟫ = 0
    rw [← e]
    exact h _ hZ
  have := hall ((toL2 D 1).symm u)
  simpa using this

/-- Helper `smV_incl` (statement and use: see the module docstring). -/
theorem smV_incl {D : SevenManifold} {s r : ℝ} (hrs : r ≤ s) (V : (x : D.M) → TangentSpace 𝓘₇ x)
    (hV : SmoothVF D V) : (vecSCP D).inclusion hrs (smV D s V) = smV D r V := by
  have h1 := memSobolev_ofVF' V hV s
  have h2 := memSobolev_ofVF' V hV r
  unfold smV
  rw [dif_pos h1, dif_pos h2]
  exact (vecSCP D).inclusion_ofMemSobolev hrs h1

/-- Helper `grpD_star_star` (statement and use: see the module docstring). -/
theorem grpD_star_star (w : Alt 3) (β : Alt 3) :
    starφ w Models.four_add_three (starφ w three_add_four β) = β := by
  set A : E7 ≃L[ℝ] E7 := frame w with hA
  have key : ∀ {l : ℕ} (x : Alt l), pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7)
      (pullAlt (A : E7 →L[ℝ] E7) x) = x := by
    intro l x
    rw [← pullAlt_comp]
    convert pullAlt_id x using 2
    ext v; simp
  have key2 : ∀ {l : ℕ} (x : Alt l), pullAlt (A : E7 →L[ℝ] E7)
      (pullAlt ((A.symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) x) = x := by
    intro l x
    rw [← pullAlt_comp]
    convert pullAlt_id x using 2
    ext v; simp
  unfold starφ
  rw [← hA, key, G2.o7.formHodgeStar_formHodgeStar three_add_four Models.four_add_three]
  norm_num
  exact key2 β

end Existence
end EinsteinSmallDiameter
