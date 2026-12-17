import EinsteinSmallDiameter.Existence.SolvInstL2TransposeAux1

/-!
# Helpers for `l2_transpose` (part 2)
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace L2TAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

/-- The pointwise `g_φ`-pairing of two smooth `k`-forms is a smooth function. -/
theorem contMDiff_innerKφ_forms (D : G2Datum) {k : ℕ} (a b : TauCeti.RoughForm 𝓘₇ D.M ℝ k)
    (ha : TauCeti.IsSmoothForm 𝓘₇ ∞ a) (hb : TauCeti.IsSmoothForm 𝓘₇ ∞ b) :
    ContMDiff 𝓘₇ 𝓘(ℝ, ℝ) ∞ (fun x => innerKφ (D.φ x) (a x) (b x)) := by
  have hUo : IsOpen {p : Alt 3 × Alt k × Alt k | IsPositive p.1} :=
    isOpen_setOf_isPositive.preimage continuous_fst
  have h := sdo_isSmoothForm_comp_natural3 (M := D.M)
    (fun w a b => ContinuousAlternatingMap.constOfIsEmpty ℝ E7 (Fin 0) (innerKφ w a b)) _ hUo
    (by
      have h1 := contDiffOn_innerKφ k
      have h2 : ContDiff ℝ ∞ (fun r : ℝ => ContinuousAlternatingMap.constOfIsEmpty ℝ E7 (Fin 0) r) :=
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ E7 ℝ (Fin 0)).toContinuousLinearEquiv.contDiff
      exact h2.comp_contDiffOn h1)
    (fun p hp B => isPositive_pullAlt hp B)
    (fun p hp B => by
      ext v
      simp [pullAlt_apply, L2FormsAux.innerKφ_pull hp])
    D.φ a b D.smooth ha hb (fun x => D.positive x)
  have h' : TauCeti.IsSmoothForm 𝓘₇ ∞
      (TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => innerKφ (D.φ x) (a x) (b x))) := by
    have : (TauCeti.RoughForm.ofFunction 𝓘₇ (fun x => innerKφ (D.φ x) (a x) (b x))) =
        ofPt fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ E7 (Fin 0)
          (innerKφ (atPoint (k := 3) D.φ x) (atPoint (k := k) a x) (atPoint (k := k) b x)) := by
      funext x; ext v
      simp [ofPt, atPoint, TauCeti.RoughForm.ofFunction_apply]
      rfl
    rw [this]; exact h
  exact TauCeti.isSmoothForm_ofFunction_iff.1 h'

end L2TAux
end Existence
end EinsteinSmallDiameter
