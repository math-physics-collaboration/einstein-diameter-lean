import EinsteinSmallDiameter.Existence.SolvInstL2FormsAux3
import EinsteinSmallDiameter.Existence.ChartSystemSymbolAux1
import EinsteinSmallDiameter.Existence.SolvInstOpsAux5
import EinsteinSmallDiameter.Existence.SolvInstOpsAux10

/-!
# Helpers for `l2_transpose` (part 1): smoothness of the pointwise `g_φ`-pairing of `k`-forms
-/

open scoped Manifold ContDiff
open Bundle TauCeti MeasureTheory

set_option warn.classDefReducibility false

namespace EinsteinSmallDiameter
namespace Existence
namespace L2TAux

local notation "𝓘₇" => 𝓘(ℝ, E7)
attribute [local instance] charted7 isManifold7

theorem contDiff_altInnerK (k : ℕ) :
    ContDiff ℝ ∞ (fun p : Alt k × Alt k => altInnerK k p.1 p.2) := by
  unfold altInnerK
  refine contDiff_const.mul (ContDiff.sum fun f _ => ?_)
  exact (((ContinuousAlternatingMap.apply ℝ E7 ℝ (fun i => E7.e (f i))).contDiff.comp contDiff_fst).mul
    ((ContinuousAlternatingMap.apply ℝ E7 ℝ (fun i => E7.e (f i))).contDiff.comp contDiff_snd))

theorem contDiffOn_innerKφ (k : ℕ) :
    ContDiffOn ℝ ∞ (fun p : Alt 3 × Alt k × Alt k => innerKφ p.1 p.2.1 p.2.2) {p | IsPositive p.1} := by
  have := csym_contDiffOn_bf (altInnerK k)
    (fun C hC x y => L2FormsAux.altInnerK_pull_isometry C (norm_apply_of_pullAlt_phi0 C hC) x y)
    (contDiff_altInnerK k) (P := Alt 3 × Alt k × Alt k) (s := {p | IsPositive p.1})
    (w' := fun p => p.1) (α := fun p => p.2.1) (β := fun p => p.2.2)
    contDiff_fst.contDiffOn (fun p hp => hp) (contDiff_fst.comp contDiff_snd).contDiffOn
    (contDiff_snd.comp contDiff_snd).contDiffOn
  exact this

end L2TAux
end Existence
end EinsteinSmallDiameter
