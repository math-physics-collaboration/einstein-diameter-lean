import EinsteinSmallDiameter.Existence.CoreStep1Aux
import EinsteinSmallDiameter.Existence.BlowupCore

/-!
# Helpers for `BlowupCoreSplit5` (2): the dilation `g(t, y) = (κt, y)` of `ℝ³ × Y`. Naming `bcs5a_*`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set
namespace EinsteinSmallDiameter
namespace Existence
open Models Construction
local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The dilation `g(t, y) = (κt, y)` of `ℝ³ × Y` is smooth (for the `E7`-atlas). -/
theorem bcs5a_dilate_smooth (Y : CoreY) (κ : ℝ) :
    ContMDiff 𝓘₇ 𝓘₇ ∞ (fun q : E3 × Y.ah.Y => (κ • q.1, q.2)) := by
  rw [CoreStep1Aux.core_contMDiff_iff Y.ah]
  have h1 : ContMDiff 𝓘₇ 𝓘(ℝ, E3) ∞ (fun q : E3 × Y.ah.Y => κ • q.1) :=
    ((κ • ContinuousLinearMap.id ℝ E3).contDiff.contMDiff).comp
      (contMDiff_fst.comp (CoreStep1Aux.contMDiff_idN Y))
  exact h1.prodMk (contMDiff_snd.comp (CoreStep1Aux.contMDiff_idN Y))

end Existence
end EinsteinSmallDiameter
