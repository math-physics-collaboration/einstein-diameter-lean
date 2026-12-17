import EinsteinSmallDiameter.Existence.SpacesIntegrals
import EinsteinSmallDiameter.Existence.CoreMultiplierDefs

/-!
# The multiplier normalisation `AdmPair`

Moved here from `PackageFields.lean` (name and statement
unchanged) so that the solvability files `SolvInst{Core,Ops,Jet,Spaces,Steps}.lean` do not have to
import `PackageFields.lean` (and with it the blow-up block `UniformEstimates.lean`) only for this
definition.
-/

open scoped ContDiff Manifold

namespace EinsteinSmallDiameter
namespace Existence

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The multiplier normalisation of `𝔙`: `d*V♭ = 0`, `∫u dμ = 0`. -/
def AdmPair (Di : G2Datum) (V : (x : Di.M) → TangentSpace 𝓘₇ x) (u : Di.M → ℝ) : Prop :=
  (∀ x, codiff1 Di.φ (flatφ Di.φ V) x = 0) ∧ Di.intU u = 0

end Existence
end EinsteinSmallDiameter
