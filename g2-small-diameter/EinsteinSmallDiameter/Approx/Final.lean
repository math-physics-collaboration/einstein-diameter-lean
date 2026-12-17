import EinsteinSmallDiameter.Approx.Top
import EinsteinSmallDiameter.Approx.Family
import EinsteinSmallDiameter.Construction.AtiyahHitchinEndCoreY

/-!
# The final theorem from the named hypotheses

`target_of_namedHypotheses`: `Target` from the Atiyah–Hitchin package `AH : AtiyahHitchinData` alone
(its end clause AH4 is a field; `CoreY` is `AHEndFacts.coreYOfEnd AH`).

Proved from `exists_family` and `target_of_inputs`.
-/

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

/-- **The final theorem, from the named hypotheses.** -/
theorem target_of_namedHypotheses (AH : AtiyahHitchinData) : Target := by
  obtain ⟨Is, hI, hF, hAH⟩ := exists_family AH
  exact target_of_inputs hI hF (AHEndFacts.coreYOfEnd AH) hAH

end Approx
end EinsteinSmallDiameter
