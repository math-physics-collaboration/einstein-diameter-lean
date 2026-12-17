import EinsteinSmallDiameter.AHClassical.ToData
import EinsteinSmallDiameter.Approx.Final

/-!
# The final theorem from the classical Atiyah–Hitchin package

`target_of_classical`: `Target` (`MainStatement.lean`) from `Q : AtiyahHitchinClassical` alone, through
`AtiyahHitchinClassical.toData` and `Approx.target_of_namedHypotheses`.
-/

namespace EinsteinSmallDiameter.AHClassical

/-- **The final theorem from the classical package** ((Q1), (Q2), the elliptic coefficients). -/
theorem target_of_classical (Q : AtiyahHitchinClassical) : Target :=
  Approx.target_of_namedHypotheses Q.toData

end EinsteinSmallDiameter.AHClassical
