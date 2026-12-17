import EinsteinSmallDiameter.AHL2.ToClassical
import EinsteinSmallDiameter.AHClassical.Final

/-!
# The final theorem from the geometry package

`target_of_geometry`: `Target` (`MainStatement.lean`) from `G : AtiyahHitchinGeometry` alone (no `L²`
clause), through `AtiyahHitchinGeometry.toClassical` and `AHClassical.target_of_classical`.
-/

namespace EinsteinSmallDiameter.AHL2

/-- **The final theorem from the geometry package** ((Q1), (Q2), the elliptic coefficients;
AH5). -/
theorem target_of_geometry (G : AtiyahHitchinGeometry) : Target :=
  AHClassical.target_of_classical G.toClassical

end EinsteinSmallDiameter.AHL2
