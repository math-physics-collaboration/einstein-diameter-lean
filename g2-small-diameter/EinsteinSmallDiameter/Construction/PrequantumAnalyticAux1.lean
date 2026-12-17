import EinsteinSmallDiameter.Construction.PrequantumAnalyticAux0
import EinsteinSmallDiameter.Construction.PrequantumPLDefs

/-!
# Auxiliary facts for `PrequantumAnalytic` (affine triangles and affine maps of `Π̂`)
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil EinsteinSmallDiameter.Construction

/-- The coordinates of an affine combination of three points. -/
theorem toE6_affComb (p q r : H) (s t : ℝ) :
    toE6 (affComb p q r s t) = toE6 p + s • (toE6 q - toE6 p) + t • (toE6 r - toE6 p) := by
  ext i; fin_cases i <;> simp [affComb] <;> ring

/-- An affine map (in the chart `toE6`) commutes with `affComb`. -/
theorem affComb_map {π : Equiv.Perm H} {A : E6 →L[ℝ] E6} {b : E6}
    (hz : ∀ z : H, toE6 (π z) = A (toE6 z) + b) (p q r : H) (s t : ℝ) :
    π (affComb p q r s t) = affComb (π p) (π q) (π r) s t := by
  apply toE6.injective
  rw [hz, toE6_affComb, toE6_affComb, hz, hz, hz]
  simp only [map_add, map_smul, map_sub]
  module

/-- Edge vectors transform by the linear part. -/
theorem toE6_sub_map {π : Equiv.Perm H} {A : E6 →L[ℝ] E6} {b : E6}
    (hz : ∀ z : H, toE6 (π z) = A (toE6 z) + b) (q p : H) :
    toE6 (π q) - toE6 (π p) = A (toE6 q - toE6 p) := by
  rw [hz, hz, map_sub]; abel

end EinsteinSmallDiameter.Construction.PrequantumCert
