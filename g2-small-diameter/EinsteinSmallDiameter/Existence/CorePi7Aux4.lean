import EinsteinSmallDiameter.Existence.CorePi7Aux3

open scoped ContDiff Manifold Topology RealInnerProductSpace
open Set Bundle

namespace EinsteinSmallDiameter
namespace Existence
namespace CorePi7Aux4
open Construction G2 E7 CoreStep1HarmPt CoreFrame CorePi7Aux1 CorePi7Aux2 CorePi7Aux3

local notation "𝓘₇" => 𝓘(ℝ, E7)
variable (Y : CoreY)

/-- `∗∗ = (-1)^{kl}` at `φ_N`. -/
theorem starφ_starφ_phiN (p : E3 × Y.ah.Y) {k l : ℕ} (h1 : k + l = Module.finrank ℝ E7)
    (h2 : l + k = Module.finrank ℝ E7) (β : Alt k) :
    starφ (phiN Y p) h2 (starφ (phiN Y p) h1 β) = ((-1 : ℝ) ^ (k * l)) • β := by
  rw [starφ_phiN Y p h2, starφ_phiN Y p h1, pullAlt_symm_pullAlt,
    o7.formHodgeStar_formHodgeStar h1 h2, cfa_pullAlt_smul, pullAlt_pullAlt_symm]

theorem inner2φ_smul_right (p : E3 × Y.ah.Y) (a b : Alt 2) (c : ℝ) :
    inner2φ (phiN Y p) a (c • b) = c * inner2φ (phiN Y p) a b := by
  rw [inner2φ_phiN', inner2φ_phiN', cfa_pullAlt_smul, altInner2_eq_formInner, altInner2_eq_formInner,
    map_smul]
  rfl

theorem inner3φ_zero_left (p : E3 × Y.ah.Y) (b : Alt 3) :
    inner3φ (phiN Y p) 0 b = 0 := by
  have h0 : pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) (0 : Alt 3) = 0 := by
    ext v; simp [pullAlt]
  rw [(transport_phiN Y p 0 b).2.2.2.2, h0]
  have := altInner3_smul_left 0 (0 : Alt 3) (pullAlt (((adaptedMap Y p).symm : E7 ≃L[ℝ] E7) : E7 →L[ℝ] E7) b)
  simpa using this

end CorePi7Aux4
end Existence
end EinsteinSmallDiameter
