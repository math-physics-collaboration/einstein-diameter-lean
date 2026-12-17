import EinsteinSmallDiameter.Approx.ShellBounds
import EinsteinSmallDiameter.Approx.ShellBoundsDefs4
import EinsteinSmallDiameter.Approx.ShellBoundsTube4Aux5

/-!
# Approximate solutions with band data of order 4

The producer lemma for `TubeBounds4`, consumed by `TopChain.exists_solFamilyT_ge` and (through `BulkTail`) by the raw bulk
charts `AtlasFamilyLeavesBulk.bulk_raw_tail`.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil BulkTorsion

/-- **Lemma T4**.** As `ShellBounds.exists_approxSolutionT`, with in addition the order-4 band data
`TubeBounds4` (same constants `C`, `K`, `Kt`; pointwise constant `Cp`).
Proof plan: the proof of `exists_approxSolutionT` (`exists_shellData''`, `coverFormsT_of_shellData`,
`approxSolution_of_coverForms_pull`) with the producer `ShellBoundsLeavesTube.sblu_tubeData_bounds` raised: the `PointRef … 3`
for the corrector `GM` becomes `PointRef … 4` (needs `Γ` small in `C⁴`: four derivatives of `φ_A − φ_C` from AH4 and
`ExtGammaLeaves.phiExt_jets` (`k ≤ 4`) through the radial homotopy formula; `GaugeExt.jets` goes to order 5), and the
pointwise clause from the same point references at order `≤ 1` (`|dχ_c| ≲ 1/r_c`, `|Γ| ≲ r_c·err`, `|dΓ| ≲ err`). Take
`Kt` as the maximum of the two band functions. -/
theorem exists_approxSolutionT4 {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hF : ∀ N, HasPaperCurvature (Is N)) (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C N₀ : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ), ∀ N : ℕ, N₀ ≤ N → ∃ S : ApproxSolution (Is N) (l4Inputs (Is N)) K,
      S.err = C * Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) ∧ TubeBounds S Kt ∧ TubeBounds4 S Kt Cp :=
  st4_exists hI hF hY

end Approx
end EinsteinSmallDiameter
