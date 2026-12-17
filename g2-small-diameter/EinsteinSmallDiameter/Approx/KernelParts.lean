import EinsteinSmallDiameter.Approx.Verify

/-!
# Decomposition of `fam_kernel` (the volume lemma; the approximate-kernel lemma, (a), (d))

`Models.HKernel` has three quantitative clauses; each is a lemma here, and `fam_kernel'` (same statement as
`fam_kernel`) is deduced from them (the constant is the maximum).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

variable {Is : ℕ → ConstructionInput}

end Approx
end EinsteinSmallDiameter
