import EinsteinSmallDiameter.Existence.SolvInstDiracFredAux8

/-!
# `index_nonneg_dirac1`, auxiliary file 8B: `sdoW44` is the `castDeg` of the wedge

(Isolated in its own file: the degree conversion `3 + 4 = 7` is slow in a context with the local
manifold instances.)
-/

open scoped Manifold ContDiff RealInnerProductSpace
open TauCeti Set

set_option maxRecDepth 200000

namespace EinsteinSmallDiameter
namespace Existence
namespace DiracSym

theorem sdoW44_eq_castDeg (a : Alt 3) (b : Alt 4) :
    sdoW44 a b = SolvOpsAux.castDeg (show 3 + 4 = 7 from rfl) (ContinuousAlternatingMap.wedge a b) := by
  ext v
  rw [SolvOpsAux.castDeg_apply]
  exact (sdoW44_raw_apply a b v).symm.trans (by congr 1)

end DiracSym
end Existence
end EinsteinSmallDiameter
