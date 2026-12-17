import EinsteinSmallDiameter.Approx.AtlasModelsTransArrGeom

/-! Lemma D3 `tra_rad_allowed`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

namespace TraGroupAux

theorem allowed_isometry (g : AllowedMap) : Isometry g.toFun := by
  refine Isometry.of_dist_eq fun x y => ?_
  simp only [AllowedMap.toFun, dist_add_right]
  exact g.A.isometry.dist_eq x y

theorem rad_allowed (m : FlatModel) {g : AllowedMap} (hg : g ∈ m.allowed) (v : E7) :
    m.rad (g.toFun v) = m.rad v ∧ infDist (g.toFun v) m.L = infDist v m.L := by
  have h1 : infDist (g.toFun v) m.L = infDist v m.L := by
    have := Metric.infDist_image (allowed_isometry g) (x := v) (t := m.L)
    have hL : g.toFun '' m.L = m.L := m.allowed_L g hg
    rwa [hL] at this
  exact ⟨by unfold FlatModel.rad; rw [h1], h1⟩

end TraGroupAux
end Approx
end EinsteinSmallDiameter
