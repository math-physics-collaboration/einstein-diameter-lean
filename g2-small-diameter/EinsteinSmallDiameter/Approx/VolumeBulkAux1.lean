import EinsteinSmallDiameter.Approx.Maps

/-!
# Helpers for `VolumeBulk`: injectivity of `bulkMap` modulo `Π̂`
-/

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil

/-- `bulkMap` is injective modulo `Π̂` (statement of `VolumeBulk.bulkMap_eq_iff`). -/
theorem vbulk_eq_iff (I : ConstructionInput) (p q : BulkCover I.D) (h : bulkMap I p = bulkMap I q) :
    ∃ g : Pihat, q = g • p := by
  have h' : (Quotient.mk _ p : Bulk I.D) = Quotient.mk _ q :=
    (OpenPartialHomeomorph.glueInl_inj (e := I.glueMap.toOpenPartialHomeomorph)).1 h
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (Quotient.exact h'.symm)
  first
    | exact ⟨g, hg.symm⟩
    | exact ⟨g⁻¹, by rw [← hg]; simp⟩
    | exact ⟨g⁻¹, by rw [inv_smul_eq_iff]; exact hg.symm⟩

end Approx
end EinsteinSmallDiameter
