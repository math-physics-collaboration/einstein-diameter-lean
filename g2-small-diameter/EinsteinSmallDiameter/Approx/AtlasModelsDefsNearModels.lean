import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFields

/-!
# The array model and the trivial model

Definitions only (field proofs: lemmas of `AtlasModelsDefsNearFields.lean`).
* `mdlArr P fr s hs hP` — types (ii)/(iii): own array ∪ partner array (coordinate 3-planes), collapsed direction `circV`,
  uncapped, allowed maps `arrAllowed` (isometric induced maps), `N₀ = arrN₀ P s`;
* `mdlTriv` — one plane `{v⁴ = 1, v⁵ = 0}`, no collapsed direction, allowed maps the identity, `N₀ = 1`, uncapped.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- The planes of the array model have codimension 3 (from NF1). -/
theorem arrL_codim (P : Params) (fr : ArrFrame) (s : ℝ) :
    ∀ Q ∈ arrL P fr s, Module.finrank ℝ Q.direction + 2 ≤ 7 := by
  rintro Q (⟨j, rfl⟩ | ⟨j, rfl⟩)
  · exact cylPlane3_codim 4 5 6 (by decide) (by decide) (by decide) _ _ _
  · exact cylPlane3_codim 2 3 6 (by decide) (by decide) (by decide) _ _ _

/-- **The array model** at frame `fr`, scale `s > 0` (`L₂ = L₃`). -/
noncomputable def mdlArr (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (hP : P.L2 = P.L3) : FlatModel where
  comps := arrL P fr s
  comps_nonempty := ⟨_, Or.inl ⟨0, rfl⟩⟩
  V := circV
  codim := arrL_codim P fr s
  transl := arrL_transl P fr s
  N₀ := arrN₀ P s
  locFin := arrL_locFin P fr s hs
  cap := none
  cap_ge := by simp
  allowed := arrAllowed P fr s
  allowed_L := arrAllowed_L P fr s hs hP
  transl_allowed := arrAllowed_transl P fr s
  noFixed := fun h => by simp at h

/-- **The trivial model.** -/
noncomputable def mdlTriv : FlatModel where
  comps := {trivQ}
  comps_nonempty := ⟨_, rfl⟩
  V := ⊥
  codim := trivQ_codim
  transl := fun _ _ => bot_le
  N₀ := 1
  locFin := trivQ_locFin
  cap := none
  cap_ge := by simp
  allowed := trivMaps
  allowed_L := trivMaps_L
  transl_allowed := trivMaps_transl
  noFixed := fun h => by simp at h

/-- The deleted set of `mdlArr` (by definition). -/
theorem mdlArr_L (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (hP : P.L2 = P.L3) :
    (mdlArr P fr s hs hP).L = ⋃ Q ∈ arrL P fr s, (Q : Set E7) := rfl

/-- The deleted set of `mdlTriv` (by definition). -/
theorem mdlTriv_L : mdlTriv.L = ⋃ Q ∈ ({trivQ} : Set (AffineSubspace ℝ E7)), (Q : Set E7) := rfl

end Approx
end EinsteinSmallDiameter
