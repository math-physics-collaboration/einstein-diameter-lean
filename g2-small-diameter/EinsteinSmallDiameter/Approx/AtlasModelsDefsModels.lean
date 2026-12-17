import EinsteinSmallDiameter.Approx.AtlasModelsDefsFields

/-!
# The concrete flat models of types (v) and (iv)

Definitions only (the field proofs are the lemmas of
`AtlasModelsDefsFields.lean`):
* `mdlV P y s hs` — type (v): all rescaled base planes, collapsed directions `fibreV`, cap `max 1 (L_b/s)`, allowed maps
  the maps induced by `Π̂` (NOT all symmetries of `L`: the translation by `2L₂` in `y²` preserves `L` but is not induced,
  and (B4′) would fail for it);
* `mdlIV P y s W hs hne` — coarse type (iv): the cluster of planes meeting `closedBall 0 W`, uncapped, allowed maps the
  induced maps preserving the cluster.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- **The type (v) flat model** at `y ∈ H`, scale `s` (`0 < s ≤ L_b`, `L₂ = L₃`). -/
noncomputable def mdlV (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) : FlatModel where
  comps := mdlLall P y s
  comps_nonempty := ⟨_, ⟨(0, 0, 0), rfl⟩⟩
  V := fibreV
  codim := bplane_codim P y s
  transl := bplane_transl P y s
  N₀ := 16
  locFin := mdlLall_locFin P y s hs
  cap := some (max 1 (Scales.Lb P / s))
  cap_ge := by
    intro d hd
    rw [Option.mem_def, Option.some_inj] at hd
    rw [← hd]
    exact le_max_left _ _
  allowed := inducedMaps P y s
  allowed_L := inducedMaps_L P y s hs
  transl_allowed := inducedMaps_transl P y s
  noFixed := fun _ => inducedMaps_noFixed P y s

/-- **The coarse type (iv) flat model** at `y ∈ H`, scale `s`, window `W` (cluster assumed non-empty). -/
noncomputable def mdlIV (P : Params) (y : H) (s W : ℝ) (hs : MdlScale P s) (hne : (mdlLcl P y s W).Nonempty) :
    FlatModel where
  comps := mdlLcl P y s W
  comps_nonempty := hne
  V := fibreV
  codim := fun Q hQ => bplane_codim P y s Q hQ.1
  transl := fun Q hQ => bplane_transl P y s Q hQ.1
  N₀ := 16
  locFin := fun x => by
    obtain ⟨h1, h2⟩ := mdlLall_locFin P y s hs x
    have hsub : {Q ∈ mdlLcl P y s W | ((Q : Set E7) ∩ ball x 1).Nonempty} ⊆
        {Q ∈ mdlLall P y s | ((Q : Set E7) ∩ ball x 1).Nonempty} := fun Q hQ => ⟨hQ.1.1, hQ.2⟩
    exact ⟨h1.subset hsub, (Set.ncard_le_ncard hsub h1).trans h2⟩
  cap := none
  cap_ge := by simp
  allowed := clusterMaps P y s W
  allowed_L := fun g hg => hg.2
  transl_allowed := clusterMaps_transl P y s W
  noFixed := fun h => by simp at h

/-- The deleted set of `mdlV` is the union of all rescaled base planes (by definition). -/
theorem mdlV_L (P : Params) (y : H) (s : ℝ) (hs : MdlScale P s) :
    (mdlV P y s hs).L = ⋃ Q ∈ mdlLall P y s, (Q : Set E7) := rfl

/-- The deleted set of `mdlIV` is the union of the cluster (by definition). -/
theorem mdlIV_L (P : Params) (y : H) (s W : ℝ) (hs : MdlScale P s) (hne : (mdlLcl P y s W).Nonempty) :
    (mdlIV P y s W hs hne).L = ⋃ Q ∈ mdlLcl P y s W, (Q : Set E7) := rfl

end Approx
end EinsteinSmallDiameter
