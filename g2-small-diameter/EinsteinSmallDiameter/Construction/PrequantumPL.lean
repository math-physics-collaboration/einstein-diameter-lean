import EinsteinSmallDiameter.Construction.PrequantumPLDefs
import EinsteinSmallDiameter.Construction.PrequantumPLAuxDisc
import EinsteinSmallDiameter.Construction.PrequantumPLAuxAff
import EinsteinSmallDiameter.Construction.PrequantumPLAuxTop
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI1
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI2
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI3
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI4
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI5
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI6
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI7
import EinsteinSmallDiameter.Construction.PrequantumPLAuxI8

/-!
# PL data of the bulk certificate: the five finite lemmas

The definitions (`ptO`, `discTris`, `identData`, `identChain`, `ConeCount`, ...) live in
`PrequantumPLDefs.lean` (so that the generated helper files `PrequantumPLAux*.lean` can import
them); this file states and proves the lemmas.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert

open EinsteinSmallDiameter.Nil

/-- **Lemma (P3, generated computation).** The relator discs avoid the planes
(exact computation: 150 triangles).

Proof plan (generated, one lemma per triangle and family): the coordinates `y_i, y_j` of the first two plane
equations range over the triangle in an interval (convexity: min/max over vertices) containing at most a
few admissible labels `(a, b)`; for each, solve the two linear equations on the triangle (a point or empty)
and check that the third equation fails there (`norm_num` on rationals). -/
theorem disc_avoids_planes (j : Fin 30) : ∀ T ∈ discTris j, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc :=
  disc_avoids_planes_aux j

/-- **Lemma (P1/P4, small computation).** The augmentation of the identity `S_k` is the row `k` of `CK`:
`Σ_{entries with relator j} s = CK k j`. Proof plan: one `decide` per `k` (lists of at most 89 entries). -/
theorem ident_rows (k : Fin 20) (j : Fin 30) :
    (((identData k).filter fun d => d.2.1 = j).map fun d => d.1).sum = CK k j := by
  fin_cases k <;> (revert j; decide +kernel)

/-- **Lemma (P4, generated computation).** The identities are closed 2-chains
(exact computation: 1164 triangles).

Proof plan: equivalently the Fox-calculus identity `∂₂(S_k) = 0` in `ℤΠ⁸`, i.e. a cancellation of signed
edges `h·[o, gᵢo]` labelled by group elements; check per `k` by computing the images of the vertices
(`normalWord` applied to `loopPts`, exact rationals) and cancelling (`norm_num`); generated. -/
theorem ident_closed (k : Fin 20) : (identChain k).IsClosed := by
  fin_cases k
  · exact closed_0
  · exact closed_1
  · exact closed_2
  · exact closed_3
  · exact closed_4
  · exact closed_5
  · exact closed_6
  · exact closed_7
  · exact closed_8
  · exact closed_9
  · exact closed_10
  · exact closed_11
  · exact closed_12
  · exact closed_13
  · exact closed_14
  · exact closed_15
  · exact closed_16
  · exact closed_17
  · exact closed_18
  · exact closed_19

/-- The identities lie in `H°`: their triangles are `Π`-translates of disc triangles, and `Π` preserves
`H°` (`Pihat_mapsTo_Hcirc`). Proof plan: `disc_avoids_planes`, `normalWord_mem`, affine maps map
triangles to triangles (`affComb` commutes with the affine maps of `Π`). -/
theorem identChain_inHcirc (k : Fin 20) : (identChain k).InHcirc := by
  intro T hT
  simp only [identChain, List.mem_flatMap, List.mem_map] at hT
  obtain ⟨d, hd, T0, hT0, rfl⟩ := hT
  rintro y ⟨s, t, hs, ht, hst, rfl⟩
  have hN : normalWord d.2.2 ∈ Pihat :=
    Subgroup.subset_closure (Or.inl (normalWord_mem d.2.2))
  have h1 := Pi_isAff (normalWord_mem d.2.2) T0.1 T0.2.1 T0.2.2 s t
  show affComb _ _ _ s t ∈ Hcirc
  rw [← h1]
  exact Pihat_mapsTo_Hcirc hN (disc_avoids_planes d.2.1 T0 hT0 ⟨s, t, hs, ht, hst, rfl⟩)

/-- **Lemma (P6, generated computation).** **The detector**: the cone from `c₃` over the identity `S₂₈`
(index `detIdx`) meets the planes transversally in 4 interior points with signed count `2`
(exact computation; a second apex gives 2 points, count 2).

Proof plan (generated): for each of the 36 tetrahedra and each family, enumerate the admissible labels
`(a, b)` in the coordinate ranges, intersect the line `{y_i = a, y_j = b}` with the tetrahedron (exact
rational solve) and list the admissible `c`; record the 4 hits with their `T_F` signs. -/
theorem detector_count : ConeCount ptC3 (identChain detIdx) 2 :=
  detector_count_aux

end EinsteinSmallDiameter.Construction.PrequantumCert
