import EinsteinSmallDiameter.Construction.PrequantumPLAux1
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD1
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD2
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD3
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD4
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD5
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD6
import EinsteinSmallDiameter.Construction.PrequantumPLAuxD7

/-!
# Assembly of `disc_avoids_planes`

`disc_all_j` and `disc_avoids_planes_aux`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma discTris_0 : discTris 0 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 55 / 13, 5 / 17, 7 / 19, 647 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 55 / 13, 5 / 17, 7 / 19, 647 / 391⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_0, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_0 : ∀ T ∈ discTris 0, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_0]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_0_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_0_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_0_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_0_3
lemma discTris_1 : discTris 1 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨97 / 91, 46 / 11, 3 / 13, 5 / 17, 7 / 19, 853 / 437⟩), (ptC2, ⟨97 / 91, 46 / 11, 3 / 13, 5 / 17, 7 / 19, 853 / 437⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_1, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_1 : ∀ T ∈ discTris 1, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_1]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_1_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_1_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_1_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_1_3
lemma discTris_2 : discTris 2 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨-393 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 2449 / 7429⟩), (ptC2, ⟨-393 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 2449 / 7429⟩, ⟨-575 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 17307 / 7429⟩), (ptC2, ⟨-575 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 17307 / 7429⟩, ⟨-757 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 2449 / 7429⟩), (ptC2, ⟨-757 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 2449 / 7429⟩, ⟨-393 / 91, 20 / 11, -3 / 13, -5 / 17, -45 / 19, -1861 / 437⟩), (ptC2, ⟨-393 / 91, 20 / 11, -3 / 13, -5 / 17, -45 / 19, -1861 / 437⟩, ⟨-29 / 91, 20 / 11, 23 / 13, -5 / 17, -7 / 19, -6291 / 7429⟩), (ptC2, ⟨-29 / 91, 20 / 11, 23 / 13, -5 / 17, -7 / 19, -6291 / 7429⟩, ⟨-79 / 133, -2 / 11, 23 / 13, 29 / 17, -7 / 19, 1521 / 391⟩), (ptC2, ⟨-79 / 133, -2 / 11, 23 / 13, 29 / 17, -7 / 19, 1521 / 391⟩, ⟨55 / 91, -24 / 11, 23 / 13, -5 / 17, -7 / 19, 4657 / 7429⟩), (ptC2, ⟨55 / 91, -24 / 11, 23 / 13, -5 / 17, -7 / 19, 4657 / 7429⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_2, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_2 : ∀ T ∈ discTris 2, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_2]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_5
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_6
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_7
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_8
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_2_9
lemma discTris_3 : discTris 3 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩), (ptC2, ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩, ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩), (ptC2, ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩, ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩), (ptC2, ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_3, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_3 : ∀ T ∈ discTris 3, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_3]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_3_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_3_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_3_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_3_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_3_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_3_5
lemma discTris_4 : discTris 4 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨6193 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -2449 / 7429⟩), (ptC2, ⟨6193 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -2449 / 7429⟩, ⟨2735 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -17307 / 7429⟩), (ptC2, ⟨2735 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -17307 / 7429⟩, ⟨-723 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -32165 / 7429⟩), (ptC2, ⟨-723 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -32165 / 7429⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_4, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_4 : ∀ T ∈ discTris 4, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_4]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_4_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_4_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_4_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_4_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_4_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_4_5
lemma discTris_5 : discTris 5 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨-1 / 7, -2 / 11, 55 / 13, -5 / 17, 45 / 19, -647 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 55 / 13, -5 / 17, 45 / 19, -647 / 391⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_5, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_5 : ∀ T ∈ discTris 5, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_5]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_5_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_5_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_5_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_5_3
lemma discTris_6 : discTris 6 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨-1 / 7, -2 / 11, 55 / 13, -5 / 17, -31 / 19, -647 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 55 / 13, -5 / 17, -31 / 19, -647 / 391⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_6, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_6 : ∀ T ∈ discTris 6, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_6]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_6_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_6_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_6_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_6_3
lemma discTris_7 : discTris 7 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩), (ptC2, ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_7, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_7 : ∀ T ∈ discTris 7, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_7]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_7_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_7_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_7_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_7_3
lemma discTris_8 : discTris 8 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩), (ptC2, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -1199 / 391⟩), (ptC2, ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -1199 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_8, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_8 : ∀ T ∈ discTris 8, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_8]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_8_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_8_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_8_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_8_3
lemma discTris_9 : discTris 9 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨-3117 / 1729, 46 / 11, -3 / 13, 39 / 17, -7 / 19, -853 / 437⟩), (ptC2, ⟨-3117 / 1729, 46 / 11, -3 / 13, 39 / 17, -7 / 19, -853 / 437⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_9, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_9 : ∀ T ∈ discTris 9, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_9]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_9_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_9_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_9_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_9_3
lemma discTris_10 : discTris 10 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨-569 / 1729, 46 / 11, -3 / 13, -29 / 17, -7 / 19, -853 / 437⟩), (ptC2, ⟨-569 / 1729, 46 / 11, -3 / 13, -29 / 17, -7 / 19, -853 / 437⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_10, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_10 : ∀ T ∈ discTris 10, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_10]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_10_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_10_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_10_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_10_3
lemma discTris_11 : discTris 11 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, -4657 / 7429⟩), (ptC2, ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, -4657 / 7429⟩, ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 10201 / 7429⟩), (ptC2, ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 10201 / 7429⟩, ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 25059 / 7429⟩), (ptC2, ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 25059 / 7429⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_11, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_11 : ∀ T ∈ discTris 11, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_11]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_11_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_11_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_11_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_11_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_11_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_11_5
lemma discTris_12 : discTris 12 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -4657 / 7429⟩), (ptC2, ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -4657 / 7429⟩, ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -19515 / 7429⟩), (ptC2, ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -19515 / 7429⟩, ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -34373 / 7429⟩), (ptC2, ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -34373 / 7429⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_12, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_12 : ∀ T ∈ discTris 12, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_12]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_12_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_12_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_12_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_12_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_12_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_12_5
lemma discTris_13 : discTris 13 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, 343 / 437⟩), (ptC2, ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, 343 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_13, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_13 : ∀ T ∈ discTris 13, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_13]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_13_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_13_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_13_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_13_3
lemma discTris_14 : discTris 14 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩), (ptC2, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -1405 / 437⟩), (ptC2, ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -1405 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_14, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_14 : ∀ T ∈ discTris 14, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_14]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_14_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_14_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_14_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_14_3
lemma discTris_15 : discTris 15 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨97 / 91, 46 / 11, 3 / 13, 5 / 17, 7 / 19, 853 / 437⟩), (ptC2, ⟨97 / 91, 46 / 11, 3 / 13, 5 / 17, 7 / 19, 853 / 437⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_15, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_15 : ∀ T ∈ discTris 15, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_15]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_15_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_15_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_15_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_15_3
lemma discTris_16 : discTris 16 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨16151 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 43113 / 7429⟩), (ptC2, ⟨16151 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 43113 / 7429⟩, ⟨12693 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 28255 / 7429⟩), (ptC2, ⟨12693 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 28255 / 7429⟩, ⟨9235 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 13397 / 7429⟩), (ptC2, ⟨9235 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 13397 / 7429⟩, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 28255 / 7429⟩), (ptC2, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 28255 / 7429⟩, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 43113 / 7429⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 43113 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_16, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_16 : ∀ T ∈ discTris 16, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_16]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_5
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_6
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_16_7
lemma discTris_17 : discTris 17 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, -16319 / 7429⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, -16319 / 7429⟩, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, -1461 / 7429⟩), (ptC2, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, -1461 / 7429⟩, ⟨9235 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 13397 / 7429⟩), (ptC2, ⟨9235 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 13397 / 7429⟩, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 28255 / 7429⟩), (ptC2, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 28255 / 7429⟩, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 43113 / 7429⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 43113 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_17, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_17 : ∀ T ∈ discTris 17, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_17]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_5
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_6
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_17_7
lemma discTris_18 : discTris 18 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 43113 / 7429⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 43113 / 7429⟩, ⟨-3687 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 28255 / 7429⟩), (ptC2, ⟨-3687 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 28255 / 7429⟩, ⟨-7145 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 13397 / 7429⟩), (ptC2, ⟨-7145 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 13397 / 7429⟩, ⟨-3687 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, -1461 / 7429⟩), (ptC2, ⟨-3687 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, -1461 / 7429⟩, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, -16319 / 7429⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, -16319 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_18, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_18 : ∀ T ∈ discTris 18, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_18]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_5
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_6
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_18_7
lemma discTris_19 : discTris 19 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨13603 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -16319 / 7429⟩), (ptC2, ⟨13603 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -16319 / 7429⟩, ⟨10145 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -31177 / 7429⟩), (ptC2, ⟨10145 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -31177 / 7429⟩, ⟨6687 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -46035 / 7429⟩), (ptC2, ⟨6687 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -46035 / 7429⟩, ⟨3229 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -31177 / 7429⟩), (ptC2, ⟨3229 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -31177 / 7429⟩, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -16319 / 7429⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -16319 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_19, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_19 : ∀ T ∈ discTris 19, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_19]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_3
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_4
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_5
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_6
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_19_7
lemma discTris_20 : discTris 20 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 55 / 13, 5 / 17, 7 / 19, 647 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 55 / 13, 5 / 17, 7 / 19, 647 / 391⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_20, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_20 : ∀ T ∈ discTris 20, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_20]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_20_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_20_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_20_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_20_3
lemma discTris_21 : discTris 21 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩), (ptC2, ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_21, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_21 : ∀ T ∈ discTris 21, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_21]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_21_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_21_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_21_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_21_3
lemma discTris_22 : discTris 22 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, -343 / 437⟩), (ptC2, ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, -343 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_22, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_22 : ∀ T ∈ discTris 22, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_22]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_22_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_22_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_22_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_22_3
lemma discTris_23 : discTris 23 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨3229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 1405 / 437⟩), (ptC2, ⟨3229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 1405 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_23, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_23 : ∀ T ∈ discTris 23, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_23]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_23_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_23_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_23_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_23_3
lemma discTris_24 : discTris 24 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩), (ptC2, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨3229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, -343 / 437⟩), (ptC2, ⟨3229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, -343 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_24, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_24 : ∀ T ∈ discTris 24, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_24]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_24_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_24_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_24_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_24_3
lemma discTris_25 : discTris 25 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 1199 / 391⟩), (ptC2, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 1199 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_25, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_25 : ∀ T ∈ discTris 25, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_25]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_25_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_25_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_25_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_25_3
lemma discTris_26 : discTris 26 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, -365 / 391⟩), (ptC2, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, -365 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_26, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_26 : ∀ T ∈ discTris 26, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_26]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_26_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_26_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_26_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_26_3
lemma discTris_27 : discTris 27 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 1199 / 391⟩), (ptC2, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 1199 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_27, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_27 : ∀ T ∈ discTris 27, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_27]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_27_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_27_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_27_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_27_3
lemma discTris_28 : discTris 28 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩), (ptC2, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, -365 / 391⟩), (ptC2, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, -365 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_28, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_28 : ∀ T ∈ discTris 28, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_28]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_28_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_28_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_28_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_28_3
lemma discTris_29 : discTris 29 = [(ptC2, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨29 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩), (ptC2, ⟨29 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩), (ptC2, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩)] := by
  simp only [discTris, loop_29, List.zip_cons_cons, List.tail_cons, List.zip_nil_right, List.map_cons, List.map_nil]
lemma disc_all_29 : ∀ T ∈ discTris 29, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  rw [discTris_29]
  intro T hT
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_29_0
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_29_1
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_29_2
  · show triSet ptC2 _ _ ⊆ Hcirc
    rw [ptC2_eq]; exact disc_29_3
theorem disc_avoids_planes_aux (j : Fin 30) : ∀ T ∈ discTris j, triSet T.1 T.2.1 T.2.2 ⊆ Hcirc := by
  fin_cases j
  · exact disc_all_0
  · exact disc_all_1
  · exact disc_all_2
  · exact disc_all_3
  · exact disc_all_4
  · exact disc_all_5
  · exact disc_all_6
  · exact disc_all_7
  · exact disc_all_8
  · exact disc_all_9
  · exact disc_all_10
  · exact disc_all_11
  · exact disc_all_12
  · exact disc_all_13
  · exact disc_all_14
  · exact disc_all_15
  · exact disc_all_16
  · exact disc_all_17
  · exact disc_all_18
  · exact disc_all_19
  · exact disc_all_20
  · exact disc_all_21
  · exact disc_all_22
  · exact disc_all_23
  · exact disc_all_24
  · exact disc_all_25
  · exact disc_all_26
  · exact disc_all_27
  · exact disc_all_28
  · exact disc_all_29
end EinsteinSmallDiameter.Construction.PrequantumCert
