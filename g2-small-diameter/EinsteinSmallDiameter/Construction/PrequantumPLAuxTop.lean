import EinsteinSmallDiameter.Construction.PrequantumPLAuxT1
import EinsteinSmallDiameter.Construction.PrequantumPLAuxT2
import EinsteinSmallDiameter.Construction.PrequantumPLAuxT3
import EinsteinSmallDiameter.Construction.PrequantumPLAuxT4
import EinsteinSmallDiameter.Construction.PrequantumPLAuxT5
import EinsteinSmallDiameter.Construction.PrequantumPLAuxT6
import EinsteinSmallDiameter.Construction.PrequantumPLAuxT7

/-!
# The detector count

`coneCount_lit`, `detector_count_aux`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

/-- The four hits of the detector cone. -/
noncomputable def hitsDet : List (Fin detLit.length × Fam × H) :=
  [(⟨0, by simp [detLit]⟩, Fam.F2, ⟨218383930632771850704 / 95050338937906208567, 110505264102378473270810 / 100648303636407105797867, 2, 1, 28283252756959433570 / 95050338937906208567, 28888745597385010031441851 / 7500707396606992636647671⟩), (⟨14, by simp [detLit]⟩, Fam.F3, ⟨416913393296372110975335087 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩), (⟨15, by simp [detLit]⟩, Fam.F3, ⟨905594695739859129978531531 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩), (⟨21, by simp [detLit]⟩, Fam.F3, ⟨12376401955046085601017166327 / 4730477393621687754501089313, 1, 1, 93239623142944 / 96051489622977, 7046357810113 / 39770007627287, 824065651216126730 / 5571658758560026839⟩)]
lemma cone_cover : ∀ i : Fin detLit.length, ∀ y ∈ tetSet ptC3 (detLit.get i).2.1 (detLit.get i).2.2.1 (detLit.get i).2.2.2, y ∈ planeSet →
      ∃ F, (i, F, y) ∈ hitsDet := by
  intro i
  fin_cases i
  · intro y hy hp
    have heq := tet_0 y hy hp
    refine ⟨Fam.F2, ?_⟩
    rw [heq]
    exact List.mem_cons_self ..
  · intro y hy hp
    exact absurd hp (tet_1 y hy)
  · intro y hy hp
    exact absurd hp (tet_2 y hy)
  · intro y hy hp
    exact absurd hp (tet_3 y hy)
  · intro y hy hp
    exact absurd hp (tet_4 y hy)
  · intro y hy hp
    exact absurd hp (tet_5 y hy)
  · intro y hy hp
    exact absurd hp (tet_6 y hy)
  · intro y hy hp
    exact absurd hp (tet_7 y hy)
  · intro y hy hp
    exact absurd hp (tet_8 y hy)
  · intro y hy hp
    exact absurd hp (tet_9 y hy)
  · intro y hy hp
    exact absurd hp (tet_10 y hy)
  · intro y hy hp
    exact absurd hp (tet_11 y hy)
  · intro y hy hp
    exact absurd hp (tet_12 y hy)
  · intro y hy hp
    exact absurd hp (tet_13 y hy)
  · intro y hy hp
    have heq := tet_14 y hy hp
    refine ⟨Fam.F3, ?_⟩
    rw [heq]
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · intro y hy hp
    have heq := tet_15 y hy hp
    refine ⟨Fam.F3, ?_⟩
    rw [heq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · intro y hy hp
    exact absurd hp (tet_16 y hy)
  · intro y hy hp
    exact absurd hp (tet_17 y hy)
  · intro y hy hp
    exact absurd hp (tet_18 y hy)
  · intro y hy hp
    exact absurd hp (tet_19 y hy)
  · intro y hy hp
    exact absurd hp (tet_20 y hy)
  · intro y hy hp
    have heq := tet_21 y hy hp
    refine ⟨Fam.F3, ?_⟩
    rw [heq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · intro y hy hp
    exact absurd hp (tet_22 y hy)
  · intro y hy hp
    exact absurd hp (tet_23 y hy)
  · intro y hy hp
    exact absurd hp (tet_24 y hy)
  · intro y hy hp
    exact absurd hp (tet_25 y hy)
  · intro y hy hp
    exact absurd hp (tet_26 y hy)
  · intro y hy hp
    exact absurd hp (tet_27 y hy)
  · intro y hy hp
    exact absurd hp (tet_28 y hy)
  · intro y hy hp
    exact absurd hp (tet_29 y hy)
  · intro y hy hp
    exact absurd hp (tet_30 y hy)
  · intro y hy hp
    exact absurd hp (tet_31 y hy)
  · intro y hy hp
    exact absurd hp (tet_32 y hy)
  · intro y hy hp
    exact absurd hp (tet_33 y hy)
  · intro y hy hp
    exact absurd hp (tet_34 y hy)
  · intro y hy hp
    exact absurd hp (tet_35 y hy)
lemma cone_props : ∀ h ∈ hitsDet, h.2.2 ∈ tetOpen ptC3 (detLit.get h.1).2.1 (detLit.get h.1).2.2.1 (detLit.get h.1).2.2.2 ∧
      (∃ a b d : ℤ, h.2.1.par a b d ∧ h.2.2 ∈ plane h.2.1 a b d) ∧
      TF h.2.1 h.2.2 (vsub (detLit.get h.1).2.1 ptC3) (vsub (detLit.get h.1).2.2.1 ptC3) (vsub (detLit.get h.1).2.2.2 ptC3) ≠ 0 := by
  intro h hh
  simp only [hitsDet, List.mem_cons, List.not_mem_nil, or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl
  · obtain ⟨h1, h2, h3⟩ := hit_0
    exact ⟨h1, h2, ne_of_lt h3⟩
  · obtain ⟨h1, h2, h3⟩ := hit_14
    exact ⟨h1, h2, ne_of_gt h3⟩
  · obtain ⟨h1, h2, h3⟩ := hit_15
    exact ⟨h1, h2, ne_of_lt h3⟩
  · obtain ⟨h1, h2, h3⟩ := hit_21
    exact ⟨h1, h2, ne_of_gt h3⟩
lemma cone_nodup : hitsDet.Nodup := by
  simp [hitsDet, List.nodup_cons]
lemma cone_sum : (2 : ℤ) = (hitsDet.map fun h => (detLit.get h.1).1 *
      (if 0 < TF h.2.1 h.2.2 (vsub (detLit.get h.1).2.1 ptC3) (vsub (detLit.get h.1).2.2.1 ptC3)
        (vsub (detLit.get h.1).2.2.2 ptC3) then (1 : ℤ) else -1)).sum := by
  simp only [hitsDet, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  change (2 : ℤ) = (-1) * (if 0 < TF Fam.F2 ⟨218383930632771850704 / 95050338937906208567, 110505264102378473270810 / 100648303636407105797867, 2, 1, 28283252756959433570 / 95050338937906208567, 28888745597385010031441851 / 7500707396606992636647671⟩ (vsub ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ptC3) (vsub ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ptC3) (vsub ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩ ptC3) then (1 : ℤ) else -1) + ((1) * (if 0 < TF Fam.F3 ⟨416913393296372110975335087 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ (vsub ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ptC3) (vsub ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ptC3) (vsub ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ptC3) then (1 : ℤ) else -1) + ((1) * (if 0 < TF Fam.F3 ⟨905594695739859129978531531 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ (vsub ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ptC3) (vsub ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ptC3) (vsub ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ptC3) then (1 : ℤ) else -1) + ((1) * (if 0 < TF Fam.F3 ⟨12376401955046085601017166327 / 4730477393621687754501089313, 1, 1, 93239623142944 / 96051489622977, 7046357810113 / 39770007627287, 824065651216126730 / 5571658758560026839⟩ (vsub ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ptC3) (vsub ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩ ptC3) (vsub ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ptC3) then (1 : ℤ) else -1) + (0))))
  rw [if_neg (not_lt.mpr (le_of_lt hit_0.2.2)), if_pos hit_14.2.2, if_neg (not_lt.mpr (le_of_lt hit_15.2.2)), if_pos hit_21.2.2]
  norm_num
theorem coneCount_lit : ConeCount ptC3 detLit 2 :=
  ⟨hitsDet, cone_cover, cone_props, cone_nodup, cone_sum⟩

theorem detector_count_aux : ConeCount ptC3 (identChain detIdx) 2 := by
  rw [identChain_det]; exact coneCount_lit

end EinsteinSmallDiameter.Construction.PrequantumCert
