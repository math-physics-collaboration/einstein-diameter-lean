import EinsteinSmallDiameter.Construction.PrequantumPLAux1

/-!
# Closed loops and edge bookkeeping for the identities

`loop_closed`, `entrySum`, `edgeCoeff_ident`, `closed_of_ents`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma lc_0 : ∃ L, loopPts (relWord 0) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 55 / 13, 5 / 17, 7 / 19, 647 / 391⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_0, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_1 : ∃ L, loopPts (relWord 1) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨97 / 91, 46 / 11, 3 / 13, 5 / 17, 7 / 19, 853 / 437⟩, ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_1, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_2 : ∃ L, loopPts (relWord 2) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨-393 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 2449 / 7429⟩, ⟨-575 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 17307 / 7429⟩, ⟨-757 / 91, 20 / 11, -29 / 13, -5 / 17, -7 / 19, 2449 / 7429⟩, ⟨-393 / 91, 20 / 11, -3 / 13, -5 / 17, -45 / 19, -1861 / 437⟩, ⟨-29 / 91, 20 / 11, 23 / 13, -5 / 17, -7 / 19, -6291 / 7429⟩, ⟨-79 / 133, -2 / 11, 23 / 13, 29 / 17, -7 / 19, 1521 / 391⟩, ⟨55 / 91, -24 / 11, 23 / 13, -5 / 17, -7 / 19, 4657 / 7429⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_2, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_3 : ∃ L, loopPts (relWord 3) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩, ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩, ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_3, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_4 : ∃ L, loopPts (relWord 4) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨6193 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -2449 / 7429⟩, ⟨2735 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -17307 / 7429⟩, ⟨-723 / 1729, 20 / 11, 29 / 13, -39 / 17, 7 / 19, -32165 / 7429⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_4, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_5 : ∃ L, loopPts (relWord 5) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨-1 / 7, -2 / 11, 55 / 13, -5 / 17, 45 / 19, -647 / 391⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_5, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_6 : ∃ L, loopPts (relWord 6) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨-1 / 7, -2 / 11, 55 / 13, -5 / 17, -31 / 19, -647 / 391⟩, ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_6, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_7 : ∃ L, loopPts (relWord 7) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_7, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_8 : ∃ L, loopPts (relWord 8) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -1199 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_8, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_9 : ∃ L, loopPts (relWord 9) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨-3117 / 1729, 46 / 11, -3 / 13, 39 / 17, -7 / 19, -853 / 437⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_9, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_10 : ∃ L, loopPts (relWord 10) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨-569 / 1729, 46 / 11, -3 / 13, -29 / 17, -7 / 19, -853 / 437⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_10, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_11 : ∃ L, loopPts (relWord 11) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, -4657 / 7429⟩, ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 10201 / 7429⟩, ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 25059 / 7429⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_11, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_12 : ∃ L, loopPts (relWord 12) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -4657 / 7429⟩, ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -19515 / 7429⟩, ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -34373 / 7429⟩, ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_12, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_13 : ∃ L, loopPts (relWord 13) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, 343 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_13, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_14 : ∃ L, loopPts (relWord 14) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩, ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -1405 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_14, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_15 : ∃ L, loopPts (relWord 15) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨97 / 91, 46 / 11, 3 / 13, 5 / 17, 7 / 19, 853 / 437⟩, ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_15, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_16 : ∃ L, loopPts (relWord 16) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨16151 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 43113 / 7429⟩, ⟨12693 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 28255 / 7429⟩, ⟨9235 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 13397 / 7429⟩, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 28255 / 7429⟩, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, 45 / 19, 43113 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_16, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_17 : ∃ L, loopPts (relWord 17) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, -16319 / 7429⟩, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, -1461 / 7429⟩, ⟨9235 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 13397 / 7429⟩, ⟨5777 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 28255 / 7429⟩, ⟨2319 / 1729, 24 / 11, 29 / 13, 39 / 17, -31 / 19, 43113 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_17, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_18 : ∃ L, loopPts (relWord 18) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 43113 / 7429⟩, ⟨-3687 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 28255 / 7429⟩, ⟨-7145 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, 13397 / 7429⟩, ⟨-3687 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, -1461 / 7429⟩, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, 45 / 19, -16319 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_18, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_19 : ∃ L, loopPts (relWord 19) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨13603 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -16319 / 7429⟩, ⟨10145 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -31177 / 7429⟩, ⟨6687 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -46035 / 7429⟩, ⟨3229 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -31177 / 7429⟩, ⟨-229 / 1729, 24 / 11, 29 / 13, -29 / 17, -31 / 19, -16319 / 7429⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_19, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_20 : ∃ L, loopPts (relWord 20) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 55 / 13, 5 / 17, 7 / 19, 647 / 391⟩, ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_20, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_21 : ∃ L, loopPts (relWord 21) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_21, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_22 : ∃ L, loopPts (relWord 22) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, -343 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_22, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_23 : ∃ L, loopPts (relWord 23) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨3229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 1405 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_23, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_24 : ∃ L, loopPts (relWord 24) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩, ⟨3229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, -343 / 437⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_24, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_25 : ∃ L, loopPts (relWord 25) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 1199 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_25, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_26 : ∃ L, loopPts (relWord 26) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, -365 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_26, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_27 : ∃ L, loopPts (relWord 27) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 1199 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_27, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_28 : ∃ L, loopPts (relWord 28) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩, ⟨15 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, -365 / 391⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_28, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma lc_29 : ∃ L, loopPts (relWord 29) = ptO :: L ∧ L.getLastD ptO = ptO :=
  ⟨[⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, ⟨29 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, -35 / 23⟩, ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩], by rw [loop_29, ptO_eq], by rw [ptO_eq]; rfl⟩
lemma loop_closed (j : Fin 30) : ∃ L, loopPts (relWord j) = ptO :: L ∧ L.getLastD ptO = ptO := by
  fin_cases j
  · exact lc_0
  · exact lc_1
  · exact lc_2
  · exact lc_3
  · exact lc_4
  · exact lc_5
  · exact lc_6
  · exact lc_7
  · exact lc_8
  · exact lc_9
  · exact lc_10
  · exact lc_11
  · exact lc_12
  · exact lc_13
  · exact lc_14
  · exact lc_15
  · exact lc_16
  · exact lc_17
  · exact lc_18
  · exact lc_19
  · exact lc_20
  · exact lc_21
  · exact lc_22
  · exact lc_23
  · exact lc_24
  · exact lc_25
  · exact lc_26
  · exact lc_27
  · exact lc_28
  · exact lc_29

/-! ### Closedness of the identities: edge bookkeeping -/

lemma edgeCoeff_append (S T : Chain2) (x y : H) :
    Chain2.edgeCoeff (S ++ T) x y = Chain2.edgeCoeff S x y + Chain2.edgeCoeff T x y := by
  simp only [edgeCoeff_eq, List.map_append, List.sum_append]

lemma edgeCoeff_flatMap {α : Type*} (f : α → Chain2) (x y : H) :
    ∀ L : List α, Chain2.edgeCoeff (L.flatMap f) x y = (L.map fun a => Chain2.edgeCoeff (f a) x y).sum := by
  intro L
  induction L with
  | nil => simp [edgeCoeff_eq]
  | cons a L ih => simp [List.flatMap_cons, edgeCoeff_append, ih]

/-- The contribution of one entry `(s, j, e)` of an identity to the edge coefficient: `s` times the sum
of the edge indicators over the consecutive pairs of the loop `h·(vertices of D_j)`. -/
noncomputable def entrySum (x y : H) (d : ℤ × Fin 30 × (Fin 8 → ℤ)) : ℤ :=
  d.1 * ((((loopPts (relWord d.2.1)).map (normalWord d.2.2)).zip
    ((loopPts (relWord d.2.1)).map (normalWord d.2.2)).tail).map fun p => eE x y p.1 p.2).sum

lemma getLastD_map_aux {α β : Type*} (f : α → β) (L : List α) (a : α) :
    (L.map f).getLastD (f a) = f (L.getLastD a) := by
  simp [List.getLastD_eq_getLast?, List.getLast?_map, Option.getD_map]

lemma edgeCoeff_entry (hlc : ∀ j : Fin 30, ∃ L, loopPts (relWord j) = ptO :: L ∧ L.getLastD ptO = ptO)
    (d : ℤ × Fin 30 × (Fin 8 → ℤ)) (x y : H) :
    Chain2.edgeCoeff ((discTris d.2.1).map fun T =>
      (d.1, normalWord d.2.2 T.1, normalWord d.2.2 T.2.1, normalWord d.2.2 T.2.2)) x y = entrySum x y d := by
  obtain ⟨L, hL, hcl⟩ := hlc d.2.1
  have h1 : (discTris d.2.1).map (fun T =>
      (d.1, normalWord d.2.2 T.1, normalWord d.2.2 T.2.1, normalWord d.2.2 T.2.2)) =
      ((((ptO :: L).map (normalWord d.2.2)).zip (L.map (normalWord d.2.2))).map fun p =>
        (d.1, normalWord d.2.2 ptC2, p.1, p.2)) := by
    simp only [discTris, hL, List.tail_cons, List.map_map, List.zip_map]
    rfl
  rw [h1, List.map_cons]
  have h2 : (L.map (normalWord d.2.2)).getLastD (normalWord d.2.2 ptO) = normalWord d.2.2 ptO := by
    rw [getLastD_map_aux, hcl]
  have := edgeCoeff_cone d.1 (normalWord d.2.2 ptC2) (normalWord d.2.2 ptO) (L.map (normalWord d.2.2)) h2 x y
  rw [this]
  unfold entrySum
  rw [hL]
  simp only [List.map_cons, List.tail_cons]

lemma edgeCoeff_ident (hlc : ∀ j : Fin 30, ∃ L, loopPts (relWord j) = ptO :: L ∧ L.getLastD ptO = ptO)
    (k : Fin 20) (x y : H) :
    (identChain k).edgeCoeff x y = (((identData k)).map (entrySum x y)).sum := by
  unfold identChain
  rw [edgeCoeff_flatMap]
  congr 1
  apply List.map_congr_left
  intro d _
  exact edgeCoeff_entry hlc d x y

/-! ### Cancellation of index edge lists -/

/-- A pair of signed index edges cancels (same edge, opposite signs, or reversed edge, same sign). -/
def okPair (p : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)) : Bool :=
  (p.2.1 == -p.1.1 && p.2.2.1 == p.1.2.1 && p.2.2.2 == p.1.2.2) ||
  (p.2.1 == p.1.1 && p.2.2.1 == p.1.2.2 && p.2.2.2 == p.1.2.1)

lemma okPair_sum (φ : ℕ → ℕ → ℤ) (hanti : ∀ i j, φ j i = - φ i j) (p : (ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ))
    (h : okPair p = true) :
    p.1.1 * φ p.1.2.1 p.1.2.2 + p.2.1 * φ p.2.2.1 p.2.2.2 = 0 := by
  obtain ⟨⟨s, i, j⟩, ⟨s', i', j'⟩⟩ := p
  simp only [okPair, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · subst h1 h2 h3; ring
  · subst h1 h2 h3; simp only [hanti i' j']; ring

lemma sum_pairs_zero (φ : ℕ → ℕ → ℤ) (hanti : ∀ i j, φ j i = - φ i j) :
    ∀ (pairs : List ((ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ))), pairs.all okPair = true →
      (((pairs.flatMap fun p => [p.1, p.2]).map fun t => t.1 * φ t.2.1 t.2.2).sum = 0) := by
  intro pairs
  induction pairs with
  | nil => intro _; simp
  | cons p pairs ih =>
    intro h
    simp only [List.all_cons, Bool.and_eq_true] at h
    have e1 : ((p :: pairs).flatMap fun p => [p.1, p.2]) =
        p.1 :: p.2 :: pairs.flatMap (fun p => [p.1, p.2]) := by simp
    rw [e1]
    simp only [List.map_cons, List.sum_cons]
    have := okPair_sum φ hanti p h.1
    have ih' := ih h.2
    linarith

lemma sum_tag (ψ : ℕ → ℕ → ℤ) (s : ℤ) (l : List (ℕ × ℕ)) :
    ((l.map fun q => (s, q.1, q.2)).map fun t => t.1 * ψ t.2.1 t.2.2).sum =
      s * (l.map fun q => ψ q.1 q.2).sum := by
  rw [List.map_map, ← List.sum_map_mul_left]
  rfl

lemma sum_ents (ψ : ℕ → ℕ → ℤ) : ∀ ents : List (ℤ × List (ℕ × ℕ)),
    (ents.map fun e => e.1 * (e.2.map fun q => ψ q.1 q.2).sum).sum =
      (((ents.flatMap fun e => e.2.map fun q => (e.1, q.1, q.2))).map
        fun t => t.1 * ψ t.2.1 t.2.2).sum := by
  intro ents
  induction ents with
  | nil => simp
  | cons e ents ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, sum_tag]

lemma closed_of_ents (hlc : ∀ j : Fin 30, ∃ L, loopPts (relWord j) = ptO :: L ∧ L.getLastD ptO = ptO)
    (k : Fin 20) (pt : ℕ → H) (ents : List (ℤ × List (ℕ × ℕ)))
    (pairs : List ((ℤ × ℕ × ℕ) × (ℤ × ℕ × ℕ)))
    (hent : ∀ x y, ((identData k).map (entrySum x y)).sum =
      (ents.map fun e => e.1 * (e.2.map fun q => eE x y (pt q.1) (pt q.2)).sum).sum)
    (hperm : (ents.flatMap fun e => e.2.map fun q => (e.1, q.1, q.2)).Perm
      (pairs.flatMap fun p => [p.1, p.2]))
    (hok : pairs.all okPair = true) : (identChain k).IsClosed := by
  intro x y
  rw [edgeCoeff_ident hlc, hent]
  have h1 := sum_ents (fun i j => eE x y (pt i) (pt j)) ents
  rw [h1, (hperm.map _).sum_eq]
  exact sum_pairs_zero (fun i j => eE x y (pt i) (pt j)) (fun i j => eE_anti x y (pt i) (pt j)) pairs hok


end EinsteinSmallDiameter.Construction.PrequantumCert
