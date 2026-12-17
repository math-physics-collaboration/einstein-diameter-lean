import EinsteinSmallDiameter.Construction.PrequantumPLAux0

/-!
# Detector tetrahedra, part 3

One lemma per tetrahedron of the cone over the detector identity: the plane points are excluded or equal to the unique hit; hit lemmas record interior, plane membership and the sign of `T_F`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma tet_12 : ∀ y ∈ tetSet ptC3 ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_13 : ∀ y ∈ tetSet ptC3 ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_14 : ∀ y ∈ tetSet ptC3 ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩, y ∈ planeSet → y = ⟨416913393296372110975335087 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  rw [ptC3_eq]
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 6 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 1 ∨ c = 3 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          have es : s = 21954727 / 175441643 := (by linarith); have et : t = 11355174794206873756929 / 37503277719895807246687 := (by linarith); have eu : u = 2261453771506097245847 / 37503277719895807246687 := (by linarith)
          subst es et eu
          simp only [affComb3, H.mk.injEq]
          norm_num
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_15 : ∀ y ∈ tetSet ptC3 ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩, y ∈ planeSet → y = ⟨905594695739859129978531531 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  rw [ptC3_eq]
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 6 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 1 ∨ c = 3 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          have es : s = 21954727 / 175441643 := (by linarith); have et : t = 2261453771506097245847 / 37503277719895807246687 := (by linarith); have eu : u = 11355174794206873756929 / 37503277719895807246687 := (by linarith)
          subst es et eu
          simp only [affComb3, H.mk.injEq]
          norm_num
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_16 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith)
    exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
lemma tet_17 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩ ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith)
    exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
lemma hit_14 : ⟨416913393296372110975335087 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ ∈ tetOpen ptC3 ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ∧
    (∃ a b d : ℤ, Fam.F3.par a b d ∧ ⟨416913393296372110975335087 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ ∈ plane Fam.F3 a b d) ∧
    TF Fam.F3 ⟨416913393296372110975335087 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ (vsub ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ptC3) (vsub ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ptC3) (vsub ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ptC3) > 0 := by
  refine ⟨⟨21954727 / 175441643, 11355174794206873756929 / 37503277719895807246687, 2261453771506097245847 / 37503277719895807246687, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, ⟨1, 1, 1, by simp [Fam.par], ?_⟩, ?_⟩
  · rw [ptC3_eq]; simp only [affComb3, H.mk.injEq]; norm_num
  · simp only [plane, Set.mem_ofPred_eq]; norm_num
  · norm_num [TF, det3, etaAt, vsub, ptC3_eq, Matrix.det_fin_three]
lemma hit_15 : ⟨905594695739859129978531531 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ ∈ tetOpen ptC3 ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ∧
    (∃ a b d : ℤ, Fam.F3.par a b d ∧ ⟨905594695739859129978531531 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ ∈ plane Fam.F3 a b d) ∧
    TF Fam.F3 ⟨905594695739859129978531531 / 403497764988358990167105433, 1, 1, 7925984590012 / 8192949286457, 1554508362167 / 10176843385501, 1007604983377174016 / 475248409259511199⟩ (vsub ⟨216555 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 381266 / 82861⟩ ptC3) (vsub ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ptC3) (vsub ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ptC3) < 0 := by
  refine ⟨⟨21954727 / 175441643, 2261453771506097245847 / 37503277719895807246687, 11355174794206873756929 / 37503277719895807246687, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, ⟨1, 1, 1, by simp [Fam.par], ?_⟩, ?_⟩
  · rw [ptC3_eq]; simp only [affComb3, H.mk.injEq]; norm_num
  · simp only [plane, Set.mem_ofPred_eq]; norm_num
  · norm_num [TF, det3, etaAt, vsub, ptC3_eq, Matrix.det_fin_three]

end EinsteinSmallDiameter.Construction.PrequantumCert
