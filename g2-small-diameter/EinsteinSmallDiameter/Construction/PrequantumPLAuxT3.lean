import EinsteinSmallDiameter.Construction.PrequantumPLAux0

/-!
# Detector tetrahedra, part 2

One lemma per tetrahedron of the cone over the detector identity: the plane points are excluded or equal to the unique hit; hit lemmas record interior, plane membership and the sign of `T_F`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma tet_6 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩ ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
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
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_7 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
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
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
lemma tet_8 : ∀ y ∈ tetSet ptC3 ⟨308833 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 215544 / 82861⟩ ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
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
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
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
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_9 : ∀ y ∈ tetSet ptC3 ⟨308833 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 215544 / 82861⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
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
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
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
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_10 : ∀ y ∈ tetSet ptC3 ⟨308833 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 215544 / 82861⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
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
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_11 : ∀ y ∈ tetSet ptC3 ⟨308833 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 215544 / 82861⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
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
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith

end EinsteinSmallDiameter.Construction.PrequantumCert
