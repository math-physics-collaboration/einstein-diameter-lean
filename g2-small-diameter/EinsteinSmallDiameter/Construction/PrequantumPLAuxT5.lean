import EinsteinSmallDiameter.Construction.PrequantumPLAux0

/-!
# Detector tetrahedra, part 4

One lemma per tetrahedron of the cone over the detector identity: the plane points are excluded or equal to the unique hit; hit lemmas record interior, plane membership and the sign of `T_F`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma tet_18 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩ ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩, y ∉ planeSet := by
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
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
lemma tet_19 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩, y ∉ planeSet := by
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
lemma tet_20 : ∀ y ∈ tetSet ptC3 ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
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
lemma tet_21 : ∀ y ∈ tetSet ptC3 ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩ ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩, y ∈ planeSet → y = ⟨12376401955046085601017166327 / 4730477393621687754501089313, 1, 1, 93239623142944 / 96051489622977, 7046357810113 / 39770007627287, 824065651216126730 / 5571658758560026839⟩ := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  rw [ptC3_eq]
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          have es : s = 21954727 / 685607041 := (by linarith); have et : t = 165629831007097145858447 / 439676307614247397946007 := (by linarith); have eu : u = 15332202034919633751843 / 146558769204749132648669 := (by linarith)
          subst es et eu
          simp only [affComb3, H.mk.injEq]
          norm_num
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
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
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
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
lemma tet_22 : ∀ y ∈ tetSet ptC3 ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩, y ∉ planeSet := by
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
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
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
lemma tet_23 : ∀ y ∈ tetSet ptC3 ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩ ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, y ∉ planeSet := by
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
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      exfalso; omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma hit_21 : ⟨12376401955046085601017166327 / 4730477393621687754501089313, 1, 1, 93239623142944 / 96051489622977, 7046357810113 / 39770007627287, 824065651216126730 / 5571658758560026839⟩ ∈ tetOpen ptC3 ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩ ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ∧
    (∃ a b d : ℤ, Fam.F3.par a b d ∧ ⟨12376401955046085601017166327 / 4730477393621687754501089313, 1, 1, 93239623142944 / 96051489622977, 7046357810113 / 39770007627287, 824065651216126730 / 5571658758560026839⟩ ∈ plane Fam.F3 a b d) ∧
    TF Fam.F3 ⟨12376401955046085601017166327 / 4730477393621687754501089313, 1, 1, 93239623142944 / 96051489622977, 7046357810113 / 39770007627287, 824065651216126730 / 5571658758560026839⟩ (vsub ⟨41545 / 46139, 57 / 31, 7 / 37, 80 / 41, 9 / 43, 674 / 2021⟩ ptC3) (vsub ⟨8741 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, -2449 / 7429⟩ ptC3) (vsub ⟨12199 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 12409 / 7429⟩ ptC3) > 0 := by
  refine ⟨⟨21954727 / 685607041, 165629831007097145858447 / 439676307614247397946007, 15332202034919633751843 / 146558769204749132648669, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, ⟨1, 1, -1, by simp [Fam.par], ?_⟩, ?_⟩
  · rw [ptC3_eq]; simp only [affComb3, H.mk.injEq]; norm_num
  · simp only [plane, Set.mem_ofPred_eq]; norm_num
  · norm_num [TF, det3, etaAt, vsub, ptC3_eq, Matrix.det_fin_three]

end EinsteinSmallDiameter.Construction.PrequantumCert
