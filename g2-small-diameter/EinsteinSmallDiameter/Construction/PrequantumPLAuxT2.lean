import EinsteinSmallDiameter.Construction.PrequantumPLAux0

/-!
# Detector tetrahedra, part 1

One lemma per tetrahedron of the cone over the detector identity: the plane points are excluded or equal to the unique hit; hit lemmas record interior, plane membership and the sign of `T_F`.
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma tet_0 : ∀ y ∈ tetSet ptC3 ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩, y ∈ planeSet → y = ⟨218383930632771850704 / 95050338937906208567, 110505264102378473270810 / 100648303636407105797867, 2, 1, 28283252756959433570 / 95050338937906208567, 28888745597385010031441851 / 7500707396606992636647671⟩ := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  rw [ptC3_eq]
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 1 ∨ c = 3 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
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
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          have es : s = 2230994249768326983 / 10005298835569074586 := (by linarith); have et : t = 7283103681301279247 / 20010597671138149172 := (by linarith); have eu : u = 6414629056589134875 / 20010597671138149172 := (by linarith)
          subst es et eu
          simp only [affComb3, H.mk.injEq]
          norm_num
lemma tet_1 : ∀ y ∈ tetSet ptC3 ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩ ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = (-1) ∨ c = 1 ∨ c = 3 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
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
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_2 : ∀ y ∈ tetSet ptC3 ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ⟨-1 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, -417 / 391⟩ ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = (-1) ∨ c = 1 ∨ c = 3 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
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
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_3 : ∀ y ∈ tetSet ptC3 ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ⟨1825 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 27267 / 7429⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 7 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 ∨ c = 4 ∨ c = 6 := (by omega); rcases hc with rfl | rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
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
        have c1 : c < 5 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 1 ∨ c = 3 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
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
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_4 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩, y ∉ planeSet := by
  rintro y ⟨s, t, u, hs, ht, hu, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  rw [ptC3_eq] at hy
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb3] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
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
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          exfalso; linarith
lemma tet_5 : ∀ y ∈ tetSet ptC3 ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨2319 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 531 / 437⟩ ⟨5777 / 1729, 24 / 11, 3 / 13, 39 / 17, 7 / 19, 1405 / 437⟩, y ∉ planeSet := by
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
lemma hit_0 : ⟨218383930632771850704 / 95050338937906208567, 110505264102378473270810 / 100648303636407105797867, 2, 1, 28283252756959433570 / 95050338937906208567, 28888745597385010031441851 / 7500707396606992636647671⟩ ∈ tetOpen ptC3 ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩ ∧
    (∃ a b d : ℤ, Fam.F2.par a b d ∧ ⟨218383930632771850704 / 95050338937906208567, 110505264102378473270810 / 100648303636407105797867, 2, 1, 28283252756959433570 / 95050338937906208567, 28888745597385010031441851 / 7500707396606992636647671⟩ ∈ plane Fam.F2 a b d) ∧
    TF Fam.F2 ⟨218383930632771850704 / 95050338937906208567, 110505264102378473270810 / 100648303636407105797867, 2, 1, 28283252756959433570 / 95050338937906208567, 28888745597385010031441851 / 7500707396606992636647671⟩ (vsub ⟨124277 / 46139, 67 / 31, 81 / 37, 84 / 41, 9 / 43, 546988 / 82861⟩ ptC3) (vsub ⟨5283 / 1729, 20 / 11, 29 / 13, 29 / 17, 7 / 19, 42125 / 7429⟩ ptC3) (vsub ⟨13 / 7, -2 / 11, 29 / 13, -5 / 17, 7 / 19, 365 / 391⟩ ptC3) < 0 := by
  refine ⟨⟨2230994249768326983 / 10005298835569074586, 7283103681301279247 / 20010597671138149172, 6414629056589134875 / 20010597671138149172, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩, ⟨2, 1, 2, by simp [Fam.par], ?_⟩, ?_⟩
  · rw [ptC3_eq]; simp only [affComb3, H.mk.injEq]; norm_num
  · simp only [plane, Set.mem_ofPred_eq]; norm_num
  · norm_num [TF, det3, etaAt, vsub, ptC3_eq, Matrix.det_fin_three]

end EinsteinSmallDiameter.Construction.PrequantumCert
