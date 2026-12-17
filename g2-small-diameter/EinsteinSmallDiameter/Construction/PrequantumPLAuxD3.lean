import EinsteinSmallDiameter.Construction.PrequantumPLAux0

/-!
# Relator discs avoid the planes, part 3

One lemma per triangle: the closed triangle lies in `H°` (exact rational interval + linear arithmetic).
Generated file.
-/

namespace EinsteinSmallDiameter.Construction.PrequantumCert
open EinsteinSmallDiameter.Nil

lemma disc_9_3 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_10_0 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -2 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    omega
lemma disc_10_1 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-229 / 1729, 24 / 11, 3 / 13, -29 / 17, 7 / 19, 531 / 437⟩ ⟨-569 / 1729, 46 / 11, -3 / 13, -29 / 17, -7 / 19, -853 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 0 := ilt (by push_cast; linarith); have a2 : -2 < a := ilt (by push_cast; linarith)
    omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 5 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 ∨ a = 3 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 5 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 ∨ a = 4 := (by omega); rcases ha with rfl | rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 0 := ilt (by push_cast; linarith); have b2 : -2 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
lemma disc_10_2 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-569 / 1729, 46 / 11, -3 / 13, -29 / 17, -7 / 19, -853 / 437⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -2 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith)
        omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 5 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 ∨ a = 3 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 5 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 ∨ a = 4 := (by omega); rcases ha with rfl | rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -2 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
lemma disc_10_3 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_11_0 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 2 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith)
    omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith)
        omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_11_1 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, 45 / 19, 417 / 391⟩ ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, -4657 / 7429⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 2 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_11_2 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, -4657 / 7429⟩ ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 10201 / 7429⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    omega
lemma disc_11_3 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 10201 / 7429⟩ ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 25059 / 7429⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-2) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    omega
lemma disc_11_4 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, 31 / 19, 25059 / 7429⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = (-1) ∨ c = 1 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith)
        omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_11_5 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_12_0 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -2 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith)
    omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -2 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith)
        omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_12_1 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 29 / 13, 5 / 17, -31 / 19, 417 / 391⟩ ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -4657 / 7429⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-2) ∨ b = 0 := (by omega); rcases hb with rfl | rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 3 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith); have ha : a = 2 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_12_2 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -4657 / 7429⟩ ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -19515 / 7429⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-2) ∨ b = 0 := (by omega); rcases hb with rfl | rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-2) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-2) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 1 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 2 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    omega
lemma disc_12_3 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨127 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -19515 / 7429⟩ ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -34373 / 7429⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-2) ∨ b = 0 := (by omega); rcases hb with rfl | rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : 0 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : 0 < c := ilt (by push_cast; linarith); have hc : c = 2 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-2) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : 0 < a := ilt (by push_cast; linarith)
    omega
lemma disc_12_4 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨309 / 91, 24 / 11, 23 / 13, 5 / 17, -45 / 19, -34373 / 7429⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-2) ∨ b = 0 := (by omega); rcases hb with rfl | rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -5 < c := ilt (by push_cast; linarith); have hc : c = (-4) ∨ c = (-2) := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 2 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 1 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -3 < c := ilt (by push_cast; linarith); have hc : c = (-1) := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 4 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -3 < b := ilt (by push_cast; linarith); have hb : b = (-1) := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 0 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith)
        omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 2 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_12_5 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_13_0 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨1 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 11 / 23⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_13_1 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨-55 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, -531 / 437⟩ ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, 343 / 437⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 1 := ilt (by push_cast; linarith); have c2 : -2 < c := ilt (by push_cast; linarith); have hc : c = 0 := (by omega); rcases hc with rfl
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
lemma disc_13_2 : triSet ⟨3 / 29, -5 / 31, 7 / 37, -2 / 41, 9 / 43, -4 / 47⟩ ⟨127 / 91, 24 / 11, -3 / 13, 5 / 17, -7 / 19, 343 / 437⟩ ⟨15 / 7, 2 / 11, 3 / 13, 5 / 17, 7 / 19, 57 / 23⟩ ⊆ Hcirc := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩ ⟨F, a, b, c, hpar, hy⟩
  cases F <;> simp only [plane, Fam.par, Set.mem_ofPred_eq, affComb] at hy hpar
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith); have hb : b = 0 := (by omega); rcases hb with rfl
      · push_cast at h1 h2 h3
        have c1 : c < 3 := ilt (by push_cast; linarith); have c2 : -1 < c := ilt (by push_cast; linarith); have hc : c = 0 ∨ c = 2 := (by omega); rcases hc with rfl | rfl
        · push_cast at h1 h2 h3
          linarith
        · push_cast at h1 h2 h3
          linarith
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 1 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 3 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 ∨ a = 2 := (by omega); rcases ha with rfl | rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega
  · obtain ⟨h1, h2, h3⟩ := hy
    obtain ⟨p1, p2, p3⟩ := hpar
    have a1 : a < 1 := ilt (by push_cast; linarith); have a2 : -1 < a := ilt (by push_cast; linarith); have ha : a = 0 := (by omega); rcases ha with rfl
    · push_cast at h1 h2 h3
      have b1 : b < 1 := ilt (by push_cast; linarith); have b2 : -1 < b := ilt (by push_cast; linarith)
      omega

end EinsteinSmallDiameter.Construction.PrequantumCert
