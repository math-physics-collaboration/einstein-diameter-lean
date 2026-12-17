import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux2

/-! Helper lemmas for the lemma F4 `inducedMaps_L` of `AtlasModelsDefsFields.lean`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace FieldsAux

/-- `a ∈ 2ℤ + δ`. -/
abbrev Eset (δ a : ℝ) : Prop := ∃ z : ℤ, a = 2 * z + δ

theorem Eset_step {ε δ c : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 0 ∨ δ = 1) (hc : ∃ w : ℤ, c = 2 * w) {a : ℝ}
    (ha : Eset δ a) : Eset δ (ε * a + c) := by
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨w, rfl⟩ := hc
  rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
  · exact ⟨z + w, by push_cast; ring⟩
  · exact ⟨z + w, by push_cast; ring⟩
  · exact ⟨-z + w, by push_cast; ring⟩
  · exact ⟨-z + w - 1, by push_cast; ring⟩

theorem Eset_step2 {ε δ w : ℝ} (hε : ε = 1 ∨ ε = -1) (hδ : δ = 0 ∨ δ = 1) (hw : ∃ w0 : ℤ, w = 2 * w0)
    {a : ℝ} (ha : Eset δ a) : Eset δ (ε * (a - w)) := by
  have : ε * (a - w) = ε * a + (-ε * w) := by ring
  rw [this]
  refine Eset_step hε hδ ?_ ha
  obtain ⟨w0, rfl⟩ := hw
  rcases hε with rfl | rfl
  · exact ⟨-w0, by push_cast; ring⟩
  · exact ⟨w0, by push_cast; ring⟩

/-- the parities `(δ₁, δ₂)` of the two normal offsets of family `f`. -/
def famδ (f : Fin 4) : ℝ × ℝ := ![((0 : ℝ), (0 : ℝ)), (1, 1), (0, 1), (0, 1)] f

theorem famδ_01 (f : Fin 4) : ((famδ f).1 = 0 ∨ (famδ f).1 = 1) ∧ ((famδ f).2 = 0 ∨ (famδ f).2 = 1) := by
  fin_cases f <;> simp [famδ]

theorem famOff_exists (f : Fin 4) (a b : ℝ) :
    (∃ m n : ℤ, famOff f m n = (a, b)) ↔ Eset (famδ f).1 a ∧ Eset (famδ f).2 b := by
  constructor
  · rintro ⟨m, n, h⟩
    fin_cases f <;> simp [famOff, famδ, Prod.ext_iff] at h ⊢ <;>
      exact ⟨⟨m, by linarith⟩, ⟨n, by linarith⟩⟩
  · rintro ⟨⟨m, h1⟩, ⟨n, h2⟩⟩
    refine ⟨m, n, ?_⟩
    fin_cases f <;> simp [famOff, famδ, Prod.ext_iff] at h1 h2 ⊢ <;> constructor <;> linarith

theorem famIJ_bIdx (f : Fin 4) : ∃ t1 t2 : Fin 4, (famIJ f).1 = bIdx t1 ∧ (famIJ f).2 = bIdx t2 := by
  fin_cases f
  · exact ⟨2, 3, rfl, rfl⟩
  · exact ⟨0, 1, rfl, rfl⟩
  · exact ⟨0, 3, rfl, rfl⟩
  · exact ⟨1, 2, rfl, rfl⟩

theorem sK_even (k : Fin 8) (t : Fin 4) : ∃ z : ℤ, (sK k t : ℝ) = 2 * z := by
  have : Even (sK k t) := by fin_cases k <;> fin_cases t <;> decide
  obtain ⟨z, hz⟩ := this
  exact ⟨z, by rw [hz]; push_cast; ring⟩

theorem W_even (k : Fin 8) (γ : Fin 4 → ℤ) (t : Fin 4) : ∃ w : ℤ, (2 * (γ t : ℝ) + sK k t) = 2 * w := by
  obtain ⟨z, hz⟩ := sK_even k t
  exact ⟨γ t + z, by rw [hz]; push_cast; ring⟩

theorem sgnR_pm (k : Fin 8) (c : Fin 7) : sgnR k c = 1 ∨ sgnR k c = -1 := by
  unfold sgnR; split_ifs <;> simp

theorem key (P : Params) (y : H) (s : ℝ) (hs : s ≠ 0) (g : AllowedMap) (k : Fin 8) (γ : Fin 4 → ℤ)
    (hA : g.A = signIso (sgnV k))
    (hb : ∀ i : Fin 4, E7.coord (bIdx i) g.b =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) - coordL P (bIdx i) * hY y (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s) (t : Fin 4) (p : E7) (a : ℝ) :
    E7.coord (bIdx t) (g.toFun p) = (coordL P (bIdx t) * a - coordL P (bIdx t) * hY y (bIdx t)) / s ↔
    E7.coord (bIdx t) p = (coordL P (bIdx t) * (sgnR k (bIdx t) * (a - (2 * (γ t : ℝ) + sK k t))) -
      coordL P (bIdx t) * hY y (bIdx t)) / s := by
  have e1 : E7.coord (bIdx t) (g.toFun p) = sgnR k (bIdx t) * E7.coord (bIdx t) p + E7.coord (bIdx t) g.b := by
    simp [AllowedMap.toFun, hA, GroupAux.coord_signIso, GroupAux.sgn, sgnR]
  rw [e1, hb t]
  rcases sgnR_pm k (bIdx t) with h | h <;> rw [h] <;> field_simp <;> constructor <;> intro h' <;> linarith

theorem plane_iff_of (P : Params) (y : H) (s : ℝ) (hs : s ≠ 0) (g : AllowedMap) (k : Fin 8) (γ : Fin 4 → ℤ)
    (hA : g.A = signIso (sgnV k))
    (hb : ∀ i : Fin 4, E7.coord (bIdx i) g.b =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) - coordL P (bIdx i) * hY y (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s)
    (f : Fin 4) (t1 t2 : Fin 4) (h1 : (famIJ f).1 = bIdx t1) (h2 : (famIJ f).2 = bIdx t2) (m n m' n' : ℤ)
    (h : famOff f m n = (sgnR k (bIdx t1) * ((famOff f m' n').1 - (2 * (γ t1 : ℝ) + sK k t1)),
      sgnR k (bIdx t2) * ((famOff f m' n').2 - (2 * (γ t2 : ℝ) + sK k t2)))) :
    ∀ p, p ∈ bplane P y s f m n ↔ g.toFun p ∈ bplane P y s f m' n' := by
  intro p
  simp only [bplane, FieldsAux.mem_cylPlane]
  rw [h1, h2, h]
  rw [key P y s hs g k γ hA hb t1 p, key P y s hs g k γ hA hb t2 p]

theorem plane_exists (P : Params) (y : H) (s : ℝ) (hs : s ≠ 0) (g : AllowedMap) (k : Fin 8) (γ : Fin 4 → ℤ)
    (hA : g.A = signIso (sgnV k))
    (hb : ∀ i : Fin 4, E7.coord (bIdx i) g.b =
      (sgnR k (bIdx i) * (coordL P (bIdx i) * hY y (bIdx i)) - coordL P (bIdx i) * hY y (bIdx i) +
        coordL P (bIdx i) * (2 * γ i + sK k i)) / s) (f : Fin 4) :
    (∀ m n : ℤ, ∃ m' n' : ℤ, ∀ p, p ∈ bplane P y s f m n ↔ g.toFun p ∈ bplane P y s f m' n') ∧
    (∀ m' n' : ℤ, ∃ m n : ℤ, ∀ p, p ∈ bplane P y s f m n ↔ g.toFun p ∈ bplane P y s f m' n') := by
  obtain ⟨t1, t2, h1, h2⟩ := famIJ_bIdx f
  obtain ⟨hd1, hd2⟩ := famδ_01 f
  have hsq : ∀ ε a : ℝ, (ε = 1 ∨ ε = -1) → ε * (ε * a) = a := by
    intro ε a h; rcases h with rfl | rfl <;> ring
  constructor
  · intro m n
    have hm := famOff_exists f (famOff f m n).1 (famOff f m n).2 |>.1 ⟨m, n, rfl⟩
    obtain ⟨m', n', hmn⟩ := (famOff_exists f (sgnR k (bIdx t1) * (famOff f m n).1 + (2 * (γ t1 : ℝ) + sK k t1))
      (sgnR k (bIdx t2) * (famOff f m n).2 + (2 * (γ t2 : ℝ) + sK k t2))).2
      ⟨Eset_step (sgnR_pm k _) hd1 (W_even k γ t1) hm.1, Eset_step (sgnR_pm k _) hd2 (W_even k γ t2) hm.2⟩
    refine ⟨m', n', plane_iff_of P y s hs g k γ hA hb f t1 t2 h1 h2 m n m' n' ?_⟩
    rw [hmn]
    refine Prod.ext ?_ ?_
    · simp only [add_sub_cancel_right]; exact (hsq _ _ (sgnR_pm k _)).symm
    · simp only [add_sub_cancel_right]; exact (hsq _ _ (sgnR_pm k _)).symm
  · intro m' n'
    have hm := famOff_exists f (famOff f m' n').1 (famOff f m' n').2 |>.1 ⟨m', n', rfl⟩
    obtain ⟨m, n, hmn⟩ := (famOff_exists f (sgnR k (bIdx t1) * ((famOff f m' n').1 - (2 * (γ t1 : ℝ) + sK k t1)))
      (sgnR k (bIdx t2) * ((famOff f m' n').2 - (2 * (γ t2 : ℝ) + sK k t2)))).2
      ⟨Eset_step2 (sgnR_pm k _) hd1 (W_even k γ t1) hm.1, Eset_step2 (sgnR_pm k _) hd2 (W_even k γ t2) hm.2⟩
    exact ⟨m, n, plane_iff_of P y s hs g k γ hA hb f t1 t2 h1 h2 m n m' n' hmn⟩

theorem inducedMaps_L' (P : Params) (y : H) (s : ℝ) (hs : s ≠ 0) :
    ∀ g ∈ inducedMaps P y s,
      g.toFun '' (⋃ Q ∈ mdlLall P y s, (Q : Set E7)) = ⋃ Q ∈ mdlLall P y s, (Q : Set E7) := by
  rintro g ⟨k, γ, -, -, hA, hb⟩
  ext x
  simp only [Set.mem_image, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨p, ⟨Q, ⟨q, rfl⟩, hp⟩, rfl⟩
    obtain ⟨m', n', H⟩ := (plane_exists P y s hs g k γ hA hb q.1).1 q.2.1 q.2.2
    exact ⟨_, ⟨(q.1, m', n'), rfl⟩, (H p).1 hp⟩
  · rintro ⟨Q, ⟨q, rfl⟩, hx⟩
    obtain ⟨m, n, H⟩ := (plane_exists P y s hs g k γ hA hb q.1).2 q.2.1 q.2.2
    have hgx : g.toFun (g.A.symm (x - g.b)) = x := by simp [AllowedMap.toFun]
    refine ⟨g.A.symm (x - g.b), ⟨_, ⟨(q.1, m, n), rfl⟩, ?_⟩, hgx⟩
    exact (H _).2 (by rw [hgx]; exact hx)

end FieldsAux
end Approx
end EinsteinSmallDiameter
