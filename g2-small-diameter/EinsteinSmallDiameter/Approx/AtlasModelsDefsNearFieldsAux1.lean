import EinsteinSmallDiameter.Approx.AtlasModelsDefsNear
import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux2

/-! Helper lemmas for the lemmas NF1, NF2, NF5, NF6 of `AtlasModelsDefsNearFields.lean`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace NearAux

theorem mem_cylPlane3 (i j k : Fin 7) (a b c : ℝ) (p : E7) :
    p ∈ cylPlane3 i j k a b c ↔ E7.coord i p = a ∧ E7.coord j p = b ∧ E7.coord k p = c := Iff.rfl

theorem cylPlane3_nonempty (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) :
    (cylPlane3 i j k a b c : Set E7).Nonempty := by
  refine ⟨a • E7.e i + b • E7.e j + c • E7.e k, ?_⟩
  show a • E7.e i + b • E7.e j + c • E7.e k ∈ cylPlane3 i j k a b c
  rw [mem_cylPlane3]
  simp [hij, Ne.symm hij, hik, Ne.symm hik, hjk, Ne.symm hjk]

theorem cylPlane3_codim' (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) :
    Module.finrank ℝ (cylPlane3 i j k a b c).direction + 2 ≤ 7 := by
  let T : E7 →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun p => ![E7.coord i p, E7.coord j p, E7.coord k p]
      map_add' := fun p q => by ext l; fin_cases l <;> simp
      map_smul' := fun c p => by ext l; fin_cases l <;> simp }
  have hsurj : Function.Surjective T := by
    intro w
    refine ⟨(w 0) • E7.e i + (w 1) • E7.e j + (w 2) • E7.e k, ?_⟩
    ext l; fin_cases l <;> simp [T, hij, Ne.symm hij, hik, Ne.symm hik, hjk, Ne.symm hjk]
  have hdir : (cylPlane3 i j k a b c).direction ≤ LinearMap.ker T := by
    obtain ⟨p, hp⟩ := cylPlane3_nonempty i j k hij hik hjk a b c
    intro v hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨p, hp⟩] at hv
    obtain ⟨p1, h1, p2, h2, rfl⟩ := hv
    have h1' : p1 ∈ cylPlane3 i j k a b c := h1
    have h2' : p2 ∈ cylPlane3 i j k a b c := h2
    rw [mem_cylPlane3] at h1' h2'
    rw [LinearMap.mem_ker]
    ext l; fin_cases l <;> simp [T, h1'.1, h1'.2.1, h1'.2.2, h2'.1, h2'.2.1, h2'.2.2]
  have h7 : Module.finrank ℝ E7 = 7 := G2.finrank_E7.out
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hr : Module.finrank ℝ (LinearMap.range T) = 3 := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top]; simp
  have := Submodule.finrank_mono hdir
  omega

theorem mem_circV {u : E7} : u ∈ circV ↔ ∀ a : Fin 6, E7.coord a.succ u = 0 := by
  simp only [circV, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ a
    fin_cases a <;> simpa
  · intro h
    exact ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩

theorem circV_coord {u : E7} (hu : u ∈ circV) (c : Fin 7) (hc : 1 ≤ c.val) : E7.coord c u = 0 := by
  have := mem_circV.1 hu
  obtain ⟨a, rfl⟩ : ∃ a : Fin 6, a.succ = c := by
    refine ⟨⟨c.val - 1, by omega⟩, ?_⟩
    ext; simp; omega
  exact this a

theorem cyl3_transl (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 1 ≤ i.val) (hj : 1 ≤ j.val) (hk : 1 ≤ k.val) (a b c : ℝ) :
    circV ≤ (cylPlane3 i j k a b c).direction := by
  intro u hu
  obtain ⟨p, hp⟩ := cylPlane3_nonempty i j k hij hik hjk a b c
  rw [← AffineSubspace.vadd_mem_iff_mem_direction u hp]
  show u + p ∈ cylPlane3 i j k a b c
  have hp' : p ∈ cylPlane3 i j k a b c := hp
  rw [mem_cylPlane3] at hp' ⊢
  simp [hp'.1, hp'.2.1, hp'.2.2, circV_coord hu i hi, circV_coord hu j hj, circV_coord hu k hk]

theorem arrL_cases (P : Params) (fr : ArrFrame) (s : ℝ) {Q : AffineSubspace ℝ E7} (hQ : Q ∈ arrL P fr s) :
    (∃ j, Q = arrOwn P fr s j) ∨ ∃ j, Q = arrPar P fr s j := by
  rcases hQ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · exact Or.inr ⟨j, rfl⟩

theorem cylPlane3_codim_ok (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b c : ℝ) :
    Module.finrank ℝ (cylPlane3 i j k a b c).direction + 2 ≤ 7 := cylPlane3_codim' i j k hij hik hjk a b c

theorem arrL_transl' (P : Params) (fr : ArrFrame) (s : ℝ) : ∀ Q ∈ arrL P fr s, circV ≤ Q.direction := by
  intro Q hQ
  rcases arrL_cases P fr s hQ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · exact cyl3_transl 4 5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _
  · exact cyl3_transl 2 3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ _ _

theorem v16_add_circ (v u : E7) (hu : u ∈ circV) : v16 (v + u) = v16 v := by
  ext a
  simp [v16, circV_coord hu a.succ (by simp)]

theorem reflAllowed (b : E7) : ∃ g : AllowedMap, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = b := by
  have h := signFg_fix_phi _ (FieldsAux.signIso_sgnV_mem 0)
  rw [FieldsAux.signIso_zero] at h
  exact ⟨⟨LinearIsometryEquiv.refl ℝ E7, b, h⟩, rfl, rfl⟩

theorem arrAllowed_transl' (P : Params) (fr : ArrFrame) (s : ℝ) :
    ∀ u ∈ circV, ∃ g ∈ arrAllowed P fr s, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  intro u hu
  obtain ⟨g, hA, hb⟩ := reflAllowed u
  refine ⟨g, ⟨⟨0, ?_⟩, 1, one_mem _, ?_⟩, hA, hb⟩
  · rw [hA, FieldsAux.signIso_zero]
  · intro v
    have : g.toFun v = v + u := by simp [AllowedMap.toFun, hA, hb]
    rw [this]
    simp [arrPt, v16_add_circ v u hu]

theorem trivMaps_transl' : ∀ u ∈ (⊥ : Submodule ℝ E7), ∃ g ∈ trivMaps, g.A = LinearIsometryEquiv.refl ℝ E7 ∧ g.b = u := by
  intro u hu
  rw [Submodule.mem_bot] at hu
  subst hu
  obtain ⟨g, hA, hb⟩ := reflAllowed 0
  exact ⟨g, ⟨hA, hb⟩, hA, hb⟩

end NearAux
end Approx
end EinsteinSmallDiameter
