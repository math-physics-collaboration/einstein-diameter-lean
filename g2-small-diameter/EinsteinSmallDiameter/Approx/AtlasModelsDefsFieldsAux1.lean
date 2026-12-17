import EinsteinSmallDiameter.Approx.AtlasModelsDefs

/-! Helper lemmas for the lemmas F1, F2, F5, F7 of `AtlasModelsDefsFields.lean`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace FieldsAux

theorem mem_cylPlane (i j : Fin 7) (a b : ℝ) (p : E7) :
    p ∈ cylPlane i j a b ↔ E7.coord i p = a ∧ E7.coord j p = b := Iff.rfl

theorem cylPlane_nonempty (i j : Fin 7) (hij : i ≠ j) (a b : ℝ) : (cylPlane i j a b : Set E7).Nonempty := by
  refine ⟨a • E7.e i + b • E7.e j, ?_⟩
  show a • E7.e i + b • E7.e j ∈ cylPlane i j a b
  rw [mem_cylPlane]
  simp [hij, Ne.symm hij]

theorem mem_fibreV {u : E7} : u ∈ fibreV ↔
    E7.coord 2 u = 0 ∧ E7.coord 3 u = 0 ∧ E7.coord 4 u = 0 ∧ E7.coord 5 u = 0 := by
  simp only [fibreV, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  tauto

theorem fibreV_coord {u : E7} (hu : u ∈ fibreV) (c : Fin 7) (hc : 2 ≤ c.val ∧ c.val ≤ 5) :
    E7.coord c u = 0 := by
  obtain ⟨h2, h3, h4, h5⟩ := mem_fibreV.1 hu
  fin_cases c <;> simp at hc <;> assumption

theorem cyl_transl (i j : Fin 7) (hij : i ≠ j) (hi : 2 ≤ i.val ∧ i.val ≤ 5) (hj : 2 ≤ j.val ∧ j.val ≤ 5)
    (a b : ℝ) : fibreV ≤ (cylPlane i j a b).direction := by
  intro u hu
  obtain ⟨p, hp⟩ := cylPlane_nonempty i j hij a b
  rw [← AffineSubspace.vadd_mem_iff_mem_direction u hp]
  show u + p ∈ cylPlane i j a b
  have hp' : p ∈ cylPlane i j a b := hp
  rw [mem_cylPlane] at hp' ⊢
  simp [hp'.1, hp'.2, fibreV_coord hu i hi, fibreV_coord hu j hj]

theorem famIJ_prop (f : Fin 4) :
    (famIJ f).1 ≠ (famIJ f).2 ∧ (2 ≤ (famIJ f).1.val ∧ (famIJ f).1.val ≤ 5) ∧
      (2 ≤ (famIJ f).2.val ∧ (famIJ f).2.val ≤ 5) := by
  fin_cases f <;> simp [famIJ]

theorem bplane_eq (P : Params) (y : H) (s : ℝ) (f : Fin 4) (m n : ℤ) :
    ∃ a b, bplane P y s f m n = cylPlane (famIJ f).1 (famIJ f).2 a b := ⟨_, _, rfl⟩

theorem cylPlane_codim' (i j : Fin 7) (hij : i ≠ j) (a b : ℝ) :
    Module.finrank ℝ (cylPlane i j a b).direction + 2 ≤ 7 := by
  let T : E7 →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun p => ![E7.coord i p, E7.coord j p]
      map_add' := fun p q => by ext k; fin_cases k <;> simp
      map_smul' := fun c p => by ext k; fin_cases k <;> simp }
  have hsurj : Function.Surjective T := by
    intro w
    refine ⟨(w 0) • E7.e i + (w 1) • E7.e j, ?_⟩
    ext k; fin_cases k <;> simp [T, hij, Ne.symm hij]
  have hdir : (cylPlane i j a b).direction ≤ LinearMap.ker T := by
    obtain ⟨p, hp⟩ := cylPlane_nonempty i j hij a b
    intro v hv
    rw [AffineSubspace.mem_direction_iff_eq_vsub ⟨p, hp⟩] at hv
    obtain ⟨p1, h1, p2, h2, rfl⟩ := hv
    have h1' : p1 ∈ cylPlane i j a b := h1
    have h2' : p2 ∈ cylPlane i j a b := h2
    rw [mem_cylPlane] at h1' h2'
    rw [LinearMap.mem_ker]
    ext k; fin_cases k <;> simp [T, h1'.1, h1'.2, h2'.1, h2'.2]
  have h7 : Module.finrank ℝ E7 = 7 := G2.finrank_E7.out
  have hrk := LinearMap.finrank_range_add_finrank_ker T
  have hr : Module.finrank ℝ (LinearMap.range T) = 2 := by
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top]; simp
  have := Submodule.finrank_mono hdir
  omega

end FieldsAux
end Approx
end EinsteinSmallDiameter
