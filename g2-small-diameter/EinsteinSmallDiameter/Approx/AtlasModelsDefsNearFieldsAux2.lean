import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearFieldsAux1
import EinsteinSmallDiameter.Approx.AtlasModelsDefsFieldsAux4

/-! Helper lemmas for the lemma NF3 `arrL_locFin` of `AtlasModelsDefsNearFields.lean`. -/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace NearAux

theorem int_ball_card (c ρ : ℝ) (hc : 0 < c) :
    {j : ℤ | |c * j - ρ| < 1}.Finite ∧ {j : ℤ | |c * j - ρ| < 1}.ncard ≤ ⌈2 / c⌉₊ + 1 := by
  have hsub : {j : ℤ | |c * j - ρ| < 1} ⊆
      ↑(Finset.Icc (⌊(ρ - 1) / c⌋ + 1) (⌈(ρ + 1) / c⌉ - 1)) := by
    intro j hj
    have hj' := abs_lt.1 (show |c * j - ρ| < 1 from hj)
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : (ρ - 1) / c < j := by rw [div_lt_iff₀ hc]; linarith
      have := Int.floor_lt.2 this
      omega
    · have : (j : ℝ) < (ρ + 1) / c := by rw [lt_div_iff₀ hc]; linarith
      have := Int.lt_ceil.2 this
      omega
  have hfin := (Finset.finite_toSet _).subset hsub
  refine ⟨hfin, (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_⟩
  rw [Set.ncard_coe_finset, Int.card_Icc]
  have h1 : (⌈(ρ + 1) / c⌉ : ℝ) < (ρ + 1) / c + 1 := Int.ceil_lt_add_one _
  have h2 : (ρ - 1) / c - 1 < (⌊(ρ - 1) / c⌋ : ℝ) := Int.sub_one_lt_floor _
  have h3 : (⌈(ρ + 1) / c⌉ : ℝ) - ⌊(ρ - 1) / c⌋ < (2 / c : ℝ) + 2 := by
    have : (ρ + 1) / c - (ρ - 1) / c = 2 / c := by field_simp; ring
    linarith
  have h4 : (2 / c : ℝ) ≤ ⌈2 / c⌉₊ := Nat.le_ceil _
  have h5 : ((⌈(ρ + 1) / c⌉ - ⌊(ρ - 1) / c⌋ : ℤ) : ℝ) < ((⌈2 / c⌉₊ + 2 : ℕ) : ℝ) := by
    push_cast; linarith
  have h6 : (⌈(ρ + 1) / c⌉ - ⌊(ρ - 1) / c⌋ : ℤ) < ((⌈2 / c⌉₊ + 2 : ℕ) : ℤ) := by exact_mod_cast h5
  omega

theorem arrOwn_mem (P : Params) (fr : ArrFrame) (s : ℝ) (j : ℤ) (p : E7) :
    p ∈ arrOwn P fr s j ↔ E7.coord 4 p = -E7.coord 4 (arrXi fr s) ∧ E7.coord 5 p = -E7.coord 5 (arrXi fr s) ∧
      E7.coord 6 p = 2 * j * P.LT / s - E7.coord 6 (arrXi fr s) := Iff.rfl

theorem arrPar_mem (P : Params) (fr : ArrFrame) (s : ℝ) (j : ℤ) (p : E7) :
    p ∈ arrPar P fr s j ↔ E7.coord 2 p = -E7.coord 2 (arrXi fr s) ∧ E7.coord 3 p = -E7.coord 3 (arrXi fr s) ∧
      E7.coord 6 p = (2 * j + 1) * P.LT / s - E7.coord 6 (arrXi fr s) := Iff.rfl

theorem arrL_locFin' (P : Params) (fr : ArrFrame) (s : ℝ) (hs : 0 < s) (x : E7) :
    {Q ∈ arrL P fr s | ((Q : Set E7) ∩ ball x 1).Nonempty}.Finite ∧
      {Q ∈ arrL P fr s | ((Q : Set E7) ∩ ball x 1).Nonempty}.ncard ≤ arrN₀ P s := by
  have hLT := P.LT_pos
  set c : ℝ := 2 * P.LT / s with hc
  have hc0 : 0 < c := by positivity
  set ρ : ℝ := E7.coord 6 (arrXi fr s) + E7.coord 6 x with hρ
  obtain ⟨f1, n1⟩ := int_ball_card c ρ hc0
  obtain ⟨f2, n2⟩ := int_ball_card c (ρ - P.LT / s) hc0
  have hsub : {Q ∈ arrL P fr s | ((Q : Set E7) ∩ ball x 1).Nonempty} ⊆
      arrOwn P fr s '' {j : ℤ | |c * j - ρ| < 1} ∪ arrPar P fr s '' {j : ℤ | |c * j - (ρ - P.LT / s)| < 1} := by
    rintro Q ⟨hQ, p, hpQ, hpb⟩
    rw [Metric.mem_ball, dist_eq_norm] at hpb
    have hb := FieldsAux.abs_coord_le 6 (p - x)
    rw [map_sub] at hb
    have hb' : |E7.coord 6 p - E7.coord 6 x| < 1 := lt_of_le_of_lt hb hpb
    rcases hQ with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · left
      refine ⟨j, ?_, rfl⟩
      have h6 := ((arrOwn_mem P fr s j p).1 hpQ).2.2
      show |c * j - ρ| < 1
      have : c * j - ρ = E7.coord 6 p - E7.coord 6 x := by
        rw [h6, hc, hρ]; ring
      rw [this]; exact hb'
    · right
      refine ⟨j, ?_, rfl⟩
      have h6 := ((arrPar_mem P fr s j p).1 hpQ).2.2
      show |c * j - (ρ - P.LT / s)| < 1
      have : c * j - (ρ - P.LT / s) = E7.coord 6 p - E7.coord 6 x := by
        rw [h6, hc, hρ]; ring
      rw [this]; exact hb'
  have hfin : (arrOwn P fr s '' {j : ℤ | |c * j - ρ| < 1} ∪
      arrPar P fr s '' {j : ℤ | |c * j - (ρ - P.LT / s)| < 1}).Finite := (f1.image _).union (f2.image _)
  refine ⟨hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans ?_⟩
  refine (Set.ncard_union_le _ _).trans ?_
  have e : ⌈2 / c⌉₊ = ⌈s / P.LT⌉₊ := by
    congr 1; rw [hc]; field_simp
  have a1 := (Set.ncard_image_le (f := arrOwn P fr s) f1).trans n1
  have a2 := (Set.ncard_image_le (f := arrPar P fr s) f2).trans n2
  rw [e] at a1 a2
  unfold arrN₀
  omega

end NearAux
end Approx
end EinsteinSmallDiameter
