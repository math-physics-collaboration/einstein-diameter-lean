import EinsteinSmallDiameter.Approx.AtlasModelsArrScalesAux5
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiAlg

/-!
Helpers for `AtlasModelsArrScales.lean`: the frame existence NS4 `arr_frame`.
Route: a plane `q` realising `rmin` (finitely many planes within `rmin + 1`), `y' = Φ_F⁻¹ y₀`, odd `a₁, b₁` within `1` of
`y'² − a₀`, `y'³ − b₀`, and `X = trhCfInv (toE6 o) (toE6 y')` (the inverse of `W ↦ cf(W, u, 1)`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- A plane realising `rmin` exists. -/
theorem ars_exists_rmin (P : Params) (y : H) :
    ∃ q : PlaneIdx, rPlane P.L2 P.L3 P.LT q y = rmin P.L2 P.L3 P.LT y := by
  classical
  have h2 := P.L2_pos
  have h3 := P.L3_pos
  have hT := P.LT_pos
  set r := rmin P.L2 P.L3 P.LT y with hr
  have hfin : {p : PlaneIdx | ∃ z ∈ box (|y.y1| + |y.y2| + |y.y3| + |y.y4| + |y.y5| + |y.y6|),
      rPlane P.L2 P.L3 P.LT p z ≤ r + 1}.Finite := finite_planes_near h2 h3 hT _ _
  set S : Set PlaneIdx := {p | rPlane P.L2 P.L3 P.LT p y ≤ r + 1} with hS
  have hSsub : S ⊆ {p : PlaneIdx | ∃ z ∈ box (|y.y1| + |y.y2| + |y.y3| + |y.y4| + |y.y5| + |y.y6|),
      rPlane P.L2 P.L3 P.LT p z ≤ r + 1} := fun p hp => ⟨y, mem_box_sum y, hp⟩
  have hSfin : S.Finite := hfin.subset hSsub
  have hne : S.Nonempty := by
    have : r < r + 1 := by linarith
    obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt (f := fun p : PlaneIdx => rPlane P.L2 P.L3 P.LT p y) this
    exact ⟨p, hp.le⟩
  obtain ⟨q, hqS, hqmin⟩ := Set.exists_min_image S (fun p => rPlane P.L2 P.L3 P.LT p y) hSfin hne
  refine ⟨q, le_antisymm ?_ (rmin_le_rPlane _ _ _ _ _)⟩
  refine le_ciInf (fun p => ?_)
  by_cases hp : p ∈ S
  · exact hqmin p hp
  · have : r + 1 < rPlane P.L2 P.L3 P.LT p y := not_le.1 hp
    have h' : rPlane P.L2 P.L3 P.LT q y ≤ r + 1 := hqS
    linarith

theorem ars_odd_near (x : ℝ) : ∃ n : ℤ, Odd n ∧ |x - n| ≤ 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  by_cases h : Odd ⌊x⌋
  · refine ⟨⌊x⌋, h, ?_⟩
    rw [abs_le]; constructor <;> linarith
  · refine ⟨⌊x⌋ + 1, ?_, ?_⟩
    · rcases Int.even_or_odd ⌊x⌋ with he | ho
      · exact he.add_one
      · exact absurd ho h
    · rw [abs_le]; push_cast; constructor <;> linarith

/-- NS4. -/
theorem ars_arr_frame (P : Params) (y₀ : H) : ∃ fr : ArrFrame, ArrFrameAt P y₀ fr := by
  obtain ⟨q, hq⟩ := ars_exists_rmin P y₀
  set y' : H := (Phi q.F).symm y₀ with hy'
  obtain ⟨a₁, ha₁, ha₁b⟩ := ars_odd_near (y'.y2 - q.a)
  obtain ⟨b₁, hb₁, hb₁b⟩ := ars_odd_near (y'.y3 - q.b)
  set fr0 : ArrFrame := ⟨q.F, q.a, q.b, a₁, b₁, q.c, 0⟩ with hfr0
  have hpar := q.par
  simp only [Fam.par] at hpar
  obtain ⟨hpa, hpb, hpc⟩ := hpar
  have ho1 : fr0.o.y2 = (q.a : ℝ) + a₁ := rfl
  have ho2 : fr0.o.y3 = (q.b : ℝ) + b₁ := rfl
  have hX1 : ∀ (u z : E6), (trhCfInv P u z) 1 = P.L2 * (z 1 - u 1) := fun u z => rfl
  have hX2 : ∀ (u z : E6), (trhCfInv P u z) 2 = P.L3 * (z 2 - u 2) := fun u z => rfl
  have e1 : (toE6 fr0.o) 1 = fr0.o.y2 := rfl
  have e2 : (toE6 fr0.o) 2 = fr0.o.y3 := rfl
  have f1 : (toE6 y') 1 = y'.y2 := rfl
  have f2 : (toE6 y') 2 = y'.y3 := rfl
  refine ⟨{ fr0 with X := trhCfInv P (toE6 fr0.o) (toE6 y') }, ?_⟩
  refine ⟨Int.even_iff.2 hpa, Int.even_iff.2 hpb, ha₁, hb₁, Int.even_iff.2 hpc, ?_, ?_, ?_,
    q, rfl, rfl, rfl, rfl, hq⟩
  · show Phi q.F (hExpAt P fr0.o (trhCfInv P (toE6 fr0.o) (toE6 y'))) = y₀
    unfold hExpAt
    rw [trh_cf_inv, Equiv.symm_apply_apply]
    exact Equiv.apply_symm_apply _ _
  · show |(trhCfInv P (toE6 fr0.o) (toE6 y')) 1| ≤ P.L2
    rw [hX1, e1, f1, ho1, abs_mul, abs_of_pos P.L2_pos]
    have : |y'.y2 - ((q.a : ℝ) + a₁)| ≤ 1 := by
      have : y'.y2 - ((q.a : ℝ) + a₁) = y'.y2 - q.a - a₁ := by ring
      rw [this]; exact ha₁b
    nlinarith [P.L2_pos, abs_nonneg (y'.y2 - ((q.a : ℝ) + a₁))]
  · show |(trhCfInv P (toE6 fr0.o) (toE6 y')) 2| ≤ P.L3
    rw [hX2, e2, f2, ho2, abs_mul, abs_of_pos P.L3_pos]
    have : |y'.y3 - ((q.b : ℝ) + b₁)| ≤ 1 := by
      have : y'.y3 - ((q.b : ℝ) + b₁) = y'.y3 - q.b - b₁ := by ring
      rw [this]; exact hb₁b
    nlinarith [P.L3_pos, abs_nonneg (y'.y3 - ((q.b : ℝ) + b₁))]

end Approx
end EinsteinSmallDiameter
