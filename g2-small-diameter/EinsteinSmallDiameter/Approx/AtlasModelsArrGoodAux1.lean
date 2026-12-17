import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx

/-!
# Array model, `FlatGood`: the (A7) point
For `T ≥ 0`, `p = u (±e₂ ± e₃ ± e₄ ± e₅)` with `u = T/√2` and the signs of `ξ²..ξ⁵`: each own plane is at distance `≥ T`
via the coordinates 4, 5, each partner plane via 2, 3; `‖p‖ = √2 T ≤ 2(T+1)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

namespace ArrGoodAux

theorem coord_sq_add_le' (i j : Fin 7) (hij : i ≠ j) (x : E7) :
    E7.coord i x ^ 2 + E7.coord j x ^ 2 ≤ ‖x‖ ^ 2 := by
  rw [E7.norm_sq_eq]
  have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => E7.coord k x * E7.coord k x)
    (Finset.subset_univ {i, j}) (fun k _ _ => mul_self_nonneg _)
  rw [Finset.sum_pair hij] at this
  nlinarith

/-- sign-shifted value -/
noncomputable def sg (u ξ : ℝ) : ℝ := if ξ < 0 then -u else u

theorem sg_sq (u ξ : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ (sg u ξ + ξ) ^ 2 := by
  unfold sg
  split_ifs with h
  · nlinarith
  · have h' := not_lt.1 h; nlinarith

theorem sg_abs (u ξ : ℝ) : (sg u ξ) ^ 2 = u ^ 2 := by
  unfold sg; split_ifs <;> ring

/-- the point -/
noncomputable def ptA (ξ : E7) (u : ℝ) : E7 :=
  E7.ofFun (fun j => if (2 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 5) then sg u (E7.coord j ξ) else 0)

theorem ptA_coord (ξ : E7) (u : ℝ) (j : Fin 7) (h1 : 2 ≤ (j : ℕ)) (h2 : (j : ℕ) ≤ 5) :
    E7.coord j (ptA ξ u) = sg u (E7.coord j ξ) := by
  simp [ptA, E7.coord_ofFun, h1, h2]

theorem ptA_norm_sq (ξ : E7) (u : ℝ) : ‖ptA ξ u‖ ^ 2 = 4 * u ^ 2 := by
  rw [E7.norm_sq_eq]
  simp only [ptA, E7.coord_ofFun, Fin.sum_univ_succ]
  simp
  have h := fun x => sg_abs u x
  nlinarith [h (E7.coord 2 ξ), h (E7.coord 3 ξ), h (E7.coord 4 ξ), h (E7.coord 5 ξ)]

theorem arr_A7 (P : Params) (fr : ArrFrame) (s : ℝ) (T : ℝ) (hT : 0 ≤ T) :
    ∃ p : E7, ‖p‖ ≤ 2 * (T + 1) ∧ T ≤ infDist p (⋃ Q ∈ arrL P fr s, (Q : Set E7)) := by
  set u : ℝ := T / Real.sqrt 2 with hu
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2p : 0 < Real.sqrt 2 := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ^ 2 = T ^ 2 / 2 := by rw [hu, div_pow, hs2]
  have hne : (⋃ Q ∈ arrL P fr s, (Q : Set E7)).Nonempty := by
    refine ⟨E7.ofFun (fun j => if (j : ℕ) = 4 then -E7.coord 4 (arrXi fr s)
      else if (j : ℕ) = 5 then -E7.coord 5 (arrXi fr s)
      else if (j : ℕ) = 6 then 2 * (0 : ℤ) * P.LT / s - E7.coord 6 (arrXi fr s) else 0), ?_⟩
    simp only [Set.mem_iUnion]
    refine ⟨arrOwn P fr s 0, Or.inl ⟨0, rfl⟩, ?_⟩
    show _ ∧ _ ∧ _
    simp [E7.coord_ofFun]
  · set ξ := arrXi fr s
    refine ⟨ptA ξ u, ?_, ?_⟩
    · have h : ‖ptA ξ u‖ ^ 2 = 2 * T ^ 2 := by rw [ptA_norm_sq, hu2]; ring
      have : ‖ptA ξ u‖ ^ 2 ≤ (2 * (T + 1)) ^ 2 := by rw [h]; nlinarith
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    · rw [Metric.le_infDist hne]
      intro q hq
      simp only [Set.mem_iUnion] at hq
      obtain ⟨Q, hQ, hqQ⟩ := hq
      have key : ∀ (i j : Fin 7), i ≠ j → 2 ≤ (i : ℕ) → (i : ℕ) ≤ 5 → 2 ≤ (j : ℕ) → (j : ℕ) ≤ 5 →
          E7.coord i q = -E7.coord i ξ → E7.coord j q = -E7.coord j ξ → T ≤ dist (ptA ξ u) q := by
        intro i j hij hi1 hi2 hj1 hj2 hqi hqj
        have hs1 := coord_sq_add_le' i j hij (ptA ξ u - q)
        simp only [map_sub] at hs1
        rw [ptA_coord _ _ _ hi1 hi2, ptA_coord _ _ _ hj1 hj2, hqi, hqj] at hs1
        have a1 := sg_sq u (E7.coord i ξ) hu0
        have a2 := sg_sq u (E7.coord j ξ) hu0
        have hfin : T ^ 2 ≤ ‖ptA ξ u - q‖ ^ 2 := by
          rw [sub_neg_eq_add] at hs1
          simp only [sub_neg_eq_add] at hs1
          nlinarith
        rw [dist_eq_norm]
        exact (le_abs_self T).trans (abs_le_of_sq_le_sq hfin (norm_nonneg _))
      rcases hQ with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨h4, h5, -⟩ := hqQ
        exact key 4 5 (by decide) (by decide) (by decide) (by decide) (by decide) h4 h5
      · obtain ⟨h2, h3, -⟩ := hqQ
        exact key 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) h2 h3

end ArrGoodAux
end Approx
end EinsteinSmallDiameter
