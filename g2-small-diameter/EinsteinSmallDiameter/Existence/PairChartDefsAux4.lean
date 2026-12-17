import EinsteinSmallDiameter.Existence.PairChartDefsAux3

open Set
open scoped ContDiff

local notation "V8" => EuclideanSpace ℝ (Fin 8)

namespace EinsteinSmallDiameter
namespace Existence

/-- Abstract packaging: if `w ↦ T w x` is smooth on `s` for every `x`, then so is
`w ↦ toL ∘ T w ∘ ofL` (finite-dimensional source of `ofL`). -/
theorem pc_clm_conj_smooth {X F G H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (s : Set X) (T : X → F →L[ℝ] G) (toL : G →L[ℝ] H) (ofL : H →L[ℝ] F)
    (h : ∀ x : F, ContDiffOn ℝ ∞ (fun w => T w x) s) :
    ContDiffOn ℝ ∞ (fun w => toL.comp ((T w).comp ofL)) s := by
  rw [contDiffOn_clm_apply]
  intro y
  exact toL.contDiff.comp_contDiffOn (h (ofL y))


/-- Smoothness of `w ↦ symA w j` for the concrete symbol (clause 3 of `pcs_symbols`), from `pcDH_smooth_apply`. -/
theorem pc_symA_smooth (toL : (Alt 1 × Alt 0) →L[ℝ] V8) (ofL : V8 →L[ℝ] (Alt 1 × Alt 0)) (j : Fin 7) :
    ContDiffOn ℝ ∞ (fun w : Alt 3 => toL.comp ((pcDH w j).comp ofL)) {w : Alt 3 | IsPositive w} :=
  pc_clm_conj_smooth _ (fun w => pcDH w j) toL ofL (fun x => pcDH_smooth_apply j x)

/-- Smoothness of `(w, L) ↦ symB w L` (clause 4 of `pcs_symbols`), from `pcDB_smooth_apply`. -/
theorem pc_symB_smooth (toL : (Alt 1 × Alt 0) →L[ℝ] V8) (ofL : V8 →L[ℝ] (Alt 1 × Alt 0)) :
    ContDiffOn ℝ ∞ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => toL.comp ((pcDB q.1 q.2).comp ofL))
      ({w : Alt 3 | IsPositive w} ×ˢ univ) :=
  pc_clm_conj_smooth _ (fun q : Alt 3 × (E7 →L[ℝ] Alt 3) => pcDB q.1 q.2) toL ofL
    (fun x => pcDB_smooth_apply x)

end Existence
end EinsteinSmallDiameter
