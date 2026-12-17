import EinsteinSmallDiameter.Approx.AtlasModelsTransArrCorAuxK2b

/-!
# K2 of the array transitions (`arr_coinc'`): the main theorem `arr_coinc_main`

Route: coincidence ⇒ deck element `h` (`bulkMap_eq_iff`); window points `z, z'` (`k2r_proj`, `k2r_window`);
D2 gives `g₀` (sign matrix, induced by `h`), D0 sets its circle part (`g'`, `(g' p)⁰ = q⁰`), D1 gives the circle sign;
base identity `k2r_off` ⇒ `traAff p = q`; `arr_transition` on `B(p, min rad/4)` with `κ = 0`; `τ p = q` (`k2r_tau_p`);
mean value and jets (`k2_jets`), shift by the constant `q − g' p`, `holder_of_jets`.
The two lemmas B2 `tra_aff_dev` and T `tra_tail` (statements in `AtlasModelsTransArrCor.lean`, which imports this
file) enter as HYPOTHESES `hB2`, `hTail`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

theorem k2r_abs_coord (v : E7) (i : Fin 7) : |E7.coord i v| ≤ ‖v‖ := by
  have h : E7.coord i v ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [E7.norm_sq_eq]
    simp only [← sq]
    exact Finset.single_le_sum (f := fun j => E7.coord j v ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq h (norm_nonneg _)

/-- Window point of a chart point: `‖(ξ + v) ⋆ y − ξ‖ ≤ ‖v + y‖ + 8 m̃ s (M + ‖v‖) ‖y‖`. -/
theorem k2r_window (P : Params) {s : ℝ} (hs : 0 < s) (ξ v y : E7) (M vn : ℝ)
    (hM : ∀ i : Fin 4, |E7.coord (bIdx i) ξ| ≤ M) (hvn : ‖v‖ ≤ vn) :
    ‖trhStar P s (ξ + v) y - ξ‖ ≤ ‖v + y‖ + 8 * Scales.mt P * s * (M + vn) * ‖y‖ := by
  have e : trhStar P s (ξ + v) y - ξ = (v + y) + s • trhB P (ξ + v) y := by
    unfold trhStar; abel
  have hb := k2r_B_base P (ξ + v) (M + vn) (fun i => by
    rw [E7.coord_add]
    exact (abs_add_le _ _).trans (add_le_add (hM i) ((k2r_abs_coord v _).trans hvn))) y
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have := mul_le_mul_of_nonneg_left hb hs.le
  nlinarith

end Approx
end EinsteinSmallDiameter
