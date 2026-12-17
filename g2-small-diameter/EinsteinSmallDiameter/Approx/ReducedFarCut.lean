import EinsteinSmallDiameter.Approx.RminLip4
import EinsteinSmallDiameter.Approx.Inputs

/-!
# `kdm_cutoff_frame` (sub-lemma (5) of `ReducedFarSkel.lean`)

`d(cutoff(r_min/2R)) = s ∘ cofr` with `‖s‖ ≤ C/R`, `C` the sup of `|cutoff'|`.  Proof: `RminLip4.rml_cutoff_frame_pt`
(`r_min` is a single smooth `rPlane` on `{r_min < L_T/4} ⊃ {2R ≤ r_min ≤ 4R}`; elsewhere the cut-off is locally
constant; frame bound `‖d r_p‖_coframe ≤ √(1 + m̃²r²) ≤ √2` there).  Holds for every member (no `FamilyScales` needed).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion RminLip

/-- `kdm_cutoff_frame` (statement of `ReducedFarSkel.kdm_cutoff_frame`). -/
theorem rfcut_kdm_cutoff_frame {Is : ℕ → ConstructionInput} (_hI : FamilyScales Is) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ∀ p : BulkCover (Is N).D, ∃ s : E7 →L[ℝ] ℝ,
      (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, ℝ) (fun q : BulkCover (Is N).D ↦ cutoff (rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (bulkProj (Is N).D q) / (2 * (Is N).P.R))) p : E7 →L[ℝ] ℝ) = s.comp (cofr (Is N) p) ∧
      ‖s‖ ≤ C / (Is N).P.R := by
  obtain ⟨K, hK0, hK⟩ := rml_cutoff_deriv_bound
  exact ⟨K, hK0, fun N p => rml_cutoff_frame_pt (Is N) K hK0 hK p⟩

end Approx
end EinsteinSmallDiameter
