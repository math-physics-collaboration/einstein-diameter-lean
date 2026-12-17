import EinsteinSmallDiameter.Approx.AtlasFamilyDefs
import EinsteinSmallDiameter.Approx.PointRefChartsBase

/-!
# Core compact chart family: control of `r_Y` over small `Y`-distances

`acpt_eps_up`, `acpt_eps_cont`: `r_Y` is uniformly controlled by the Riemannian distance on the sublevel sets of `r_Y`
(compactness, `AHEndAux.sublevel_compact`; `r_Y` is only known to be continuous).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

/-- If `r y ≤ a < b` and `y'` is `ε`-close to `y`, then `r y' < b`. -/
theorem acpt_eps_up (AH : AtiyahHitchinData) {a b : ℝ} (hab : a < b) :
    ∃ ε > 0, ∀ y y' : AH.Y, AH.r y ≤ a → dist y y' < ε → AH.r y' < b := by
  have hK := AHEndAux.sublevel_compact AH a
  have hU : IsClosed {y : AH.Y | b ≤ AH.r y} := isClosed_le continuous_const AH.r_continuous
  have hd : Disjoint {y : AH.Y | AH.r y ≤ a} {y : AH.Y | b ≤ AH.r y} := by
    rw [Set.disjoint_left]; intro y h1 h2; simp only [mem_setOf_eq] at h1 h2; linarith
  obtain ⟨r, hr, h⟩ := Metric.exists_pos_forall_lt_edist hK hU hd
  refine ⟨r, by exact_mod_cast hr, fun y y' hy hyy' => ?_⟩
  by_contra hcon
  push Not at hcon
  have := h y hy y' hcon
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at this
  have h2 : (r : ℝ) < dist y y' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.2).1 this
  linarith

/-- Uniform continuity of `r` near a sublevel set: for `η > 0` there is `ε > 0` with `|r y' - r y| < η` whenever
`r y ≤ a` and `dist y y' < ε`. -/
theorem acpt_eps_cont (AH : AtiyahHitchinData) (a : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ y y' : AH.Y, AH.r y ≤ a → dist y y' < ε → |AH.r y' - AH.r y| < η := by
  obtain ⟨ε₁, hε₁, h₁⟩ := acpt_eps_up AH (a := a) (b := a + 1) (by linarith)
  have hK : IsCompact {y : AH.Y | AH.r y ≤ a + 1} := AHEndAux.sublevel_compact AH (a + 1)
  have hu := hK.uniformContinuousOn_of_continuous AH.r_continuous.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hu
  obtain ⟨δ, hδ, hδ'⟩ := hu η hη
  refine ⟨min ε₁ δ, lt_min hε₁ hδ, fun y y' hy hyy' => ?_⟩
  have hy' : AH.r y' < a + 1 := h₁ y y' hy (lt_of_lt_of_le hyy' (min_le_left _ _))
  have := hδ' y' (show AH.r y' ≤ a + 1 from hy'.le) y (show AH.r y ≤ a + 1 by linarith)
    (by rw [dist_comm]; exact lt_of_lt_of_le hyy' (min_le_right _ _))
  simpa [Real.dist_eq] using this

end Approx
end EinsteinSmallDiameter
