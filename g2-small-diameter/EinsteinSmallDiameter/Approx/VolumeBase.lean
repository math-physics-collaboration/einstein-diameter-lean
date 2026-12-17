import EinsteinSmallDiameter.Construction.Tubes
import EinsteinSmallDiameter.Construction.Complement
import EinsteinSmallDiameter.Construction.Stabiliser
import EinsteinSmallDiameter.Approx.VolumeBaseAux1
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Base geometry for the volume bounds

Everything here is about the FIXED group `H = ℝ⁶` (coordinates
`y¹…y⁶`, chart `toE6`), the fixed groups `Π̂`, `coreGroup` and the radius `rmin L₂ L₃ L_T`; no member of the family
appears. The scales enter only through `rmin`.

* `volBox`, `volBox3`: the coordinate boxes `[0,2]⁶ ⊂ H`, `[0,2]³ ⊂ ℝ³`; their translates cover (`vb_box_cover`,
  `vb_box3_cover`: lattice reduction, `Γ` = even coordinates).
* `vb_tube_meas`: `Leb{z ∈ [0,2]⁶ : rmin ≤ t} ≤ 1024 (t/L₂)(t/L₃)` (every plane of a family pins two coordinates of
  `Φ_F⁻¹ y`; Fubini).
* `vb_far_wandering`: a fixed small ball `W` around `y₀ = (1, 1, 3/2, 1, 1/2, 3/2)` with `rmin ≥ min(L₂,L₃)/4` on `W`
  for ALL scales and `π W ∩ W = ∅` for `π ∈ Π̂ ∖ {1}`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace EinsteinSmallDiameter
namespace Approx

open Construction Nil

/-- The coordinate box `[0,2]⁶` of `H`. -/
def volBox : Set H :=
  {y | 0 ≤ y.y1 ∧ y.y1 ≤ 2 ∧ 0 ≤ y.y2 ∧ y.y2 ≤ 2 ∧ 0 ≤ y.y3 ∧ y.y3 ≤ 2 ∧
    0 ≤ y.y4 ∧ y.y4 ≤ 2 ∧ 0 ≤ y.y5 ∧ y.y5 ≤ 2 ∧ 0 ≤ y.y6 ∧ y.y6 ≤ 2}

/-- The coordinate box `[0,2]³` of `ℝ³` (the `N_σ`-factor of the core cover). -/
def volBox3 : Set E3 := {n | ∀ i : Fin 3, 0 ≤ n i ∧ n i ≤ 2}

/-- A fixed wandering ball far from all planes.
Proof plan: `y₀ = (1, 1, 3/2, 1, 1/2, 3/2)`, `W = toE6 '' ball(y₀, δ)` in coordinates (`Metric.ball (toE6 y₀) δ`).
(i) Distance: for each family one of `n₄, n₅` (see `vb_tube_meas`) is `≥ 1/2 − δ` in absolute value for every even
`a, b` (`F0: y₄ ≈ 1`; `F3: y₃ − 1 ≈ 1/2`; `F1: y₂ ≈ 1`; `F2: y₃ ≈ 3/2`), so `rPlane ≥ min(L₂,L₃)·(1/2 − δ)`
(`rPlane ≥ |X.1|, |X.2.1|`, `XP` first two components `L₂n₄, L₃n₅`); `δ ≤ 1/4` gives `rmin ≥ min(L₂,L₃)/4`
(`le_ciInf`). (ii) Wandering: `y₀ ∈ Hcirc` (`rmin_pos_iff` with (i)); `Pihat_properlyDiscontinuous` on the compact
`closedBall` of radius `1/4` gives finitely many `π` moving it onto itself; each `π ≠ 1` has `π y₀ ≠ y₀`
(`Pihat_free_on_Hcirc`), hence a positive distance; choose `δ` below half the minimum and below `1/4`, using the
continuity of `π` (affine-polynomial maps, `contMDiff_of_coords`-type continuity) to keep `π(ball) ` away from the ball.
(iii) `0 < volume W < ∞`: a nonempty open ball. -/
theorem vb_far_wandering : ∃ W : Set E6, MeasurableSet W ∧ 0 < volume W ∧ volume W < ⊤ ∧
    (∀ z ∈ W, ∀ L2 L3 LT : ℝ, 0 < L2 → 0 < L3 → 0 < LT → min L2 L3 / 4 ≤ rmin L2 L3 LT (toE6.symm z)) ∧
    ∀ π ∈ Pihat, π ≠ 1 → ∀ z ∈ W, toE6 ((π : H → H) (toE6.symm z)) ∉ W := by
  refine ⟨Metric.ball (toE6 vbxY0) (1/8), Metric.isOpen_ball.measurableSet,
    Metric.measure_ball_pos _ _ (by norm_num), measure_ball_lt_top, ?_, ?_⟩
  · intro z hz L2 L3 LT h2 h3 hT
    exact le_ciInf fun p => vbx_rPlane_far h2 h3 p _ (vbx_near_of_mem hz)
  · intro π hπ hne z hz hz'
    obtain ⟨γ, hγ, k, rfl⟩ := Pihat_subset_Aset hπ
    apply hne
    refine vbx_wander_key hγ k (toE6.symm z) (vbx_near_of_mem hz) ?_
    have := vbx_near_of_mem hz'
    simpa using this

end Approx
end EinsteinSmallDiameter
