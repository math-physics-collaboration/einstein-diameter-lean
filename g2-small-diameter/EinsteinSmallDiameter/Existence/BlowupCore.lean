import EinsteinSmallDiameter.Existence.BlowupFlat

/-!
# The lemma on passing to the limit, core case: the steps

`phiNκ Y κ = dx¹²³ + ∑ κ² dxⁱ ∧ Wᵢ` is the product structure of `ℝ³ × (Y, κ²g_Y)` (the model of a core
point with `κ = g_s/s`); `phiNκ Y 1 = phiN Y`. The limit of a core blow-up sequence is a `C¹` kernel
element for `phiNκ κl`; it is smooth (`core_kernel_smooth`) and, after the dilation `t ↦ κ⁻¹t` of the
`ℝ³` factor, a kernel element for `phiN` (`core_kernel_rescale`), to which `prop_core` applies.

Lemmas: `core_passing_C1`, `core_kernel_smooth`, `core_kernel_rescale` (each restated and split in
`BlowupCoreSteps.lean` / `BlowupCoreSplit*.lean` as `core_passing_C1'`, `core_kernel_smooth'`,
`core_kernel_rescale'`).
`core_passing` (= `lem_passing_core`) follows from the three.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Metric Filter Set

namespace EinsteinSmallDiameter
namespace Existence

open Models Construction

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- `φ_{N,κ} = dx¹²³ + ∑ᵢ κ² dxⁱ ∧ Wᵢ` on `ℝ³ × Y` (the core model of scale `κ`; `coreReading` is its
reading in the core charts, cf. `core_bridge` for `κ = 1`). -/
noncomputable def phiNκ (Y : CoreY) (κ : ℝ) : TauCeti.RoughForm 𝓘₇ (E3 × Y.ah.Y) ℝ 3 := fun p =>
  (ContinuousAlternatingMap.wedge (ContinuousAlternatingMap.wedge (atPoint (dxN Y 0) p)
      (atPoint (dxN Y 1) p)) (atPoint (dxN Y 2) p) : Alt 3) +
    ∑ i, (κ ^ 2) • (ContinuousAlternatingMap.wedge (atPoint (dxN Y i) p) (atPoint (WN Y i) p) : Alt 3)

/-- **Local `C^{1,α}` regularity of a form in charts**: every point `q` is the image of `0` under a smooth map
`Φ : ℝ⁷ → N` with invertible differential at `0` in which the reading of `ζ` is `C¹` with `α`-Hölder
derivative on a ball. The blow-up limit has this property (limit of readings with uniform
`C^{1,α}` bounds); `core_kernel_smooth` needs it (the Schauder bootstrap of `Regularity*.lean` starts
from `C^{1,α}`, not from `C¹`). -/
def LocC1Holder {N : Type} [TopologicalSpace N] [ChartedSpace E7 N] {k : ℕ} (α : ℝ≥0)
    (ζ : TauCeti.RoughForm 𝓘₇ N ℝ k) : Prop :=
  ∀ q : N, ∃ Φ : E7 → N, ContMDiff 𝓘₇ 𝓘₇ ∞ Φ ∧ Φ 0 = q ∧ (mfderiv 𝓘₇ 𝓘₇ Φ 0).IsInvertible ∧
    ∃ r > 0, ∃ C : ℝ≥0, ContDiffOn ℝ 1 (chartReading Φ ζ) (ball 0 r) ∧
      HolderOnWith C α (fderiv ℝ (chartReading Φ ζ)) (ball 0 r)

-- The statements `core_passing_C1`, `core_kernel_smooth`, `core_kernel_rescale` and the theorem `core_passing`
-- are proved elsewhere: the proofs are `core_passing_C1'`,
-- `core_kernel_smooth'`, `core_kernel_rescale'` (`BlowupCoreSplit*.lean`) and `core_passing`
-- (`BlowupCorePassing.lean`, downstream of them).

end Existence
end EinsteinSmallDiameter
