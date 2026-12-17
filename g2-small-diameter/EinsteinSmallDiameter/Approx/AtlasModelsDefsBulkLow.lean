import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx

/-!
# Definitions for the lower-bulk models lemma M3

M3 (`RegBulkLow`: `L_T/32 < s ≤ √(L_T L_b)`, `b = s/L_T`) has three regimes:
* (a) `s ≤ loB(t) L_T`: the GOOD array model `arrM` (size `R`, error `ε`, `N₀ ≤ 2(⌈loB t⌉ + 1) = Nc t`, `Cu = 2`);
* (b) `s > loB(t) L_T`, `s/L_b < hiC1 t`: the coarse cluster model `hiMIV` of M4, error `C(hiErr + 1/loB t)`, i.e. `η t ≍ √t`;
* (c) `s > loB(t) L_T`, `s/L_b ≥ hiC1 t`: the capped model `hiMV` of M4, error `C hiErr` (`L_T/s ≤ 0.5 hiErr` there,
  check 4).
(b), (c) use the M4 models with the M4 proof plans; the M4 clause lemmas are restated in `AtlasModelsBulkLowGen*.lean` with the
region hypothesis `RegBulkHigh` replaced by `HiGen τ Rm` (`L_T ≤ τ s`, `τ ≤ 1/8`, `2τ Rm ≤ 1`) and the error `C(hiErr + τ)`;
M4 is the case `τ = hiErr² = (L_T/L_b)^{1/2}` (`hiGen_of_high`). `2τ Rm ≤ 1` is what keeps the M4 plans valid: the chart
points are at true distance `≥ 0.29 s/Rm ≥ 0.58 L_T > 2r_c`, so `φ_app = φ_add` on them, as the M4 reading plans assume.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- Threshold `b = s/L_T` between the good array model and the M4 models: `loB t = 8 t^{-1/2}` (so that the coarse
size `S(t) = 2t^{-1/4}` has `2 S(t)/loB(t) = t^{1/4}/2 ≤ 1`, and `L_T/s ≤ √t/8 → 0` in regime (b)). -/
noncomputable def loB (t : ℝ) : ℝ := 8 * t ^ (-(1 / 2 : ℝ))

/-- **The generalised region hypothesis of the M4 clause lemmas** at `x = bulkMap p₀`, size `Rm`, parameter `τ`:
`L_T ≤ τ s`, `τ ≤ 1/8`, `4τ Rm ≤ 1`.
The third clause is `4τ Rm ≤ 1` (not `2τ Rm ≤ 1`): the
weight lower bounds `loV_rho_lb`, `loIV_rho_lb` (used by `lo_atlas`) need `4τ Rm ≤ 1` (weight error exactly `2τ`,
`dInf ≥ 3/2 rad`, `rad ≥ 1/(2Rm)`). It holds in all three uses: coarse (b) `4τ S(t) = t^{1/4} ≤ 1`, capped
(c) `4 hiErr hiRX = 4 hiRX⁻³` (tail), M4 `4 hiErr² hiRX = 4 hiRX⁻⁷` (tail). Every earlier use of `2τ Rm ≤ 1` follows
(`hiGen_two_le`). -/
def HiGen (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D) (τ Rm : ℝ) :
    Prop :=
  (Is (k + Sf.N₀)).P.LT ≤ τ * hiS hI Sf k p₀ ∧ τ ≤ 1 / 8 ∧ 4 * τ * Rm ≤ 1

/-- `HiGen` gives `τ > 0` and, for `Rm ≥ 0`, the weaker third clause `2τ Rm ≤ 1`. -/
theorem hiGen_two_le {hI : FamilyScales Is} {Sf : SolFamily Is} {k : ℕ} {p₀ : BulkCover (Is (k + Sf.N₀)).D}
    {τ Rm : ℝ} (h : HiGen hI Sf k p₀ τ Rm) (hRm : 0 ≤ Rm) : 0 < τ ∧ 2 * τ * Rm ≤ 1 := by
  have hs := (hi_scale hI Sf k p₀).pos
  have hT := (Is (k + Sf.N₀)).P.LT_pos
  have hτ : 0 < τ := by
    by_contra h'
    rw [not_lt] at h'
    have : τ * hiS hI Sf k p₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h' hs.le
    linarith [h.1]
  refine ⟨hτ, ?_⟩
  have h3 := h.2.2
  nlinarith

/-- The local-finiteness constant of the array model is bounded by `2(⌈b⌉ + 1)` when `s ≤ b L_T`. -/
theorem arrN₀_le (P : Params) {s b : ℝ} (h : s ≤ b * P.LT) : arrN₀ P s ≤ 2 * (⌈b⌉₊ + 1) := by
  unfold arrN₀
  have h1 : s / P.LT ≤ b := (div_le_iff₀ P.LT_pos).2 h
  have h2 := Nat.ceil_mono h1
  omega

end Approx
end EinsteinSmallDiameter
