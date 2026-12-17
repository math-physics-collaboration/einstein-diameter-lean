import EinsteinSmallDiameter.Approx.AtlasModelsDefsNearModels
import EinsteinSmallDiameter.Approx.AtlasModelsNearTrivAux5

/-!
# M2 clause lemmas: the trivial model for thresholds `t ≥ nearT0`

For `t ≥ nearT0` the coarse error `η t` may be
any constant, so M2 uses the model `mdlTriv` (one plane `{v⁴ = 1, v⁵ = 0}`, allowed maps = identity, no collapsed direction)
with the charts `trivPsi A x λ = A.chart x (λ ·)` for EVERY centre (`λ = trivLam c₀ Smax = c₀/(4(Smax + 3))`). Chart points
`‖p‖ ≤ Smax + 2` stay in `B(0, c₀/4)`, where the atlas chart is its raw chart (`RawChart.eq`, `sqBall` identity), with
`ρ ∈ [ρ(x)/2, 2ρ(x)]`. Every error clause then holds with a constant error `Eb(c₀, A, Smax)`, which M2 puts into `η t`.
All lemmas are generic in the datum `D` and the atlas `A` (raw charts with constant `A₀` at every point).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

/-- **T1.** Every trivial chart is smooth (`ScaleAtlas.smooth` composed with the linear dilation). -/
theorem triv_smooth : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((trivPsi At x (trivLam c₀ Smax)) v) := by
  exact ntv_smooth

/-- **T2.** `0 ∈ Adm Rm` (`dist(0, {v⁴ = 1, v⁵ = 0}) = 1 ≥ 1/Rm`, `Rm ≥ 2`) and `Ψ_0 0 = A.chart x 0 = x`. -/
theorem triv_base : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        (0 : E7) ∈ mdlTriv.Adm Rm ∧ (trivPsi At x (trivLam c₀ Smax)) 0 0 = x := by
  exact ntv_base

/-- **T3 ((B1′) with a constant error).** For admissible `v` and `p ∈ B(v, rad v)` (`‖λp‖ ≤ c₀/4`): the reading is `λ³ (ρ(x)⁻³ raw^*φ)(λ ·)`, whose `C^{1,α}` norm is `≤ C A₀` (`RawChart.bound`, `λ ≤ 1`), so `‖reading − φ₀‖ ≤ C A₀ + ‖φ₀‖`; the weight: `ρ(raw(λp))/ρ(x) ∈ [1/2, 2]` (`RawChart.rho`) and `dist(p, L) ≤ ‖p‖ + 1 ≤ Smax + 2`. `Eb = C A₀ + C + Smax + 4`. -/
theorem triv_readwt : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ∀ v ∈ mdlTriv.Adm Rm, holderENormOn 1 α₀ (ball v (mdlTriv.rad v))
          (fun p ↦ (D.ρ x)⁻¹ ^ 3 • chartReading ((trivPsi At x (trivLam c₀ Smax)) v) D.φ p - stdPhi) ≤ ENNReal.ofReal E ∧
          ∀ p ∈ ball v (mdlTriv.rad v), |D.ρ ((trivPsi At x (trivLam c₀ Smax)) v p) / D.ρ x - mdlTriv.dInf p| ≤ E := by
  exact ntv_readwt_aux

/-- **T4 ((B3′)).** A coincidence `raw(λp) = raw(λq)` (`raw` need not be injective: bulk raw charts unwrap the circle) is explained by `g = id`: `τ = λ⁻¹ raw_q⁻¹ ∘ raw ∘ λ` on `B(p, min rad/4)` with `raw_q⁻¹` the local inverse of `raw` at `λq` (uniform radius from `RawChart` bounds: the lifting lemma `raw_lift` / `transition_of_rawChart'` applied to the pair (chart at `x`, chart at `x`)), `τ p = q`; `‖τ − id‖_{C²} ≤ |p − q| + C ≤ 2Smax + C =: Eb` (on the ball, `C²` bounds of `τ` from the lifting lemma). TRUE in the current form of (B3′): the trivial charts are not squashed near the window. -/
theorem triv_coinc : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ∀ v ∈ mdlTriv.Adm Rm, ∀ w ∈ mdlTriv.Adm Rm, ∀ p ∈ ball v (mdlTriv.rad v / 2),
          ∀ q ∈ ball w (mdlTriv.rad w / 2), (trivPsi At x (trivLam c₀ Smax)) v p = (trivPsi At x (trivLam c₀ Smax)) w q →
          ∃ g ∈ mdlTriv.allowed, ∃ τ : E7 → E7, τ p = q ∧
            (∀ p' ∈ ball p (min (mdlTriv.rad v) (mdlTriv.rad w) / 4), (trivPsi At x (trivLam c₀ Smax)) w (τ p') = (trivPsi At x (trivLam c₀ Smax)) v p') ∧
            holderENormOn 2 0 (ball p (min (mdlTriv.rad v) (mdlTriv.rad w) / 4)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E := by
  exact ntv_coinc

/-- **T5 ((B4′)).** The only allowed map is the identity: `τ = id`, `τ p' − g.toFun p' = 0`, `ContDiffOn` of `id`. Holds for every `E ≥ 0` (`Eb = 0`). -/
theorem triv_realize : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ∀ v ∈ mdlTriv.Adm Rm, ∀ g ∈ mdlTriv.allowed, g.toFun v ∈ mdlTriv.Adm Rm → ‖g.toFun v - v‖ ≤ Rm →
          ∃ τ : E7 → E7, (∀ p' ∈ ball v (mdlTriv.rad v / 2), (trivPsi At x (trivLam c₀ Smax)) (g.toFun v) (τ p') = (trivPsi At x (trivLam c₀ Smax)) v p') ∧
            holderENormOn 2 0 (ball v (mdlTriv.rad v / 2)) (fun p' ↦ τ p' - g.toFun p') ≤ ENNReal.ofReal E ∧
            ContDiffOn ℝ 2 τ (ball v (mdlTriv.rad v / 2)) := by
  exact ntv_realize

/-- **T6 ((A4)).** All charts coincide: `τ = id` (`τ p' − p' = 0`), `Eb = 0`. -/
theorem triv_compat : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ Eb : ℝ, ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        ∀ E : ℝ, Eb ≤ E →
        ChartCompat (trivPsi At x (trivLam c₀ Smax)) mdlTriv Rm E := by
  exact ntv_compat

/-- **T7 (`FlatGood`).** `N₀ = 1`; uncapped; (A7) with `Cu = 1`: `p = −T e₄` has `dist(p, {v⁴ = 1, v⁵ = 0}) ≥ T + 1 ≥ T` and `‖p‖ = T ≤ T + 1`. -/
theorem triv_good : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        FlatGood typeVGroupStd 1 0 1 mdlTriv := by
  exact ntv_good

/-- **T8 ((A8)).** One pair `r₂, CA` (after `c₀, A₀, Smax`). For `p` in a window ball, `z = raw(λp)`:
`transition_of_rawChart c₀ A₀` for the raw charts at `x` and at `z` (`ρ(z) ∈ [ρ(x)/2, 2ρ(x)]`, `λp ∈ B(0, c₀)`) gives `τ₀`
with `τ₀(λp) = 0`, `A.chart z ∘ τ₀ = A.chart x` on `B(λp, r₁)`, `‖τ₀‖_{C^{2,α}} ≤ CT`; `τ = τ₀(λ ·)`, `r₂ r = r₁` (`λ ≤ 1`),
`CA r = CT`. Both charts ARE raw charts here, so the generic lemma applies as it stands. -/
theorem triv_atlas : ∀ c₀ : ℝ, 0 < c₀ → c₀ < 1 → ∀ A₀ : ℝ, 0 < A₀ → ∀ Smax : ℝ, 2 ≤ Smax →
    ∃ r₂ CA : ℝ → ℝ, (∀ r > 0, 0 < r₂ r) ∧ ∀ (D : G2Datum) {C₀ : ℝ} (At : ScaleAtlas D c₀ C₀ α₀),
      (∀ y, ∃ raw, RawChart D c₀ A₀ y (At.chart y) raw) → ∀ (x : D.M) (Rm : ℝ), 2 ≤ Rm → Rm ≤ Smax →
        FlatAtlasCompat At (trivPsi At x (trivLam c₀ Smax)) mdlTriv Rm r₂ CA := by
  exact ntv_atlas


end Approx
end EinsteinSmallDiameter
