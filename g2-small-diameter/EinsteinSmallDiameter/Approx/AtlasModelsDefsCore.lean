import EinsteinSmallDiameter.Approx.AtlasModelsDefs

/-!
# Definitions for the core models lemma M1

Definitions only.
* `GoodChartY AH Cy chartY` — the properties of the common `Y`-atlas used by the core lemmas: the three `CoreModel` fields
  and uniform bounds (metric comparison and `C³` bounds of the readings of `g_Y` and of the triple `W` on `B(0,1)`;
  `r_Y` moves by `≤ 1` on all of `E4`). Existence: `exists_goodChartY` (`AtlasModelsCoreScales.lean`).
* `coreMdl AH κ' chartY hc` — the core model with scale `κ'` (clamped to `(0,1]`, junk `1` outside) and atlas `chartY`.
* `corePsi I F d n s Δ` — the core chart map `(t, y) ↦ coreMap F (n · nScale(s t), Δ y)`; honest models use `Δ = ycast`
  (the identity of `Y`), crude models (`κR < 1`, the band `t ≤ κ < 1/R`) use `Δ = ycast ∘ yCollapse z λ`.
* `hHat`, `yRay`, `yCollapse` — the crude stretch: `y ↦ yRay z (λ · hHat(r_Y y))`, where `yRay z ρ` is the
  point at radius `ρ` on the radial ray of the end through `endMap z`, and `hHat r = max`-like smooth clamp of `r` from below
  at `R₁ + 1` (`= r` for `r ≥ R₁ + 2`). It factors through a CURVE, so it kills the pull-back of the 2-forms `W_i` (all
  `Y`-terms of the crude reading are `O(1/R²)` anyway), and keeps `ρ/s ≥ (R₁ + 1)/R ≥ m.κ` everywhere on the chart, which
  is what (A8) needs: a plain radial stretch maps the tip of `Y` to points with
  `ρ/s ≈ κ ≪ m.κ = 1/R`, where (A8) fails (no `CA r` independent of `t`).
* `zPre AH y` — a preimage of `y` under `endMap` (if `r_Y y > R₁`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models Construction.AHEndModel

/-- Transport of points of `Y` along an equality of packages (`hY : (Is N).AH = Yc.ah`). -/
def ycast {A B : AtiyahHitchinData} (h : A = B) : A.Y → B.Y := fun y => cast (congrArg AtiyahHitchinData.Y h) y

/-- Smooth clamp of the radius from below: `R₁ + 1 + χ(r − R₁ − 1)(r − R₁ − 1)` (`χ = smoothTransition`): `= R₁ + 1` for
`r ≤ R₁ + 1`, `= r` for `r ≥ R₁ + 2`, `≥ R₁ + 1` and `≤ max r (R₁ + 2)` everywhere. -/
noncomputable def hHat (AH : AtiyahHitchinData) (r : ℝ) : ℝ :=
  AH.R₁ + 1 + Real.smoothTransition (r - AH.R₁ - 1) * (r - AH.R₁ - 1)

/-- The point at radius `ρ` on the radial ray of the end through `endMap z`: `endMap(√(ρ/|z|²) z)` (`r_Y = ρ` there for
`ρ > R₁`, `r_endMap`). -/
noncomputable def yRay (AH : AtiyahHitchinData) (z : C2) (ρ : ℝ) : AH.Y :=
  AH.endMap (Real.sqrt (ρ / sqNorm z) • z)

/-- The collapsed stretch of crude core models: `y ↦ yRay z (λ · hHat(r_Y y))`. -/
noncomputable def yCollapse (AH : AtiyahHitchinData) (z : C2) (lam : ℝ) (y : AH.Y) : AH.Y :=
  yRay AH z (lam * hHat AH (AH.r y))

open Classical in
/-- A preimage of `y` under the end map (junk `0` if `r_Y y ≤ R₁`). -/
noncomputable def zPre (AH : AtiyahHitchinData) (y : AH.Y) : C2 :=
  if h : ∃ z, AH.R₁ < sqNorm z ∧ AH.endMap z = y then h.choose else 0

/-- The reading of the metric of `Y` in the chart `chartY y` (coefficients in the standard basis of `E4`). -/
noncomputable def chartGRead (AH : AtiyahHitchinData) (chartY : AH.Y → E4 → AH.Y) (y : AH.Y) (w : E4) :
    Fin 4 → Fin 4 → ℝ :=
  fun a b => @inner ℝ (TangentSpace 𝓘(ℝ, E4) (chartY y w)) _
    (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) w (basisE4 a)) (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) w (basisE4 b))

/-- The reading of the triple `W_i` in the chart `chartY y`. -/
noncomputable def chartWRead (AH : AtiyahHitchinData) (chartY : AH.Y → E4 → AH.Y) (i : Fin 3) (y : AH.Y) (w : E4) :
    Fin 4 → Fin 4 → ℝ :=
  fun a b => (AH.W i).val (chartY y w)
    ![mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) w (basisE4 a), mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) w (basisE4 b)]

/-- **A good `Y`-atlas with constant `Cy`**: the `CoreModel` fields, and on `B(0, 1)` uniformly in `y`: metric comparison
`Cy⁻¹|u|² ≤ |d chartY u|² ≤ Cy|u|²` and `C³` bounds `≤ Cy` of the readings of `g_Y` and `W_i` (unit-scale bounded
geometry of the Atiyah–Hitchin manifold); on ALL of `E4`: `|r_Y ∘ chartY y − r_Y y| ≤ 1` (squashed charts of small radius;
needed because `CoreCharts` asks for smoothness of the chart on all of `ℝ⁷` and `toCoreCover` is junk outside
`{g_s r_Y < r₁}`); LAST clause : the derivatives of orders `1..3` of `hHat ∘ r_Y ∘ chartY y` on `B(0,1)`
are `≤ Cy` (order `0` is excluded: `hHat(r_Y y) ≈ r_Y y` is unbounded over `Y`). -/
def GoodChartY (AH : AtiyahHitchinData) (Cy : ℝ) (chartY : AH.Y → E4 → AH.Y) : Prop :=
  (∀ y, ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ (chartY y)) ∧ (∀ y, chartY y 0 = y) ∧
    (∀ y, (mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) 0).IsInvertible) ∧
    (∀ y, ∀ w ∈ ball (0 : E4) 1, ∀ u : E4,
      Cy⁻¹ * ‖u‖ ^ 2 ≤ ‖mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) w u‖ ^ 2 ∧
        ‖mfderiv 𝓘(ℝ, E4) 𝓘(ℝ, E4) (chartY y) w u‖ ^ 2 ≤ Cy * ‖u‖ ^ 2) ∧
    (∀ y w, |AH.r (chartY y w) - AH.r y| ≤ 1) ∧
    (∀ y, ∀ j ≤ 3, ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j (chartGRead AH chartY y) w‖ ≤ Cy) ∧
    (∀ y (i : Fin 3), ∀ j ≤ 3, ∀ w ∈ ball (0 : E4) 1, ‖iteratedFDeriv ℝ j (chartWRead AH chartY i y) w‖ ≤ Cy) ∧
    (∀ y, ∀ j, 1 ≤ j → j ≤ 3 → ∀ w ∈ ball (0 : E4) 1,
      ‖iteratedFDeriv ℝ j (fun w => hHat AH (AH.r (chartY y w))) w‖ ≤ Cy)

open Classical in
/-- **The core model** with scale `κ'` (used when `0 < κ' ≤ 1`; junk `1` otherwise) and the good atlas `chartY`. -/
noncomputable def coreMdl (AH : AtiyahHitchinData) (κ' : ℝ) {Cy : ℝ} (chartY : AH.Y → E4 → AH.Y)
    (hc : GoodChartY AH Cy chartY) : CoreModel AH where
  κ := if 0 < κ' ∧ κ' ≤ 1 then κ' else 1
  κ_pos := by split_ifs with h <;> [exact h.1; exact one_pos]
  κ_le := by split_ifs with h <;> [exact h.2; exact le_rfl]
  chartY := chartY
  chartY_smooth := hc.1
  chartY_zero := hc.2.1
  chartY_inv := hc.2.2.1

/-- The scale of `coreMdl` is `κ'` when `0 < κ' ≤ 1`. -/
theorem coreMdl_κ (AH : AtiyahHitchinData) {κ' Cy : ℝ} (chartY : AH.Y → E4 → AH.Y) (hc : GoodChartY AH Cy chartY)
    (h0 : 0 < κ') (h1 : κ' ≤ 1) : (coreMdl AH κ' chartY hc).κ = κ' := by
  simp [coreMdl, h0, h1]

/-- The atlas of `coreMdl` is `chartY` (by definition). -/
theorem coreMdl_chartY (AH : AtiyahHitchinData) {κ' Cy : ℝ} (chartY : AH.Y → E4 → AH.Y)
    (hc : GoodChartY AH Cy chartY) : (coreMdl AH κ' chartY hc).chartY = chartY := rfl

/-- **The core chart map** `(t, y) ↦ coreMap F (n · nScale(s t), Δ y)` (junk point `d` outside the core cover). -/
noncomputable def corePsi (I : ConstructionInput) (F : Fam) (d : CoreCover I.P I.AH) (n : E3) (s : ℝ) {Y' : Type*}
    (Δ : Y' → I.AH.Y) (t : EuclideanSpace ℝ (Fin 3)) (y : Y') : I.sevenManifold.M :=
  coreMap I F (toCoreCover I d (nMul n (nScale I.P s t), Δ y))

end Approx
end EinsteinSmallDiameter
