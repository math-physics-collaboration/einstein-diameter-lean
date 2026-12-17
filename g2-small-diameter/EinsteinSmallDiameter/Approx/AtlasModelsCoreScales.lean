import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxS1
import EinsteinSmallDiameter.Approx.AtlasModelsCoreScalesAuxY5

/-!
# M1 clause lemmas: the `Y`-atlas and scale facts

Notation (`AtlasModelsCoreCtx.lean`): `x = Sf.coreMapD hI k F q`, `s = coS`, `κ = coK = g_s/s`; honest model `coMH`
(`1 ≤ κR`), crude model `coMC R` (`κR < 1`); charts `coPsiH`, `coPsiC R`; base points `coY0H`, `coY0C R`.
Tail form; the atlas constant `Cy` is quantified BEFORE the threshold and the constants (they may depend on it); size range
`modelRlo ≤ R ≤ coRX Sf k`; errors `ε ≥ C·coErr Sf k` (crude: also `Cq ≤ R ε`, the growth condition `R ε ≥ Cre`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M1-Y.** A good `Y`-atlas exists: unit-scale Gibbons–Hawking charts
`w ↦ endMap(ghZ north (x_y + w_x) (ψ_y + w⁰))` on `{r_Y ≥ R₁ + 2}` (`PointRefChartsBase.ghZ`; metric exponentially close to
negative-mass Taub–NUT, `metric_close`, `triple_close`, `V = 1 − 2/|x| ∈ [0, 1]`... bounded with all derivatives on unit balls
away from the bolt), normalised `extChartAt` charts of a finite cover of the compact `{r_Y ≤ R₁ + 3}` (as `cptChartY`), all
precomposed with `sqBall 1`-type squashes (smooth on `E4`). -/
theorem exists_goodChartY (Yc : CoreY) : ∃ (Cy : ℝ) (chartY : Yc.ah.Y → E4 → Yc.ah.Y), GoodChartY Yc.ah Cy chartY := by
  exact CoreChartY.exists_goodChartY_aux Yc.ah

/-- **M1-S1.** Every point of the core region is `coreMap F q`: `r(x) ≤ ρ(x) ≤ L_T/32 < r₁ = L_T/4`
(`ρ = max(r, g_s)` as `ρ < L_b`; `FamilyScales.r1_eq`), `coreMap_onto`. -/
theorem co_lift (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (x : (Sf.datum hI k).M)
    (hx : (Sf.datum hI k).ρ x ≤ (Sf.datum hI k).LT / 32) :
    ∃ (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH), Sf.coreMapD hI k F q = x := by
  exact csa_co_lift hI Sf k x hx

/-- **M1-S2.** Tail lower bound of `coRX = (L_T/g_s)^{1/8}` (`g_s/L_T = 3/(2π(N + N₁'))`, `FamilyScales.gs_eq`). -/
theorem coRX_ge (hI : FamilyScales Is) (B : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k, B ≤ coRX Sf k := by
  exact csa_coRX_ge hI B

/-- **M1-S3.** `coRX → ∞`. -/
theorem coRX_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (coRX Sf) atTop atTop := by
  exact csa_coRX_tendsto hI Sf

/-- **M1-S4.** `coErr → 0`. -/
theorem coErr_tendsto (hI : FamilyScales Is) (Sf : SolFamily Is) : Tendsto (coErr Sf) atTop (𝓝 0) := by
  exact csa_coErr_tendsto hI Sf


end Approx
end EinsteinSmallDiameter
