import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAuxW1b

/-!
# AtlasModelsCoreReadingAux3: the re-centred unit charts

Two lemmas, both generic in the member `I` (no family, no `hY`): the `Y`-atlas is any family
`chartY : I.AH.Y → E4 → I.AH.Y` with `GoodChartY I.AH Cy chartY` (`coRA_good_cast` transports the atlas of `Yc.ah`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace CoreReadingA3

open Construction Existence Nil Models Construction.AHEndModel AtlasCpt15 CoreReadingA2

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- **CR-3a.** Transport of a good atlas along `h : A = B`: `y ↦ ycast h.symm ∘ chartY (ycast h y)`.
Plan: `subst h`; `ycast rfl = id` (`cast rfl`), then the statement is `hc` itself (`simp only [ycast, cast_eq]`). Also the
identities used at the call site: `ycast h.symm ∘ chartY y = (transported chartY) (ycast h.symm y)` (`cast_cast`) and
`r_A (ycast h.symm y) = r_B y`. -/
theorem coRA_good_cast {A B : AtiyahHitchinData} (h : A = B) {Cy : ℝ} {chartY : B.Y → E4 → B.Y}
    (hc : GoodChartY B Cy chartY) :
    GoodChartY A Cy (fun y w ↦ ycast h.symm (chartY (ycast h y) w)) ∧
      (∀ y : B.Y, (fun w ↦ ycast h.symm (chartY y w)) =
        (fun y w ↦ ycast h.symm (chartY (ycast h y) w)) (ycast h.symm y)) ∧
      ∀ y : B.Y, A.r (ycast h.symm y) = B.r y := by
  subst h
  exact ⟨hc, fun y => rfl, fun y => rfl⟩

/-- **CR-3b (`RefPhi` and regularity of the re-centred chart `coRA_hat`).** For a good atlas with constant `Cy`
there is `A > 0` (depending on `Cy` only) such that for every member `I`, junk point `d`, base point `n₀ ∈ N`, centre
`y ∈ Y` with `r_Y(y) ≤ R` and `g_s(R + 1) < r_c`: the chart `Φ̂ = coRA_hat I d n₀ (chartY y) a` (`a = coRA_a Cy`) is smooth on
`ℝ⁷`, lies in `{g_s r_Y < r_c}`, and `φ_prod` has the `RefPhi` bounds at scale `g_s/a` on `B(0, 1)`.

Plan (template: `acpt_piece_refPhi'` (`AtlasCptAux17`), `acpt_unit_refPhi`, `acpt_gChart_mdiff` (`AtlasCptAux19`),
`acpt_Phi_smooth` (`AtlasCptAux20`)):
1. Not junk: `(gChart … v).2 = chartY y (wProj v)` (`a • (0 + a⁻¹ • w) = w`), and `|r_Y(chartY y w) − r_Y y| ≤ 1` for ALL `w`
   (`GoodChartY`, 5th clause), so `g_s r_Y ≤ g_s (R + 1) < r_c` and `< r₁` (both are hypotheses: `Params` only has
   `r₁ ≤ L_T/4`). Then `toCoreCover = ⟨gChart v, _⟩` (`dif_pos`); this gives the
   second clause, and smoothness from `rawChart_contMDiffAt` + `contMDiff_subtype` (as `acpt_Phi_smooth`).
2. `RefPhi` for `gChart` (`E3 × Y`-valued, `phiProdX`): `refPhi_gen c0 CY` with `c0 = 1`, `τ = a⁻¹`, `s = g_s/a`, `g = chartY y ∘ (a·)`:
   * `|s L_T/(L₂L₃)| ≤ 1`: `s = g_s/a ≤ g_s ≤ L_T` (hypothesis) and `4L_T ≤ L₂`, `4L_T ≤ L₃` (`Params.L2_ge`, `L3_ge`);
   * metric `½|u|² ≤ |dg u|²`: `dg = a · d chartY (wProj p)` and `|d chartY u|² ≥ Cy⁻¹|u|²` on `B(0,1)`, `a² Cy⁻¹ ≥ ½` since
     `a = |Cy| + 1` (and `Cy > 0` follows from `GoodChartY`: the upper bound `|d chartY 0 u|² ≤ Cy|u|²` with `d chartY 0` invertible);
   * `JB 3 (ball 0 1) (ycg AH g 0 a⁻¹ (W j))` with `CY = C(Cy)`: `ycg … p = a² · (chartWRead … (wProj p))`-coefficients composed with
     `wProj`, i.e. `jb_ycg_W` (`AtlasCptAux15`) applied with the jet bounds of `chartWRead` (`GoodChartY`, last clause) — the
     dilation by `a` multiplies the order-`j` bound by `a^{2+j}` (`a ≥ 1`, `j ≤ 3`: factor `a⁵`).
3. Transfer `RefPhi` from `gChart` / `phiProdX` to `coRA_hat` / `phiProd`: pointwise `reading_val_phiProd` (`AtlasCptAux22`),
   since `(coRA_hat … v).1 = gChart … v` for every `v` (step 1); `RefPhi` is a statement about the function `p ↦ reading`, so
   rewrite with `funext`.
Constants: `A := A₀` of `refPhi_gen 1 CY`. -/
theorem coRA_hat_props (Cy : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I : ConstructionInput) (chartY : I.AH.Y → E4 → I.AH.Y), GoodChartY I.AH Cy chartY →
      ∀ (d : CoreCover I.P I.AH) (n₀ : E3) (y : I.AH.Y) (R : ℝ), I.AH.r y ≤ R →
        I.P.gs * (R + 1) < Scales.rc I.P → I.P.gs * (R + 1) < I.P.r1 → I.P.gs ≤ I.P.LT →
        ContMDiff 𝓘₇ 𝓘₇ ∞ (coRA_hat I d n₀ (chartY y) (coRA_a Cy)) ∧
        (∀ p, I.P.gs * I.AH.r (coRA_hat I d n₀ (chartY y) (coRA_a Cy) p).1.2 < Scales.rc I.P) ∧
        RefPhi (phiProd I.P I.AH) (coRA_hat I d n₀ (chartY y) (coRA_a Cy)) (I.P.gs / coRA_a Cy) A := by
  exact CoreReadingW1.coRA_hat_props' Cy

end CoreReadingA3
end Approx
end EinsteinSmallDiameter
