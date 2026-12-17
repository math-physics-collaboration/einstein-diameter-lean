import EinsteinSmallDiameter.Approx.AtlasModelsTransArrAlg
import EinsteinSmallDiameter.Approx.AtlasModelsArrGeomAux5
import EinsteinSmallDiameter.Approx.AtlasModelsArrNear4

/-!
# Array-chart transitions, part 2: chart geometry and θ̃-readings

Statements:
* G1 `tra_geo` — the centre `c_v` lifts `arrPt v`, and the flows of `afVec F y`, `‖y‖ < 13/10 rad v`, exist on `[0,1]`;
* R1 `tra_theta_close` — `‖D^j(s⁻¹Φ_v^*θ̃ − dx⁰)‖ ≤ Kθ (hiErr + g_s Rm²/s)`, `j ≤ 1`, on `B(0, 13/10 rad v)`.
Proved here: `tra_smooth` (from G1), the error scale `traE`.

**Where the bulk machinery stops.** `hiB_theta_close` (and every `cvr_*`/`cn_*` bound of the bulk curvature `FF`) needs
`rmin ≥ L_T/64` on the chart ball. Array chart points only satisfy `r ≥ 0.08 s·dist(v, L) ≥ 0.08 s/Rm`, i.e. in M2 (`s ≤ L_T/32`)
ALWAYS below `L_T/64`, and in M3 (`L_T/32 < s ≤ loB(t) L_T`) for charts with `s·dist(v,L) < L_T/5`. There the curvature of `θ̃`
contains the monopole field of the nearest plane(s), `|FF| ≍ g_s/r²`, `|∇FF| ≍ g_s/r³`, which no proved lemma bounds:
`cn_hF_dbound` bounds `h_F` only at `rmin ≥ L_T/64`. R1 therefore needs a near-plane bound of `FF` (either the explicit
Green's function of the nearest plane plus a smooth remainder, or the core cover and `close3` transported to the bulk
cover). This is the ONLY analytic input of the transitions; everything else is algebra (`tra_core`, `tra_base_rel`).

**Error scale.** The `C¹` norm of the reading error on a chart ball at `dist(v, L) = d` is
`≍ s|FF| ≍ g_s/(s d²)`, and the second derivative of the transition `τ − g` is `≍ s⁻¹ (chart ∇FF)·|v − w| ≍ g_s/(s d²)` (difference of two radial gauges
with different centres). With `d ≥ 1/Rm` this is `g_s Rm²/s`, NOT `g_s Rm/s`: the lemmas `arr_compat`, `arr_coinc` (and
`arr_reading`, `C^{1,α}`: `g_s Rm^{2+α}/s`) are false as stated when `Rm ≫ Ca` and `s ≈ 50 R₁ g_s Rm` (allowed by `ArrHyp`).
The error scale is `traE = hiErr + g_s Rm²/s`; the lemmas are stated with it in `AtlasModelsTransArrCor.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

local notation "𝓘₇" => 𝓘(ℝ, E7)

variable {Is : ℕ → ConstructionInput}

/-- **Error scale of the array transitions**: `hiErr + g_s Rm²/s` (see the module docstring; `arrErr` has
`Rm` in place of `Rm²`). -/
noncomputable def traE (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    (Rm : ℝ) : ℝ :=
  hiErr Sf k + (Is (k + Sf.N₀)).P.gs * Rm ^ 2 / hiS hI Sf k p₀

/-- `traE ≤ Rm · arrErr` and `arrErr ≤ traE` for `Rm ≥ 1` (so the lemmas with `traE` imply those with `arrErr` once
`arrErr` is taken to be `hiErr + g_s Rm^a/s`, `a ≥ 2`). -/
theorem tra_arrErr_le (hI : FamilyScales Is) (Sf : SolFamily Is) (k : ℕ) (p₀ : BulkCover (Is (k + Sf.N₀)).D)
    {Rm : ℝ} (hRm : 1 ≤ Rm) : arrErr hI Sf k p₀ Rm ≤ traE hI Sf k p₀ Rm := by
  unfold arrErr traE
  have hs := (hi_scale hI Sf k p₀).pos
  have hg := (Is (k + Sf.N₀)).P.gs_pos
  have : (Is (k + Sf.N₀)).P.gs * Rm / hiS hI Sf k p₀ ≤ (Is (k + Sf.N₀)).P.gs * Rm ^ 2 / hiS hI Sf k p₀ := by
    gcongr
    nlinarith
  linarith

/-- **G1 (shared with `arr_smooth` A1).** For every admissible centre of the array model:
(i) `c_v = arrCentre v` lifts `arrPt v`; (ii) the horizontal flow of `afVec F y` from `c_v` exists on `[0, 1]` for
`‖y‖ < 13/10 rad v`.
Test (by hand): `rad v ≤ dist(v, L)/2`, so the ray points `v + t y` keep model distance `≥ 0.35 dist(v,L) ≥ 0.35/Rm` from
`L` (and the full flow image `sqBall`-reach `1.84 rad` is not needed here). Plan: (a) `arr_rmin`: for `z` in the window
`‖z‖ ≤ Rm + 2`, `rmin(arrPt z) ≥ s·infDist(z, arrL)/2` — the own and partner planes are EXACT coordinate planes of the
`o`-frame (`tra_arrPt_cf`; `rPlane` of `Φ_F L_γ σ(0,0,c₀+2j)` vs the coordinate distance: copy of `mdl_rmin_ge_infDist`
with the 3-plane `cylPlane3` instead of `cylPlane`, distortion `m̃|w| ≤ L_T/L_b`), all other planes are at true distance
`≥ L_b/4 ≥ 2(Rm+2)s` (`ArrHyp` far condition, `ArrFrameAt` nearest meeting point, parities); (b) `r ≥ s·0.35/(2Rm) ≥
8 R₁g_s > R` by the margin `50 R Rm ≤ s`; (c) lift: `mdl_lift_exists`, `rotB` keeps `bulkProj`, `v = 0`: `p₀` and
`ArrFrameAt` (`arrPt 0 = y₀`); (d) flow: copy of `mdl_flowDomain_model` with the base curve `tra_base_cf`-form (the base
point of the flow at time `t` is `Φ_F(E_o((ξ+v) ⋆ t y))`, whose `o`-frame coordinate is `ξ + v + t y` up to the BCH
fibre term, invisible to the base distance), then `TauCeti.ordConnected_setOf_mem_flowDomain` as in `trh_geo_flow`. -/
theorem tra_geo (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        bulkProj (Is (k + Sf.N₀)).D (arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) =
          arrPt (Is (k + Sf.N₀)).P fr (hiS hI Sf k p₀) v ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ τ ∈ Icc (0 : ℝ) 1,
          (τ, arrCentre (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) ∈
            TauCeti.flowDomain (hVec (Is (k + Sf.N₀)) (hiS hI Sf k p₀ • v16 (afVec fr.F y))) := by
  exact arrGE_geo hI C K Kt Cp

/-- The unsquashed array chart is smooth on `B(0, 13/10 rad v)` once the flows exist (as `trh_geo_smooth`). -/
theorem tra_smooth (I : ConstructionInput) (p₀ : BulkCover I.D) (fr : ArrFrame) (s : ℝ) (v : E7) {r : ℝ}
    (hdom : ∀ y ∈ ball (0 : E7) r, ((1 : ℝ), arrCentre I p₀ fr s v) ∈
      TauCeti.flowDomain (hVec I (s • v16 (afVec fr.F y)))) :
    ContMDiffOn 𝓘₇ 𝓘₇ ∞ (traPhi I p₀ fr s v) (ball 0 r) := by
  intro y hy
  exact (abx_chart_smoothAt I _ s (w := afVec fr.F) (traAfL fr.F).contDiff (hdom y hy)).contMDiffWithinAt

/-- **R1 (the near-plane analysis).** `θ̃`-reading smallness of the unsquashed array charts, with
the first derivative, on `B(0, 13/10 rad v)`: `‖D^j traErr(Φ_v)‖ ≤ Kθ·traE`, `j ≤ 1`, `Kθ` before the family.
Test (by hand): radial gauge, so `|e(y)| ≲ |y|·s|FF|` and `|De| ≲ s|FF| + |y| s²|∇FF|`
on the ball; `s|FF| ≲ m̃ s + s g_s/r² + s ε log/ϱ`, `r ≥ 0.35·s d` (`d = dist(v,L) ≥ 1/Rm`, ball radius `≤ 0.65 d`):
`s g_s/r² ≤ 9 g_s/(s d²) ≤ 9 g_s Rm²/s`; `m̃ s·Rm³ ≤ hiErr` and `ε log(1/ε) Rm⁴ ≤ hiErr` for `Rm ≤ hiRX` (`trh_tail`).
Plan: (a) where the whole ball has `rmin ≥ L_T/64` (`s d ≥ L_T/5`): `hiB_theta_close` applied to `Φ_F⁻¹`-conjugated chart:
`traPhi v = bulkChartUp(c_v, s, afVec F ·)` is `bulkChartUp(c_v, s, ·) ∘ traAfL F` and `traAfL F` is an isometry fixing
`dx⁰` (`tra_afVec_coord0`), so the error is `(traAfL F)^*` of the `hiB_theta_close` error (with `R := 2Rm`, `ρ := s`);
(b) near-plane balls: `abk_G_identity` (`chartReading` of `dθ̃` is `pullAlt abxLam (FF ∘ base)`), and a bound of `FF` at
`R < r < L_T/64`: `FF = F₀ + β − Σ_F ⋆ dh_F`, split `h_F = G_near + h_rest` with `G_near` the Green's function of the nearest
plane(s) (`|∇^j G_near| ≤ C g_s r^{-1-j}`) and `h_rest` bounded as in `cfb_hF_dbound` with `ϱ := L_T` — the remainder bound is
the missing library piece; (c) integrate along rays as in `hiB_theta_close`. -/
theorem tra_theta_close (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kθ : ℝ), 0 ≤ Kθ ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm,
        ContDiffOn ℝ 1 (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v) (hiS hI Sf k p₀))
          (ball 0 (13 / 10 * (arrM hI Sf k p₀ fr).rad v)) ∧
        ∀ y ∈ ball (0 : E7) (13 / 10 * (arrM hI Sf k p₀ fr).rad v), ∀ j ≤ 1,
          ‖iteratedFDeriv ℝ j (traErr (Is (k + Sf.N₀)) (traPhi (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) v)
            (hiS hI Sf k p₀)) y‖ ≤ Kθ * traE hI Sf k p₀ Rm := by
  exact ArrNear.tra_theta_close' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
