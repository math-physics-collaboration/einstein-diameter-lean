import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreBaseAux2

/-!
# M1 clause lemmas: base points and smoothness of the core charts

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

/-- **M1-H1 (`CoreCharts` base point, honest model).** `Ψ(0, y_x) = x` (`nMul n 0 = n`,
`nScale s 0 = 0`, `toCoreCover d q.1 = q`, `ycast` round trip) and `r_Y(y_x) ≤ R`: `g_s r_Y(y_x) = r(x)` (`coreMap_radius`),
`ρ(x) = max(r(x), g_s)` (`ρ ≤ L_T/32 < L_b`), so `r_Y(y_x) ≤ s/g_s = 1/κ ≤ R`. -/
theorem coH_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        (coPsiH hI Sf Yc hY k F q) 0 (coY0H Sf Yc hY k q) = (Sf.coreMapD hI k F q) ∧ Yc.ah.r (coY0H Sf Yc hY k q) ≤ R := by
  exact CoreBaseAux.coH_base_full hI hF Yc hY C K Kt Cp

/-- **M1-C1 (base point, crude model).** `κR < 1` forces `s > g_s R ≥ g_s`, so `s = r(x)` and
`r_Y(y_x) = 1/κ > R ≥ R₁ + 2`: `y_x` is in the end, `z_x = zPre y_x` is a preimage (`endMap_surj`), and
`yCollapse z_x (1/(κR)) (yRay z_x R) = yRay z_x ((1/(κR)) hHat R) = yRay z_x (1/κ) = endMap z_x = y_x` (`hHat R = R` as
`R ≥ R₁ + 2`; `r_endMap`, `sqNorm` of `√(ρ/|z|²) z`); `r_Y(yRay z_x R) = R`. -/
theorem coC_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
        (coPsiC hI Sf Yc hY k F q R) 0 (coY0C Sf Yc hY k q R) = (Sf.coreMapD hI k F q) ∧ Yc.ah.r (coY0C Sf Yc hY k q R) ≤ R := by
  exact CoreBaseAux.coC_base_full hI hF Yc hY C K Kt Cp

/-- **M1-H2 (chart smoothness, honest model).** `Φ = Ψ(t₀ + tProj ·, chartY y (wProj ·))` is smooth
on ALL of `ℝ⁷` (`toCoreCover` is a junk-valued `if`, smooth only where the point stays in `coreCoverOpens = {g_s r_Y < r₁}`;
the `N`-part is unrestricted): `GoodChartY` gives `r_Y(chartY y w) ≤ r_Y(y) + 1 ≤ R + 1` for every `w`, and
`g_s(R + 1) < r₁ = L_T/4` (`R ≤ coRX = (L_T/g_s)^{1/8}`, tail); then `coreMap_smooth`, `nMul`/`nScale` polynomial, `ycast` (an
equality cast) and `toCoreCover = Subtype.mk` on an open neighbourhood. -/
theorem coH_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      1 ≤ coK hI Sf k F q * R →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : E7 ↦ (coPsiH hI Sf Yc hY k F q) (t₀ + tProj p) ((coMH hI Sf Yc k F q chartY hc).chartY y (wProj p))) := by
  exact CoreBaseAux.coH_smooth_full hI hF Yc hY C K Kt Cp

/-- **M1-C2 (chart smoothness, crude model).** As M1-H2; `yCollapse` is smooth on `Y` (`hHat ∘ r` is
constant near `{r ≤ R₁ + 1}` and `r` is smooth on the end, `r ∘ endMap = sqNorm`), with values on the ray at radius
`(1/(κR)) hHat(r_Y) ≤ (R + 1)/(κR)` (`r_Y ≤ R + 1`, `hHat r ≤ max r (R₁ + 2)`, `R ≥ R₁ + 2`), so
`g_s r_Y ≤ s(R + 1)/R ≤ 5s/4 ≤ 5L_T/128 < r₁`. -/
theorem coC_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∀ Cy : ℝ, ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (hc : GoodChartY Yc.ah Cy chartY),
      ∀ k (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH),
      (Sf.datum hI k).ρ (Sf.coreMapD hI k F q) ≤ (Sf.datum hI k).LT / 32 →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ coRX Sf k →
      coK hI Sf k F q * R < 1 →
        ∀ t₀ : EuclideanSpace ℝ (Fin 3), ‖t₀‖ ≤ R → ∀ y : Yc.ah.Y, Yc.ah.r y ≤ R →
          ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p : E7 ↦ (coPsiC hI Sf Yc hY k F q R) (t₀ + tProj p) ((coMC Yc chartY hc R).chartY y (wProj p))) := by
  exact CoreBaseAux.coC_smooth_full hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
