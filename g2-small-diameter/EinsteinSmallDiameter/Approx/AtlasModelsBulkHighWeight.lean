import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighWeightAux4

/-!
# M4 clause lemmas: weights and base points

Exact base geometry (`rPlane`, `Xpl_fst/snd/thd`) plus `L_T/s`, `g_s/s` errors.
Notation: `x = Sf.bulkMapD hI k p₀`, `s = hiS hI Sf k p₀ = ρ(x)`, `I = Is (k + Sf.N₀)`; `hiMV` (capped type (v)),
`hiMIV t hne` (coarse type (iv), window `hiW t`), `hiPsi m R` (charts `mdlPsi`), all in `AtlasModelsBulkHighCtx.lean`.
Every lemma has the tail form of `models_bulkHigh` (threshold `N₁` and constants chosen before the family), the size range
`modelRlo ≤ R ≤ hiRX Sf k` (coarse models: size `min R (modelS t)`, regime `s/L_b < hiC1 t`), and error `ε ≥ C · hiErr Sf k`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M4-IV0.** In the coarse regime the cluster is non-empty: the plane realising the base distance
of `x` (`≤ r(x) = s`, as `s < L_b`) is at rescaled distance `≤ 1 ≤ hiW t` from `0`. -/
theorem hiIV_nonempty (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t → (hiCl hI Sf k p₀ t).Nonempty := by
  exact whl_hiIV_nonempty hI hF Yc hY C K Kt Cp

/-- **M4-V3 ((B1′) weight, capped model).** `|ρ(Ψ_v p)/s − min(dist(p, L), L_b/s)| ≤ ε`.
Plan: the `H`-point of `Ψ_v p` has base coordinates `Lᵢyⁱ(π p₀) + s pⁱ` EXACTLY (base of `H` abelian; `abx_chartUp_base`),
so `s · dist(p, L)` is the base distance `ρ_b` to the base planes; for each array, `min_c r_P ∈ [ρ_b, √(ρ_b² + L_T²)]`
(`Xpl_fst`, `Xpl_snd` are the base offsets, `Xpl_thd = L_T(… − c)`, `c` even), so `|r − ρ_b| ≤ L_T`, and
`ρ = min(max(r, g_s), L_b)` gives `|ρ/s − min(ρ_b/s, L_b/s)| ≤ (L_T + g_s)/s ≤ 2(L_T/L_b)^{1/2} ≤ 2 hiErr`; `dInf` uses the cap
`max 1 (L_b/s) = L_b/s`. -/
theorem hiV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cw * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ p ∈ ball v ((hiMV hI Sf k p₀).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMV hI Sf k p₀).dInf p| ≤ ε := by
  exact whl_hiV_weight hI hF Yc hY C K Kt Cp

/-- **M4-IV3 ((B1′) weight, coarse model).** As M4-V3 with `dInf = dist(·, L_cl)`: for `‖p‖ ≤ S(t) + 1` the
nearest base plane meets `closedBall 0 (2‖p‖ + 1) ⊆ closedBall 0 (hiW t)` (so it is in the cluster) and its rescaled distance
`≤ hiW t < L_b/s` (regime `s/L_b < hiC1 t`), so the cap `L_b` of `ρ` is inactive. -/
theorem hiIV_weight (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cw : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cw * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), ∀ p ∈ ball v ((hiMIV hI Sf k p₀ t hne).rad v),
          |(Sf.datum hI k).ρ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v p) / (Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀) - (hiMIV hI Sf k p₀ t hne).dInf p| ≤ ε := by
  exact whl_hiIV_weight hI hF Yc hY C K Kt Cp

/-- **M4-V4 ((B2′), capped model).** `0 ∈ Adm R` (`dist(0, L) = ρ_b(x)/s ≥ (1 − (L_T/s)²)^{1/2} ≥ 1/2
≥ 1/R`: `r(x) ≥ s` in the upper bulk) and `Ψ_0 0 = x` (`mdlCentre … 0 = p₀`, `sqBall _ 0 = 0`, `hFlow I 0 p₀ = p₀`,
`rotB I 0 = id`). -/
theorem hiV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        (0 : E7) ∈ (hiMV hI Sf k p₀).Adm R ∧ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) 0 0 = (Sf.bulkMapD hI k p₀) := by
  exact whl_hiV_base hI hF Yc hY C K Kt Cp

/-- **M4-IV4 ((B2′), coarse model).** As M4-V4; size `min R (S t) ≥ 2`. -/
theorem hiIV_base (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        (0 : E7) ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)) ∧ (hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) 0 0 = (Sf.bulkMapD hI k p₀) := by
  exact whl_hiIV_base hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
