import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighSmoothAux2

/-!
# M4 clause lemmas: smoothness of the model charts

The flow-domain condition for `mdlPsi`.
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

/-- **M4-V1 ((B1′) smoothness clause of `FlatCharts`, capped model).** Every chart `Ψ_v` is smooth on `ℝ⁷`.
Non-admissible `v`: constant. Admissible `v`: the centre `c_v` exists (`bulkLift` finds a lift: the `H`-point
`π(p₀)·exp(s v_H)` has base distance `≥ s·dist(v, L) ≥ s/R` from all base planes, so `rmin ≥ s/R > R₁ g_s`: `rmin ≥` base distance,
`Construction.Xpl_fst/snd`), and for `w = sqBall(rad v)(p − v)`, `‖w‖ ≤ √2 rad v ≤ dist(v, L)/√2`, the straight base segment
from `c_v` keeps base distance `≥ (1 − 1/√2) s·dist(v, L) ≥ 0.29 s/R ≫ R₁g_s` (`s ≥ √(L_T L_b)`, `R ≤ (L_b/L_T)^{1/16}`), so
`((1, c_v)) ∈ flowDomain (hVec I (s • v16 w))` (projected curve explicit, `abx_flow_base_cf`; circle fibres compact: the
argument of `abx_hdom_gen` with the margin replaced by this distance bound, cf. the wider copies `abr_hdom_wide`); smoothness
in `p` as in `abx_chart_smoothAt` / `abr_phi2_smooth`, `sqBall` smooth for `rad v > 0`. -/
theorem hiV_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) := by
  exact msm_hiV hI hF Yc hY C K Kt Cp

/-- **M4-IV1 (smoothness, coarse model).** As M4-V1; the planes outside the cluster are at distance
`≥ hiW t − ‖v‖ − √2 ≥ S(t) + 1` from the chart balls (`‖v‖ ≤ S(t)`), so only the cluster matters. -/
theorem hiIV_smooth (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ v, ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) := by
  exact msm_hiIV hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
