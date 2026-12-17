import EinsteinSmallDiameter.Approx.AtlasModelsTransHiGeom
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxB3
import EinsteinSmallDiameter.Approx.AtlasModelsTransHiReadAuxR1

/-!
# Transitions of the bulkHigh model charts, part 4: θ̃-readings with smallness, and the tail

* `trhErr` — the error `s⁻¹Φ_v^*θ̃ − dx⁰` of the chart at an admissible centre `v`;
* `trh_read` — `‖D^j trhErr‖ ≤ K R³(m̃s + E R)`, `j ≤ 1`, from L3 `hiB_theta_close` and the
  chart geometry (`AtlasModelsTransHiGeom`);
* `trh_tail` — the scale inequalities used by the transitions, for `2 ≤ R ≤ hiRX` in the upper bulk.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- The error of the `θ̃`-reading of the model chart at `v` (offset coordinates `y = p − v`):
`s⁻¹ Φ_v^*θ̃ − dx⁰`, `Φ_v = bulkChartUp (mdlCentre v) s`. -/
noncomputable def trhErr (I : ConstructionInput) (p₀ : BulkCover I.D) (s : ℝ) (v : E7) : E7 → Alt 1 :=
  fun y => s⁻¹ • chartReading (bulkChartUp I (mdlCentre I p₀ s v) s) (thetaCover I.D).val y - abxJ (E7.coord 0)

/-- **R1.** Smallness of the `θ̃`-reading of the model charts, with its first derivative.
Plan: `hiB_theta_close hI hF` (constants `K, N₀` first) with `ρ = s`, `c = mdlCentre I p₀ s v`, `r = rad v`
(`trh_rad_pos`), `R`; its hypotheses: `m̃ s ≤ 1/2` (`hsc.mt_le`), `1 ≤ R`, smoothness `trh_geo_smooth`, rays
`trh_geo_flow`, base identity `abx_chartUp_base` + `trh_geo_flow` at `τ = 1`, `trh_geo_rmin`. Its first conclusion
`ContDiffOn ℝ 3` of `s⁻¹ • reading` gives `ContDiffOn ℝ 1` of `trhErr` (subtract a constant, `of_le`); the second is the
bound (orders `j ≤ 1 ≤ 3`). -/
theorem trh_read (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (p₀ : BulkCover (Is N).D) (s : ℝ) (m : FlatModel) (R : ℝ),
      TrhModel (Is N).P (bulkProj (Is N).D p₀) s m R → TrhScale (Is N) s R → ∀ v ∈ m.Adm R,
      ContDiffOn ℝ 1 (trhErr (Is N) p₀ s v) (ball 0 (m.rad v)) ∧
      ∀ y ∈ ball (0 : E7) (m.rad v), ∀ j ≤ 1, ‖iteratedFDeriv ℝ j (trhErr (Is N) p₀ s v) y‖ ≤
        K * R ^ 3 * (Scales.mt (Is N).P * s + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R) := by
  obtain ⟨K, N₀, hK, hθ⟩ := hiB_theta_close hI hF
  refine ⟨K, N₀, hK, fun N hN p₀ s m R hm hsc v hv => ?_⟩
  have hR0 : 0 < R := by linarith [hsc.R_ge]
  obtain ⟨hr0, hr1⟩ := trh_rad_pos hR0 hv
  have hflow := trh_geo_flow hm hsc hv
  obtain ⟨hcd, hb⟩ := hθ N hN s hsc.pos hsc.mt_le R (by linarith [hsc.R_ge]) (mdlCentre (Is N) p₀ s v) hr0 hr1
    (trh_geo_smooth hm hsc hv) hflow
    (fun p hp => abx_chartUp_base (Is N) _ s p (hflow p hp 1 ⟨zero_le_one, le_rfl⟩))
    (fun q hq => (trh_geo_rmin hm hsc hv q hq).1) (fun q hq => (trh_geo_rmin hm hsc hv q hq).2)
  exact ⟨(hcd.sub contDiffOn_const).of_le (by norm_num), fun y hy j hj => hb y hy j (hj.trans (by norm_num))⟩

/-- **R2 (tail).** Scale inequalities of the transitions, for every constant `K` (chosen before
the threshold). With `q = L_T/L_b = famRatio`, `L₂ = L₃ = L_b` (`hsa_Lb_eq`), `s = hiS > √(L_T L_b)` (`RegBulkHigh`;
`(Sf.datum hI k).LT = P.LT`, `.Lb = Scales.Lb P` are `rfl`, see `hsa_hi_lift`), `s ≤ L_b` (`hi_scale`),
`R ≤ hiRX = q^{-1/16}`, `hiErr = q^{1/4}`, `m̃ s ≤ m̃ L_b = q/2`, `ε = g_s/L_T = 5q²/(2π)` (`gs_eq`):
* `TrhScale`: `L_T ≤ s/R` since `s/R ≥ L_T q^{-1/2+1/16}`; `16 R_P ≤ L_T` (`R_small`); `m̃ s ≤ q/2 ≤ 1/2`;
* `R³(m̃ s + E R) ≤ hiErr`: `R³ q/2 ≤ q^{13/16}/2`, `R⁴ ε log(1/ε) ≤ q^{-1/4}·C q² log(1/q) ≤ q^{1/4}` for `q` small;
* `m̃ s (2R + 4)² ≤ hiErr` (`≤ 18 q^{7/8}`), `L_T/s ≤ q^{1/2}`, `g_s/s ≤ ε`, and `K hiErr ≤ 1/(16R)` (`K q^{3/16} ≤ 1/16`);
"`q` small" from `hsa_inv_sq` (`q⁻² = 5/3 (k + N₀ + N₁')`), threshold `N₁` depending on `K`. -/
theorem trh_tail (hI : FamilyScales Is) (K : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, N₁ ≤ Sf.N₀ → ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D),
      RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) → ∀ R : ℝ, 2 ≤ R → R ≤ hiRX Sf k →
      TrhScale (Is (k + Sf.N₀)) (hiS hI Sf k p₀) R ∧
      R ^ 3 * (Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ + Scales.ε (Is (k + Sf.N₀)).P *
        Real.log (1 / Scales.ε (Is (k + Sf.N₀)).P) * R) ≤ hiErr Sf k ∧
      Scales.mt (Is (k + Sf.N₀)).P * hiS hI Sf k p₀ * (2 * R + 4) ^ 2 ≤ hiErr Sf k ∧
      (Is (k + Sf.N₀)).P.LT / hiS hI Sf k p₀ ≤ hiErr Sf k ∧
      (Is (k + Sf.N₀)).P.gs / hiS hI Sf k p₀ ≤ hiErr Sf k ∧
      K * hiErr Sf k ≤ 1 / (16 * R) := by
  exact trh_tail' hI K

end Approx
end EinsteinSmallDiameter
