import EinsteinSmallDiameter.Approx.AtlasModelsArrWeightAux2
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC4
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux2
import EinsteinSmallDiameter.Approx.AtlasModelsArrFarAux5

/-!
# Array readings, FAR part: points with `rmin ≥ 2r_c` near them

Where the bulk machinery applies. On a chart ball `B(v, rad v)` the points have `dist(·, L) ∈ [d/2, 3d/2]`, `d = dist(v, L)`.
If ONE point `p` of the ball has `rmin(Ψ_v p) ≥ 2r_c = L_T/4`, then `s d ≥ L_T/6 · (1 − δ)` and EVERY point of the ball has
`rmin ≥ (1 − δ) s d/2 ≥ L_T/13 ≥ L_T/64` (hypothesis `hrm` of the `hiB`/`hiC` lemmas) and `varrho ≥ s/(2 · 2Rm)` (hypothesis
`hvr` with `R := 2Rm ≤ 2 hiRX`, allowed by `hiC_num`). So the readings of `θ̃`, `eᵃ`, `c_F` with smallness hold on the WHOLE
ball, but `φ_app = φ_add` only where `rmin ≥ 2r_c`: the far part is a statement about jets at such points.
* `arrR_phiAdd_jets` (copy): the jets version of `hiC_phi_close`.
* `arrR_far_jets`: jets of order `≤ 2` of the array reading at far points are `≤ Kf · hiErr`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models BulkTorsion

variable {Is : ℕ → ConstructionInput}

/-- **Jets of the `φ_add` reading at a general centre (copy of `hiC_phi_close`).** Same hypotheses as
`hiC_phi_close` (`AtlasModelsBulkHighReadingAuxC2.lean`); conclusion: the reading is `C²` on `B(0, r)` and its jets of order
`≤ 2` are `≤ K · R³(m̃ρ + E R)` there. Plan: the proof of `hiC_phi_close` computes exactly these three bounds (`hiC_comp_small`
applied to `g(a₀ + w)`, `a = (ρ⁻¹abxLam, θ-reading, c_F)`) before calling `hiC_holder1`; stop there and convert
`fderiv`/`fderiv ∘ fderiv` to `iteratedFDeriv` (`norm_iteratedFDeriv_one`, `norm_iteratedFDeriv_fderiv`). -/
theorem arrR_phiAdd_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K K₂ N₀ : ℝ), 0 ≤ K ∧ 0 ≤ K₂ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ R : ℝ, 1 ≤ R → ∀ (c : BulkCover (Is N).D) {r : ℝ}, 0 < r → r ≤ 1 →
      ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (bulkChartUp (Is N) c ρ) (ball 0 r) →
      (∀ y ∈ ball (0 : E7) r, ∀ τ ∈ Icc (0 : ℝ) 1,
        (τ, c) ∈ TauCeti.flowDomain (hVec (Is N) (ρ • v16 y))) →
      (∀ p ∈ ball (0 : E7) r, toE6 (bulkProj (Is N).D (bulkChartUp (Is N) c ρ p)) =
        abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) p) →
      (∀ q ∈ ball (0 : E7) r, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      (∀ q ∈ ball (0 : E7) r, ρ / (2 * R) ≤ varrho (Is N).P
        (toE6.symm (abxBase (Is N).P ρ (toE6 (bulkProj (Is N).D c)) q))) →
      K₂ * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R)) ≤ 1 →
      ContDiffOn ℝ 2 (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p - stdPhi)
        (ball 0 r) ∧
      ∀ x ∈ ball (0 : E7) r, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (fun p => ρ⁻¹ ^ 3 • chartReading (bulkChartUp (Is N) c ρ) (phiAdd (Is N)) p - stdPhi) x‖ ≤
        K * (R ^ 3 * (Scales.mt (Is N).P * ρ + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * R)) := by
  exact arrF_phiAdd_jets hI hF

/-- **Far jets of the array reading.** Tail form, constants before the family. At a point `p` of the chart
ball near which `rmin ≥ 2r_c` (the lift `arrUp` of the chart), the jets of order `≤ 2` of `s⁻³Ψ_v^*φ_app − φ₀` are
`≤ Kf · hiErr`.
Plan: (1) on `B(v, rad v)`, `sqBall(13/10 · rad v)(q − v) = q − v` (`acpt_sqBall_eq`), so `arrUp v q = bulkChartUp(c_v, s,
afVec F (q − v))`; (2) the hypotheses of `arrR_phiAdd_jets` with `c = c_v`, `ρ = s`, `R = 2Rm`, `r = rad v`, at the point
`afVec F (q − v)` (an isometry of `B(0, rad v)`): smoothness and flow domain from `arrG_chart` (`37/20 ≥ 1`), base identity
`abx_chartUp_base`, `hrm`/`hvr` from `arrG_chart` (iv) + `arrG_rmin` as in the module docstring (the far point `p` gives
`s · dist(p + e, L) ≥ L_T/(4(1 + δ))`); (3) near `p`, `bulk_eq` (`rmin ≥ 2r_c` on a neighbourhood) and the chain rule
`SBLTAux2.reading_comp_at` give `chartReading (bulkMap ∘ arrUp v) φ_app = chartReading (arrUp v) φ_add` near `p`
(`Filter.EventuallyEq.iteratedFDeriv_eq`); (4) `afVec F` preserves `φ₀` (prove
`pullAlt (arrAfL F) stdPhi = stdPhi` by `fin_cases` on the 35 basis triples or via `elemForm`) and is a linear isometry, so the
jets transfer with factor `1` (`coRA_iter_transfer`); (5) `hiC_num` with `R = 2Rm ≤ 2 hiRX`: `K·B ≤ 36 K hiErr`. -/
theorem arrR_far_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Kf : ℝ), 0 ≤ Kf ∧ ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, ∀ p ∈ ball v ((arrM hI Sf k p₀ fr).rad v),
        (∀ᶠ q in 𝓝 p, 2 * Scales.rc (Is (k + Sf.N₀)).P ≤
          rmin (Is (k + Sf.N₀)).P.L2 (Is (k + Sf.N₀)).P.L3 (Is (k + Sf.N₀)).P.LT (bulkProj (Is (k + Sf.N₀)).D
            (arrUp (Is (k + Sf.N₀)) p₀ fr (hiS hI Sf k p₀) (arrM hI Sf k p₀ fr) v q))) →
        ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (arrReadF hI Sf k p₀ fr Rm v) p‖ ≤ Kf * hiErr Sf k := by
  exact arrF_far_jets hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
