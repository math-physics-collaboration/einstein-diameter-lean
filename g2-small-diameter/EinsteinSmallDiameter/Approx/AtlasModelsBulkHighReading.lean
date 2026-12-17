import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighReadingAuxC8

/-!
# M4 clause lemmas: readings of `φ_app` and of the kernel forms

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

/-- **M4-V2 ((B1′) readings, capped model).** `‖s⁻³Ψ_v^*φ_app − φ₀‖_{C^{1,α}(B(v, rad v))} ≤ ε`.
Plan ((B1) of the blow-up models lemma): on the chart ball the true radius is `≥ 0.29 s/R ≫ 2r_c`, so `φ_app = φ_add`
(`ApproxSolution.bulk_eq`); in the radial gauge around `c_v`, `s⁻¹Ψ^*eᵃ = dvᵃ + O(m̃ s)` (exponential coordinates,
`abx_e_reading_holder`; `m̃ s ≤ m̃ L_b = L_T/(2L_b)`), `s⁻¹Ψ^*θ = dv⁰ + O(m̃ s + g_s R²/s + ε)` (curvature of the planes at
distance `≥ s/(2R)`, `bt_beta_bound`, `AtlasBulkThetaAux*`), `|c_F − 1| ≤ C(g_s R/s + ε log(1/ε))` with derivatives; all
`≤ C (L_T/L_b)^{1/4} = C·hiErr` for `R ≤ hiRX = (L_b/L_T)^{1/16}` (`ε_N = g_s/L_T ≍ (L_T/L_b)²`). The `C^{1,α}` seminorm on a
ball of radius `≤ 1` is bounded by the `C²` bounds. -/
theorem hiV_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cr * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, holderENormOn 1 α₀ (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  exact hiC_hiV_reading hI hF Yc hY C K Kt Cp

/-- **M4-IV2 ((B1′) readings, coarse model).** As M4-V2 (the chart balls are in the window; the error
bound does not see the model's deleted set except through `dist(v, L) ≥ 1/R`). -/
theorem hiIV_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Cr : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Cr * hiErr Sf k ≤ ε →
        ∀ v ∈ (hiMIV hI Sf k p₀ t hne).Adm (min R (modelS t)), holderENormOn 1 α₀ (ball v ((hiMIV hI Sf k p₀ t hne).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMIV hI Sf k p₀ t hne) (min R (modelS t))) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal ε := by
  exact hiC_hiIV_reading hI hF Yc hY C K Kt Cp

/-- **M4-V7 ((K)(a), capped model).** `‖s⁻³Ψ_v^*κ_a − kbStd a‖_{C¹(B(v, rad v))} ≤ ε`.
Plan: `KernelSpec`: `bulkMap^*κ_a = (1 − χ(rmin/2R)) k_a` and `χ(rmin/2R) = 0` on the chart balls (`rmin ≥ 0.29 s/R ≥ 4R`);
`k_a` (`kForm`) is `θ̃ ∧ eⁱ ∧ eʲ` or `eⁱ ∧ eʲ ∧ eᵏ`, read as in M4-V2: `s⁻³Ψ^*k_a = dv^{…} + O(hiErr)` = `kbStd a` up to `C·hiErr`
(index match of `kForm` and `kbStd`: `AtlasModelsSplit.kbStd` docstring). -/
theorem hiV_kernel (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
      ∀ ε : ℝ, Ck * hiErr Sf k ≤ ε →
        ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
        ∀ v ∈ (hiMV hI Sf k p₀).Adm R, ∀ a, holderENormOn 1 0 (ball v ((hiMV hI Sf k p₀).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v) (κ k a) p - kbStd a) ≤ ENNReal.ofReal ε := by
  exact hiC_hiV_kernel hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
