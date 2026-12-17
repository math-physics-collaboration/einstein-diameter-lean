import EinsteinSmallDiameter.Approx.Phi1RefReadingAux13
import EinsteinSmallDiameter.Approx.Phi1RefReadingBase

/-!
# Phi1RefReadingCpt: the two compact-part reading lemmas of `Phi1RefReading.lean`

`phiProdX_refPhi_cpt` and `phi1X_refOm_cpt` (statements as in `Phi1RefReading.lean`), from the uniform
bounds `Phi1RR2.phiProdX_cpt_main`, `Phi1RR2.phi1X_cpt_main` (`Phi1RefReadingAux13.lean`).
The only input from `FamilyScales` is `g_s ≤ L_T/(16 R₁')` (`R_eq`, `R_lt_LT`), used for the bound `|s L_T/(L₂L₃)| ≲ 1`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

open Models

theorem cpt_gs_le {Is : ℕ → ConstructionInput} (hI : FamilyScales Is) :
    ∃ Eb : ℝ, 0 ≤ Eb ∧ ∀ N, (Is N).P.gs ≤ Eb * (Is N).P.LT := by
  obtain ⟨R₁, hR₁, hR⟩ := hI.R_eq
  refine ⟨1 / (16 * R₁), by positivity, fun N ↦ ?_⟩
  have h1 := (Is N).P.R_lt_LT
  rw [hR N] at h1
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  nlinarith [(Is N).P.gs_pos]

/-- **(C-φ_prod, COMPACT)** Same on `{r_Y ≤ 2R₁}`: finite atlas `CptData`, `φ_prod` reads as a fixed smooth family
(compact parameter set `|κ w| ≤ ρ0/2`), `λⁱ` as before. -/
theorem phiProdX_refPhi_cpt {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (q : E3 × (Is N).AH.Y) (s : ℝ), ShellPt (Is N) q s →
      ¬ 2 * (Is N).AH.R₁ < (Is N).AH.r q.2 →
      RefPhi (phiProdX (Is N).P (Is N).AH) (refChart' (Is N).P (Is N).AH q s) s A₀ := by
  obtain ⟨Eb, hEb, hEbN⟩ := cpt_gs_le hI
  obtain ⟨A₀, hA, hmain⟩ := Phi1RR2.phiProdX_cpt_main (Is 0).AH Eb hEb
  have hgen : ∀ (AH : AtiyahHitchinData), AH = (Is 0).AH → ∀ (P : Params), P.gs ≤ Eb * P.LT →
      ∀ (q : E3 × AH.Y) (s : ℝ), 0 < s → s ≤ max P.gs (P.gs * AH.r q.2) → ¬ 2 * AH.R₁ < AH.r q.2 →
        RefPhi (phiProdX P AH) (refChart' P AH q s) s A₀ := by
    intro AH hAH
    subst hAH
    exact hmain
  exact ⟨A₀, hA, fun N q s hs hq ↦ hgen (Is N).AH (hY N) (Is N).P (hEbN N) q s hs.1 hs.2.2 hq⟩

/-- **(C-φ₁, COMPACT)** `r_Y ≤ 2R₁`: `φ₁` is a fixed smooth form on `Y` (`μ`, `Ψ`), the reading in the finite-atlas chart is
`C³`-bounded by `C(g_s + g_s²)`-type constants times powers of `κ ≍ s/g_s ≲ 1`, and `m̃ g_s ≲ ε`. -/
theorem phi1X_refOm_cpt {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (q : E3 × (Is N).AH.Y) (s : ℝ), ShellPt (Is N) q s →
      ¬ 2 * (Is N).AH.R₁ < (Is N).AH.r q.2 →
      RefOm (Scales.mt (Is N).P • phi1X (Is N).P (Is N).AH) (refChart' (Is N).P (Is N).AH q s) s
        (C * Scales.ε (Is N).P) 3 := by
  obtain ⟨Eb, hEb, hEbN⟩ := cpt_gs_le hI
  obtain ⟨C, hC, hmain⟩ := Phi1RR2.phi1X_cpt_main (Is 0).AH Eb hEb
  have hgen : ∀ (AH : AtiyahHitchinData), AH = (Is 0).AH → ∀ (P : Params), P.gs ≤ Eb * P.LT →
      ∀ (q : E3 × AH.Y) (s : ℝ), 0 < s → s ≤ max P.gs (P.gs * AH.r q.2) → ¬ 2 * AH.R₁ < AH.r q.2 →
        RefOm (Scales.mt P • phi1X P AH) (refChart' P AH q s) s (C * Scales.ε P) 3 := by
    intro AH hAH
    subst hAH
    exact hmain
  exact ⟨C, hC, fun N q s hs hq ↦ hgen (Is N).AH (hY N) (Is N).P (hEbN N) q s hs.1 hs.2.2 hq⟩

end Approx
end EinsteinSmallDiameter
