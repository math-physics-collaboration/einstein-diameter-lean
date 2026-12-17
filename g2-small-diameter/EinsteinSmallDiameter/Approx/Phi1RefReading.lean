import EinsteinSmallDiameter.Approx.Phi1RefReadingCpt
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd13
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd23
import EinsteinSmallDiameter.Approx.Phi1RefReadingEnd29

/-!
# Phi1RefReading: `phi1_refReading` (piece (C) for `phi1_pointRef`)

* definitions and algebra (extensions `LamX`, `YFX`, `WcX`, `phiProdX`, `phi1X`, `refReading_iff`, `pr2_reading_YFX`, `ShellPt`):
  `Phi1RefReadingBase.lean`;
* the two compact sub-lemmas `phiProdX_refPhi_cpt`, `phi1X_refOm_cpt`: `Phi1RefReadingCpt.lean`;
* two sub-lemmas `phiProdX_refPhi_end`, `phi1X_refOm_end` and the assembly `phiProdX_refPhi`, `phi1X_refOm`,
  `phi1_refReading_main` (from the four): same statement as `phi1_refReading` of `PointRefLeaves.lean`.
-/

open scoped ContDiff Manifold ENNReal NNReal
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil AHEndModel

open Models

local notation "𝓘₇" => 𝓘(ℝ, E7)
local notation "𝓘₄" => 𝓘(ℝ, E4)

section Statements

/-- **(C-φ_prod, END; for the unwrapped chart `endChartU`).** Reading of `φ_prod` in the end chart: `C³`-bounded, positive, metric `≥ A₀⁻¹`,
`A₀` universal. (The statement for the affine chart `endChart` is FALSE: the metric lower bound fails in the circle
direction, `1/(V|z₀|⁴)`.)
Plan: `endChartU = rawChart n₀ (chartT n₀ s) (endMap ∘ ghF)`; reading of `λⁱ` is `s(dvⁱ + O(s/L₂))` (left invariance,
as before); by `pr2_reading_YFX` the reading of `g_s²Wᵢ` is `g_s²·(pullW Wᵢ endMap)(ghF w)(D ghF w ·, D ghF w ·)` with
`D ghF = κ·(∂_x ghZ, ∂_ψ ghZ)`, `κ = s/(8g_s)`; `triple_close`/`metric_close` replace `W`, `g` by `W^TN`, `g_TN` up to
`C_k e^{−c|z|²}` (`|D^k ghZ| ≤ C|x|^{1/2−k}`, so the error is `≤ C e^{−c|x|}poly(|x|)`, tiny); in `(x, ψ)` the Taub–NUT data are
explicit: `θ = dψ + α(x)`, `|D^kα| ≤ C_k|x|^{−1−k}` away from the Dirac string (`GHPt`: `|x| ± x³ ≥ 3|x₀|/4`), `V = 1 − 2/|x|`,
so `s⁻²g_s²κ²·g_TN = (1/64)(V|dx|² + V⁻¹(dw⁰ + α·dx)²)` with `κ/|x| ≤ 1/7`: eigenvalues in `[c, C]` and `C³` bounds uniform.
Positivity: the scaled reading is a `C⁰`-small perturbation of a constant-coefficient positive form (`λ`-part `≈ dv¹²³`). -/
theorem phiProdX_refPhi_end {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt (Is N).P (Is N).AH north x₀ s (2 * Scales.rc (Is N).P) →
      RefPhi (phiProdX (Is N).P (Is N).AH) (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s) s A₀ :=
  phiProdX_refPhi_end_proof hI hY

/-- **(C-φ₁, END; for `endChartU`).** Reading of `m̃φ₁` in the unwrapped end chart:
`C³`-bounded by `Cε`. Plan: `φ₁ = −2λ³¹∧g_s²μ₂ − 2λ¹²∧g_s²μ₃ + g_s⁴Ψ`; in `z` the components of `μᵢ` (weight 3) and `Ψ = psiY`
(weight 5) are `SymB` (`Phi1Bounds.symB_muForm`, `symB_psi`); compose with `ghF` (a chain-rule lemma:
`|D^k_w ghF| ≤ C κ^k |x₀|^{1/2−k}`, i.e. `x ↦ hopf x` has weight `1/2` and the dilation `κ ≤ |x₀|/8`); the reading of a
`ρ^w`-weighted `k`-form component is then `≤ C s^{−k} g_s^{2k'} κ^k |x₀|^{(w−k)/2}` — for `μ` (`k = 1`, two `λ`'s):
`s⁻³·s²·g_s²κ|x₀| = g_s|x₀|/8`; for `Ψ` (`k = 3`): `s⁻³g_s⁴κ³|x₀| = g_s|x₀|/512` (weight 5 is `|x|^{5/2}`, and
`|D ghZ|³ ≍ |x|^{−3/2}`): `≲ g_s r_Y = r ≤ 2r_c`, and `m̃r ≤ 2m̃r_c = (π/20)ε`. -/
theorem phi1X_refOm_end {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (n₀ : E3) (north : Bool) (x₀ : E3) (ψ₀ s : ℝ),
      GHPt (Is N).P (Is N).AH north x₀ s (2 * Scales.rc (Is N).P) →
      RefOm (Scales.mt (Is N).P • phi1X (Is N).P (Is N).AH) (endChartU (Is N).P (Is N).AH n₀ north x₀ ψ₀ s) s
        (C * Scales.ε (Is N).P) 3 :=
  phi1X_refOm_end_proof hI hY

theorem phiProdX_refPhi {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ A₀ : ℝ, 0 < A₀ ∧ ∀ (N : ℕ) (q : E3 × (Is N).AH.Y) (s : ℝ), ShellPt (Is N) q s →
      RefPhi (phiProdX (Is N).P (Is N).AH) (refChart' (Is N).P (Is N).AH q s) s A₀ := by
  obtain ⟨A1, h1, he⟩ := phiProdX_refPhi_end hI hY
  obtain ⟨A2, h2, hc⟩ := phiProdX_refPhi_cpt hI hY
  refine ⟨max A1 A2, lt_max_of_lt_left h1, fun N q s hs ↦ ?_⟩
  by_cases h : 2 * (Is N).AH.R₁ < (Is N).AH.r q.2
  · obtain ⟨nb, x₀, ψ₀, hz, hG, -, -⟩ := refChart'_endU (Is N).P (Is N).AH q hs.1 h hs.2.2 hs.2.1
    rw [hz]
    exact (he N q.1 nb x₀ ψ₀ s hG).mono h1 (le_max_left _ _)
  · exact (hc N q s hs h).mono h2 (le_max_right _ _)

theorem phi1X_refOm {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (q : E3 × (Is N).AH.Y) (s : ℝ), ShellPt (Is N) q s →
      RefOm (Scales.mt (Is N).P • phi1X (Is N).P (Is N).AH) (refChart' (Is N).P (Is N).AH q s) s
        (C * Scales.ε (Is N).P) 3 := by
  obtain ⟨C1, h1, he⟩ := phi1X_refOm_end hI hY
  obtain ⟨C2, h2, hc⟩ := phi1X_refOm_cpt hI hY
  have hε : ∀ N, 0 ≤ Scales.ε (Is N).P := fun N ↦ div_nonneg (Is N).P.gs_pos.le (Is N).P.LT_pos.le
  refine ⟨max C1 C2, h1.trans (le_max_left _ _), fun N q s hs ↦ ?_⟩
  by_cases h : 2 * (Is N).AH.R₁ < (Is N).AH.r q.2
  · obtain ⟨nb, x₀, ψ₀, hz, hG, -, -⟩ := refChart'_endU (Is N).P (Is N).AH q hs.1 h hs.2.2 hs.2.1
    rw [hz]
    exact (he N q.1 nb x₀ ψ₀ s hG).mono (mul_le_mul_of_nonneg_right (le_max_left _ _) (hε N))
  · exact (hc N q s hs h).mono (mul_le_mul_of_nonneg_right (le_max_right _ _) (hε N))

/-- **`phi1_refReading`** (the statement of the lemma of `PointRefLeaves.lean`), from the four sub-lemmas
`phiProdX_refPhi_{end,cpt}`, `phi1X_refOm_{end,cpt}`. -/
theorem phi1_refReading_main {Is : ℕ → ConstructionInput} (hI : FamilyScales Is)
    (hY : ∀ N, (Is N).AH = (Is 0).AH) :
    ∃ (C A₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ,
      ∃ (φh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3) (omh : TauCeti.RoughForm 𝓘₇ (E3 × (Is N).AH.Y) ℝ 3),
        (∀ q : CoreCover (Is N).P (Is N).AH, φh q.1 = phiProd (Is N).P (Is N).AH q) ∧
        (∀ q : CoreCover (Is N).P (Is N).AH, omh q.1 =
          (Scales.mt (Is N).P • atPoint (phi1 (Is N).AH (Is N).P) q : Alt 3)) ∧
        ∀ (q : CoreCover (Is N).P (Is N).AH) (s : ℝ), 0 < s →
          (Is N).P.gs * (Is N).AH.r q.1.2 ≤ 2 * Scales.rc (Is N).P →
          s ≤ max (Is N).P.gs ((Is N).P.gs * (Is N).AH.r q.1.2) →
          RefReading φh omh (refChart' (Is N).P (Is N).AH q.1 s) s A₀ (C * Scales.ε (Is N).P) 3 := by
  obtain ⟨A₀, hA, hφ⟩ := phiProdX_refPhi hI hY
  obtain ⟨C, hC, hω⟩ := phi1X_refOm hI hY
  refine ⟨C, A₀, hC, fun N ↦ ⟨phiProdX (Is N).P (Is N).AH, Scales.mt (Is N).P • phi1X (Is N).P (Is N).AH,
    fun q ↦ (phiProd_eq_X _ _ q).symm, fun q ↦ ?_, fun q s hs h1 h2 ↦ ?_⟩⟩
  · show Scales.mt (Is N).P • phi1X (Is N).P (Is N).AH q.1 = _
    rw [phi1_eq_X]
    rfl
  · exact (refReading_iff _ _ _ _ _ _ _).2 ⟨hφ N q.1 s ⟨hs, h1, h2⟩, hω N q.1 s ⟨hs, h1, h2⟩⟩

end Statements

end Approx
end EinsteinSmallDiameter
