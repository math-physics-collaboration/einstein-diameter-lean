import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCoverAux2

/-!
# M4 clause lemmas: the covering clause (K)(b)

Fundamental domains of `Γ`, circle bundle fibres (`rotB`).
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

/-- **M4-V8 ((K)(b) covering, capped model).** With `K σ = Ck + 2/σ`: for the cap
`d = max 1 (L_b/s) = L_b/s`, `σ ∈ (0,1]`, `K σ · d ≤ R`, every `z` with `ρ(z) ≥ σ L_b` is `Ψ_v v` for some admissible `v` with
`‖v‖ ≤ K σ · d`. Plan: lift `z` and move it by `Γ` into a fundamental domain around `π(p₀)` (base diameter `≤ C L_b`, fibre
`≤ C L_T`): its `H`-point is `π(p₀)·exp(s v_H)` with `‖v_H‖ ≤ Ck L_b/s`; `v⁰ = θ g_s/s` with the circle angle `θ ∈ [0, 2π)`
between `bulkLift` and the lift of `z` (so `c_v` IS that lift and `Ψ_v v = z`); admissibility: `dist(v, L) ≥ (σL_b − L_T)/s ≥ σ/2
≥ 1/R` because the premise forces `2/σ ≤ R ≤ hiRX`, hence `σ ≥ 2(L_T/L_b)^{1/16} ≥ 2L_T/L_b`. -/
theorem hiV_cover (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ck : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ R, modelRlo Yc.ah ≤ R → R ≤ hiRX Sf k →
        ∀ d ∈ (hiMV hI Sf k p₀).cap, ∀ σ ∈ Set.Ioc (0 : ℝ) 1, (Ck + 2 / σ) * d ≤ R → ∀ z : (Sf.datum hI k).M,
          σ * (Sf.datum hI k).Lb ≤ (Sf.datum hI k).ρ z →
          ∃ v ∈ (hiMV hI Sf k p₀).Adm R, ‖v‖ ≤ (Ck + 2 / σ) * d ∧ z ∈ (hiPsi hI Sf k p₀ (hiMV hI Sf k p₀) R) v '' ball v ((hiMV hI Sf k p₀).rad v / 2) := by
  refine ⟨0, 2 * Real.pi + 61000, fun Sf _ k p₀ _ R hR hRX d hd σ hσ hK z hz => ?_⟩
  exact CoverAux.core hI Yc Sf k p₀ R hR hRX d hd σ hσ hK z hz


end Approx
end EinsteinSmallDiameter
