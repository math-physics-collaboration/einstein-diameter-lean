import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighCtx
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighGoodAux2

/-!
# M4 clause lemmas: parameter bounds `FlatGood`

Finite geometry of the base planes.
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

/-- **M4-V11 (`FlatGood`, capped model).** In the capped regime `hiC1 t ≤ s/L_b`: `N₀ = 16`; the cap
`L_b/s ≤ 1/hiC1 t ≤ hiDc t`; `dist(p, L) ≤ √2 L_b/s` (nearest `σ`-plane); (A6) every `A ∈ signFg` is `signIso (sgnV k)` for some
`k`, realised with `‖b‖ ≤ 4 L_b/s` by choosing `γ` (parity constraints cost a factor 2; `≤ 2.81`).
Pure model geometry (no tail needed; the hypotheses are kept for uniformity). -/
theorem hiV_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiC1 t ≤ hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P →
        FlatGood typeVGroupStd 16 (hiDc t) 0 (hiMV hI Sf k p₀) := by
  refine ⟨0, fun Sf _ k p₀ _ t ht hc => ?_⟩
  exact GoodAux.mdlV_good _ _ _ (hi_scale hI Sf k p₀) t ht.1 hc

/-- **M4-IV11 (`FlatGood`, coarse model).** `N₀ = 16`; uncapped; (A7) with `Cucoarse = 6`: in the regime
`1/c > 4 hiW t` the cluster is one plane or two meeting planes (disjoint planes are `≥ L_b/s` apart), with
coordinate directions; along `λ u`, `u = (1,1,1,1)/2` in the base coordinates (`|proj_{N_P} u| = 1/√2` for every plane), the set of
`λ` with `dist(λu, P) < T` is an interval of length `≤ 2√2 T`, so some `λ ≤ 6T` is good. -/
theorem hiIV_good (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D), RegBulkHigh hI Sf k 1 (Sf.bulkMapD hI k p₀) →
      ∀ t ∈ Set.Ioc (0 : ℝ) 1, hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < hiC1 t →
      ∀ hne : (hiCl hI Sf k p₀ t).Nonempty, FlatGood typeVGroupStd 16 0 6 (hiMIV hI Sf k p₀ t hne) := by
  refine ⟨0, fun Sf _ k p₀ _ t ht hc hne => ?_⟩
  have hW := GoodAux.hiW_ge t ht.1
  have hLb : 0 < Scales.Lb (Is (k + Sf.N₀)).P := by
    unfold Scales.Lb; exact Real.sqrt_pos.2 (mul_pos (Is (k + Sf.N₀)).P.L2_pos (Is (k + Sf.N₀)).P.L3_pos)
  have h2W : 2 * hiW t < Scales.Lb (Is (k + Sf.N₀)).P / hiS hI Sf k p₀ := by
    have hs := (hi_scale hI Sf k p₀).pos
    have : hiS hI Sf k p₀ / Scales.Lb (Is (k + Sf.N₀)).P < 1 / (4 * hiW t + 1) := hc
    rw [div_lt_div_iff₀ hLb (by linarith)] at this
    rw [lt_div_iff₀ hs]
    nlinarith
  refine ⟨le_refl _, fun d hd => absurd hd (by simp [hiMIV, mdlIV]), fun _ T hT => ?_⟩
  exact GoodAux.mdlIV_A7 _ _ _ _ (hi_scale hI Sf k p₀) hne h2W T hT


end Approx
end EinsteinSmallDiameter
