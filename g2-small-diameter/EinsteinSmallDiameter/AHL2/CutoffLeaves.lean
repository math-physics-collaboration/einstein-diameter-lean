import EinsteinSmallDiameter.AHL2.GeomLeaves
import EinsteinSmallDiameter.AHL2.CutoffCU14Aux1
import EinsteinSmallDiameter.AHL2.CutoffLeavesCU2Aux1

/-!
# Lemmas CU: the cut-off functions `χ_R = ψ(r/R)`

`cutoff G R y = smoothTransition (2 − r(y)/R)` (`AHL2/Defs.lean`); for `R ≥ 4` it is `1` on `{r ≤ R}`, `0` on
`{r ≥ 2R}`, smooth (on `{r < R}` it is locally constant; on `{r > π}` the function `r` is smooth, lemma GE4),
compactly supported (`r` is proper), nondecreasing in `R`, and `|grad χ_R²| ≤ (C/R) χ_R` with support in
the annulus `{R ≤ r ≤ 2R}` (lemma GE8).
-/

open scoped ContDiff Manifold
open Bundle

namespace EinsteinSmallDiameter.AHL2.CutoffLeaves

open EinsteinSmallDiameter.AHL2 EinsteinSmallDiameter.AHClassical EinsteinSmallDiameter.Construction

local notation "𝓘₄" => 𝓘(ℝ, E4)

variable (G : AtiyahHitchinGeometry)

/-- **Lemma CU1.** For `R ≥ 4`, `χ_R` is smooth. Route: cover `Y` by the open sets `{r < R}` (where
`2 − r/R > 1`, so `χ_R = 1` near each point: `Real.smoothTransition.one_of_one_le`, `r_continuous`) and
`{r > π}` (where `r` is smooth, `GeomLeaves.r_smooth`, and `Real.smoothTransition.contDiff`); use
`contMDiff_iff_contMDiffAt` and `ContMDiffAt.congr_of_eventuallyEq`. Test: `R > π` is needed (else `r` is
not known to be smooth where `χ_R` varies); here `R ≥ 4 > π`. -/
theorem cutoff_smooth {R : ℝ} (hR : 4 ≤ R) : ContMDiff 𝓘₄ 𝓘(ℝ, ℝ) ∞ (cutoff G R) := by
  exact CutoffCU14Aux1.cutoff_smooth' G (fun y hy ↦ (GeomLeaves.r_smooth G hy).1) hR

/-- **Lemma CU2.** Values and support of `χ_R` (`R ≥ 4`): `0 ≤ χ_R ≤ 1`, `χ_R = 1` on `{r ≤ R}`,
`χ_R = 0` on `{r ≥ 2R}`, and `χ_R` has compact support (`tsupport ⊆ {r ≤ 2R}`, compact because `r` is
proper: `r_tendsto`, `Filter.tendsto_cocompact`-style argument or `isCompact_of_isClosed_isBounded`-free:
`{r ≤ 2R}` is closed and its complement is a neighbourhood of `cocompact`). Route: `Real.smoothTransition`
API (`nonneg`, `le_one`, `one_of_one_le`, `zero_of_nonpos`). Test: direct. -/
theorem cutoff_props {R : ℝ} (hR : 4 ≤ R) :
    (∀ y, 0 ≤ cutoff G R y ∧ cutoff G R y ≤ 1) ∧ (∀ y, G.r y ≤ R → cutoff G R y = 1) ∧
      (∀ y, 2 * R ≤ G.r y → cutoff G R y = 0) ∧ HasCompactSupport (cutoff G R) := by
  exact CutoffLeavesCU2Aux1.cutoff_props' G hR

/-- **Lemma CU3.** `χ_R` is nondecreasing in `R`: `R ≤ R'` gives `χ_R ≤ χ_{R'}` (`r ≥ 0`, so
`2 − r/R ≤ 2 − r/R'`; `Real.smoothTransition.monotone`). -/
theorem cutoff_mono {R R' : ℝ} (hR : 4 ≤ R) (hRR' : R ≤ R') (y : G.Y) :
    cutoff G R y ≤ cutoff G R' y := by
  exact CutoffLeavesCU2Aux1.cutoff_mono' G hR hRR' y

/-- **Lemma CU4 (the gradient of `χ_R²`).** There is `C` with, for all `R ≥ 4` and `y`:
`|grad(χ_R²)(y)| ≤ (C/R) χ_R(y)`, and `grad(χ_R²)(y) ≠ 0` only if `R ≤ r(y) ≤ 2R`.
Route: `d(χ_R²) = 2χ_R ψ'(r/R) dr/R` near points of `{r > π}` (chain rule, GE4), `= 0` near points of
`{r < R}` and of `{r > 2R}` (locally constant); `|ψ'| ≤ C'` (`smoothTransition` has bounded derivative:
continuous, derivative supported in `[0, 1]`, `HasCompactSupport.exists_bound_of_continuous`-style); `|dr| ≤ C''`
on `{r ≥ 4}` (`GeomLeaves.norm_mfderiv_r_le`); `|grad f| = |df|` (`TauCeti.Manifold.inner_mgradient`,
`inner_self`). -/
theorem cutoff_grad : ∃ C : ℝ, ∀ R : ℝ, 4 ≤ R → ∀ y : G.Y,
    ‖TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y‖ ≤ C / R * cutoff G R y ∧
      (TauCeti.Manifold.mgradient 𝓘₄ (fun x ↦ cutoff G R x ^ 2) y ≠ 0 → R ≤ G.r y ∧ G.r y ≤ 2 * R) := by
  exact CutoffCU14Aux1.cutoff_grad' G (fun y hy ↦ (GeomLeaves.r_smooth G hy).1) (GeomLeaves.norm_mfderiv_r_le G)

end EinsteinSmallDiameter.AHL2.CutoffLeaves
