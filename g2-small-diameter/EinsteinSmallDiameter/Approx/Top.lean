import EinsteinSmallDiameter.Approx.AtlasParts
import EinsteinSmallDiameter.Approx.DiamParts
import EinsteinSmallDiameter.Approx.TopChain
import EinsteinSmallDiameter.Existence.SolvInstMain

/-!
# The top theorem of L4

From L3's construction inputs and L2's final theorem to `Target`:

* `L2Theorem` — the statement of L2's top theorem `Existence.existence_main_solv` (hypotheses `L2Hyps`
  only, no solvability hypothesis), and `l2Theorem : L2Theorem` (it is `existence_main_solv`).
* `approxFamily` — the `Assembly.ApproxFamily` of the concrete family (from `fam_scales`, `fam_diam`).
* `target_of_inputs` — `Target` from a family `Is` of L3 construction inputs with `FamilyScales Is`,
  `HasPaperCurvature (Is N)` (bundle curvature = the explicit `F`), all sharing the Atiyah–Hitchin factor of a
  `CoreY` package (L2's analytic hypotheses on `Y`). Obtained from the statements of `Verify.lean`,
  `Solution.lean` (`exists_approxSolution`), L2's theorem and `Assembly.target_of_parts`.
 (The chain used is `TopChain.fam_L2Hyps3` and `ShellBounds.exists_solFamilyT`; the family is chosen late enough
  for the bulk tail, `TopChain.exists_solFamilyT_ge` + `exists_bulkTail`.)

The construction of such a family from L3's `PrequantumCert.exists_constructionInput` is in
`Approx/Family.lean`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence

/-- **L2's top theorem, as a proposition**: for every sequence of data satisfying `L2Hyps`, nearly parallel
corrections of size `e i → 0` exist for large index. -/
def L2Theorem : Prop :=
  ∀ (D : ℕ → G2Datum) (α : ℝ≥0) (δ : ℝ), L2Hyps D α δ →
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop, ∃ η, IsNearlyParallelCorrection (D i) (e i) η

/-- `L2Theorem` is L2's `existence_main_solv`. -/
theorem l2Theorem : L2Theorem := fun _ _ _ H ↦ existence_main_solv H

variable {Is : ℕ → ConstructionInput}

/-- **The approximate family** (what L3 + L4 deliver to the final assembly). -/
noncomputable def approxFamily (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N))
    (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah) : Assembly.ApproxFamily where
  D := Sf.datum hI
  τ₀_Lb := (fam_scales hI Sf).τ₀_Lb
  diam := fam_diam_Y hI hF Sf Yc hY

/-- **Top theorem of the project, modulo the lemmas and the named inputs**. -/
theorem target_of_inputs (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) : Target := by
  obtain ⟨C, K, Kt, Cp, hSf⟩ := exists_solFamilyT_ge hI hF (fun N ↦ (hY N).trans (hY 0).symm)
  obtain ⟨N₁, hN₁⟩ := exists_bulkTail hI hF Yc hY C K Kt Cp
  obtain ⟨Sf, hC, hK, hN, hT, hT4⟩ := hSf N₁
  obtain ⟨H⟩ := fam_L2Hyps3 hI hF Yc hY Sf hT (hN₁ Sf hC hK hT4 hN)
  obtain ⟨e, he, hcorr⟩ := l2Theorem _ _ _ H
  exact Assembly.target_of_parts (approxFamily hI hF Sf Yc hY) ⟨e, he, hcorr⟩

end Approx
end EinsteinSmallDiameter
