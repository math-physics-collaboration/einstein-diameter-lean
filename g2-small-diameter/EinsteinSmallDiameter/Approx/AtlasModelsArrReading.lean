import EinsteinSmallDiameter.Approx.AtlasModelsArrCtx
import EinsteinSmallDiameter.Approx.AtlasModelsArrReadingAux6

/-!
# Array-model clause lemmas: readings of `φ_app`

Notation (`AtlasModelsArrCtx.lean`): `x = Sf.bulkMapD hI k p₀`, `s = hiS hI Sf k p₀ = ρ(x)`, frame `fr`
(`ArrFrameAt`), model `arrM hI Sf k p₀ fr` (own + partner array), charts `arrP … m Rm` (`arrPsi`), size `Rm` (COARSE
`min R (S t)` in M2, GOOD `R` in M3), hypotheses `ArrHyp` (frame, `2 ≤ Rm ≤ hiRX`, margin `50 R₁g_s Rm ≤ s`, far arrays
`8(Rm+2)s ≤ L_b`), error `E ≥ Ca · arrErr = Ca (hiErr + g_s Rm/s)`. Tail form: `N₁` and `Ca` before the family.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- Error `Ca · arrErr3 = Ca (hiErr + g_s Rm³/s)` (not `arrErr`, which is false here);
proved as `arr_reading'` (`AtlasModelsArrReadingAux6`, from `arrR_phiAdd_jets`, `arrR_far_jets`,
`arrN_local`, `arrG_*`).
**A2 ((B1′) reading).** `‖s⁻³Ψ_v^*φ_app − φ₀‖_{C^{1,α}(B(v, rad v))} ≤ E`. Plan: chart points have `r ≥ 0.08 s/Rm`. Where `r ≥ 2r_c` (`φ_app = φ_add`): as `hiV_reading` (exp-coordinate readings `abx_e_reading_holder`, `AtlasBulkThetaAux*`, `cvr_*_gen`; errors `m̃ s Rm², g_s Rm/s, ε log`). Where `r < 2r_c` (possible: `s ≤ L_T/32` in M2, `s ≍ L_T` in M3): `φ_app = φ_C` (`core_eq`), compared with `φ_prod` by `close3` on core-end charts at the LOCAL scale `ρ ≥ 0.08 s/Rm` (positive, metric `≥ A⁻¹`; anisotropic transfer costs `(s/ρ)² ≤ C Rm²`), and `φ_prod` in unwrapped Gibbons–Hawking coordinates is the flat model up to `O(g_s/r) = O(g_s Rm/s)` with derivatives (Taub–NUT potential `1 + 2g_s/r`, (Y4)). The `C^{1,α}` seminorm on a ball of radius `≤ 1` from `C²` bounds. -/
theorem arr_reading (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ (N₁ : ℕ) (Ca : ℝ), ∀ Sf : SolFamily Is, TailHyp C K Kt Cp N₁ Sf →
      ∀ k (p₀ : BulkCover (Is (k + Sf.N₀)).D) (fr : ArrFrame) (Rm : ℝ), ArrHyp hI Sf k p₀ fr Rm →
      ∀ E : ℝ, Ca * arrErr3 hI Sf k p₀ Rm ≤ E →
        ∀ v ∈ (arrM hI Sf k p₀ fr).Adm Rm, holderENormOn 1 α₀ (ball v ((arrM hI Sf k p₀ fr).rad v))
          (fun p ↦ ((Sf.datum hI k).ρ (Sf.bulkMapD hI k p₀))⁻¹ ^ 3 • chartReading ((arrP hI Sf k p₀ fr (arrM hI Sf k p₀ fr) Rm) v) (Sf.datum hI k).φ p - stdPhi) ≤ ENNReal.ofReal E := by
  exact arr_reading' hI hF Yc hY C K Kt Cp


end Approx
end EinsteinSmallDiameter
