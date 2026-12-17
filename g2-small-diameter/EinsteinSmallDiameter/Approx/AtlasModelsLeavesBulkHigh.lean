import EinsteinSmallDiameter.Approx.AtlasModelsLeavesDefs
import EinsteinSmallDiameter.Approx.AtlasModelsBulkHighAssembly

/-!
# Models lemma M4: the upper bulk

Region `RegBulkHigh`: `ρ(x) > √(L_T L_b)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M4 (types (iv)/(v) of the blow-up models lemma, region `RegBulkHigh`).** Tail form
as `models_core`, every `chartY`. Plan, `c = ρ(x)/L_b ∈ (√(L_T/L_b), 1]`:
* capped GOOD type (v) when `c ≥ cV(t)` or when the periodic structure is visible inside the size `R`
  (`c·R ≥ C₀`): `L` = the periodic family of base two-planes × `ℝ³` (rescaled by `s`), `cap = L_b/s = 1/c`,
  allowed maps = `(A, b)` with `A ∈ signFg` (the deck group's linear parts are EXACTLY these)
  and the rescaled translations of `Γ_∞` composed with `V`; (A6) `‖b‖ ≤ Dc t` (fundamental domain of `Λ_B/s`, diameter
  `≲ 1/c`); `Dc t` is chosen AFTER `R` (it may be the maximum of `R k / C₀` over the finitely many `k` with
  `R k L_T/L_b ≥ C₀ t`); (K): kernel forms read `kbStd` (`KernelSpec`: `κ_a = k_a` off the cores), covering of
  `{ρ ≥ σL_b}` with `‖v‖ ≤ Kσ·d₀` (`Kσ = C + 2/σ`);
* otherwise COARSE type (iv): cap invisible inside `min(R, S t)`, error `≲ c·(S t + 3) + L_T/ρ(x) ≤ η t`.
Charts `mdlPsi`; deck transformations as in `models_bulkLow`; (A8) as in `models_core`. -/
theorem models_bulkHigh (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegBulkHigh hI Sf) := by
  exact models_bulkHigh' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
