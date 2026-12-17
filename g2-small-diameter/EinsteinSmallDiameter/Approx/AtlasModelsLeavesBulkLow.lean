import EinsteinSmallDiameter.Approx.AtlasModelsLeavesDefs
import EinsteinSmallDiameter.Approx.AtlasModelsBulkLowAssembly

/-!
# Models lemma M3: the lower bulk

Region `RegBulkLow`: `L_T/32 < ρ(x) ≤ √(L_T L_b)`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M3 (types (iii)/(iv) of the blow-up models lemma, region `RegBulkLow`).** Tail form as `models_core`, every `chartY`.
Plan, `b = ρ(x)/L_T ∈ (1/32, (L_b/L_T)^{1/2}]`:
* `b ≤ 1/t`: GOOD uncapped type (iii): `L` = all planes (affine approximations) meeting `B(0, R + 3)`, `V` = circle
  direction, `N₀ ≲ 1 + b ≤ Nc t`; (A7) with `Cu t ≈ C/t` (inside the array configuration: orthogonal direction; beyond the
  truncation radius `R + 3`: `‖p‖ ≤ R + T + 3 ≤ (C/t)(T + 1)` because the bounded-distance part has `T ≲ L_b/ρ(x)` and
  `R ≤ RX ≤ c·L_b/L_T`); the cap is invisible because `r ≤ L_b` on the rescaled ball of radius `R + 3 ≤ c√(L_b/L_T)`
  (growth condition on `RX`);
* `b > 1/t`: COARSE type (iv): fibre directions collapsed into `V` (deck translations of the fibre lattice, mesh
  `L_T/ρ(x) = 1/b < t`), `L` = base projections of the one or two partner arrays (two-planes × `ℝ³`), error
  `≲ 1/b + t^{3/8} ≤ η t`, `N₀ ≤ 2`, fixed `Cucoarse`.
Charts `mdlPsi`; (B3′)/(B4′) deck transformations as in the blow-up models lemma (lattice elements
`a_i` with `a_i/s → b`, whole-element control, circle correction); (A8) as in `models_core`. -/
theorem models_bulkLow (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegBulkLow hI Sf) := by
  exact models_bulkLow' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
