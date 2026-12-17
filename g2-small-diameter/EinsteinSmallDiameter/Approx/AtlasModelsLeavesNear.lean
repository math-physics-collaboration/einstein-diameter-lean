import EinsteinSmallDiameter.Approx.AtlasModelsLeavesDefs
import EinsteinSmallDiameter.Approx.AtlasModelsNearAssembly

/-!
# Models lemma M2: near-plane points with `κ < t`

Region `RegNear`: `ρ(x) ≤ L_T/32` and `κ = g_s/ρ(x) < t`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- **M2 (types (ii)/(iii) of the blow-up models lemma as COARSE models, region `RegNear`).** Tail form as `models_core`; the
conclusion holds for every `chartY` (no core model is used).
Plan: coarse uncapped flat model, size `min(R, S t)`, `S t = t^{-1/4}`, error `ε + η t`: `L` = the rescaled
nearest plane `P₀` and the planes of the partner array within distance `S t + 3` (affine approximations of `{X_P = 0}` in
exponential coordinates around the nearest plane point `o`), `V` = the circle direction, `cap = none`. Charts
`mdlPsi` (`bulkMap ∘ bulkChartUp(c_v, s) ∘ sqBall(rad v)(· − v)`, one radial gauge per ball). Error: the
Atiyah–Hitchin deviation at rescaled distance `≥ 1/min(R, S t)` from `L` is `≲ (κ·min(R, S t))^{1/2} ≤ (t·t^{-1/4})^{1/2}`
`= t^{3/8}` (since `κ < t`), so `η t ≈ C t^{3/8}`; `N₀ ≤ 2` (`ρ ≤ L_T/32`: same-array planes `≥ 32` apart); (A7) with a
fixed `Cucoarse`: move orthogonally to the array direction and the spacing; cap invisible because the
periodic bulk is at rescaled distance `≳ L_b/L_T ≥ RX + 3` (growth condition on `RX`). (A4)/(B3′)/(B4′): transitions
`(v⁰ + s⁻¹f(v), v)` with `D(s⁻¹f) → 0` and the circle mesh `2πg_s/s = 2πκ ≤ 2πt` — hence part of `η t`, not of `ε`.
(A8) as in `models_core`. -/
theorem models_near (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) (Yc : CoreY)
    (hY : ∀ N, (Is N).AH = Yc.ah) (C : ℝ) (K Kt : ℝ → ℝ) (Cp : ℝ) :
    ∃ N₁ : ℕ, ∀ Sf : SolFamily Is, Sf.C = C → Sf.K = K → (∀ k, TubeBounds4 (Sf.S k) Kt Cp) → N₁ ≤ Sf.N₀ →
      ∀ κ : ∀ k, Fin 7 → TauCeti.RoughForm 𝓘(ℝ, E7) (Sf.datum hI k).M ℝ 3, KernelSpec hI Sf κ →
      ∀ chartY : Yc.ah.Y → E4 → Yc.ah.Y, RegionModels hI Sf Yc.ah κ chartY (RegNear hI Sf) := by
  exact models_near' hI hF Yc hY C K Kt Cp

end Approx
end EinsteinSmallDiameter
