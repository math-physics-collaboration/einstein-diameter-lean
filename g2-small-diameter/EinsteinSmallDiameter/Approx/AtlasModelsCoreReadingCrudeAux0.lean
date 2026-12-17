import EinsteinSmallDiameter.Approx.AtlasModelsCoreCtx
import EinsteinSmallDiameter.Approx.AtlasModelsCoreReadingAux2

/-!
# AtlasModelsCoreReadingCrudeAux0: definitions of the crude factorisation

* `coPhiHatC` — the crude chart on the core cover;
* `crTheta AH = 1/(8(R₁ + 2))` — the ratio `s_e/ρ` of the end charts through which the crude chart factors;
* `CrEndPt I north x₀ s_e` — centres of those end charts: radius `|x₀| ≥ R₁ + 1` (LOWER than the atlas' `5R/4`, because
  crude images reach `r_Y = λ hHat ≥ λ(R₁ + 1)` with `λ = 1/(κR)` only `> 1`), scale `s_e ≤ θ g_s|x₀|`, inside the core
  cover (`2 g_s|x₀| < r₁`), `g_s|x₀| ≤ r_c`, Dirac margin;
* `crEnd I d n₀ north x₀ ψ₀ s_e` — the squashed unwrapped end chart `v ↦ toCoreCover (endChartU … (sqBall 1 v))`
  (globally smooth, equal to `endChartU` on the closed unit ball).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Models

variable {Is : ℕ → ConstructionInput}

/-- The crude chart on the core cover: `Φ̂ p = (n_x · nScale(s(t₀ + tProj p)), yCollapse z_x (1/(κR)) (chartY y (wProj p)))`
(junk outside the cover, never reached: `g_s r_Y ≤ g_s(R+2)/(κR) ≤ 1.1 s < r₁`). -/
noncomputable def coPhiHatC (hI : FamilyScales Is) (Sf : SolFamily Is) (Yc : CoreY) (hY : ∀ N, (Is N).AH = Yc.ah)
    (k : ℕ) (F : Fam) (q : CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH) (R : ℝ)
    (chartY : Yc.ah.Y → E4 → Yc.ah.Y) (t₀ : EuclideanSpace ℝ (Fin 3)) (y : Yc.ah.Y) (p : E7) :
    CoreCover (Is (k + Sf.N₀)).P (Is (k + Sf.N₀)).AH :=
  toCoreCover (Is (k + Sf.N₀)) q
    (nMul q.1.1 (nScale (Is (k + Sf.N₀)).P (coS hI Sf k F q) (t₀ + tProj p)),
      ycast (hY (k + Sf.N₀)).symm (yCollapse Yc.ah (coZ Sf Yc hY k q) (1 / (coK hI Sf k F q * R))
        (chartY y (wProj p))))

/-- The ratio `s_e/ρ` of the end charts of the crude factorisation. -/
noncomputable def crTheta (AH : AtiyahHitchinData) : ℝ := 1 / (8 * (AH.R₁ + 2))

/-- Centres and scales of the end charts of the crude factorisation (see the header). -/
def CrEndPt (I : ConstructionInput) (north : Bool) (x₀ : E3) (se : ℝ) : Prop :=
  0 < se ∧ se ≤ crTheta I.AH * (I.P.gs * ‖x₀‖) ∧ I.AH.R₁ + 1 ≤ ‖x₀‖ ∧ 2 * (I.P.gs * ‖x₀‖) < I.P.r1 ∧
    I.P.gs * ‖x₀‖ ≤ Scales.rc I.P ∧ ‖x₀‖ / 2 ≤ ‖x₀‖ + (if north then x₀ 2 else -x₀ 2)

/-- The squashed unwrapped end chart into the core cover. -/
noncomputable def crEnd (I : ConstructionInput) (d : CoreCover I.P I.AH) (n₀ : E3) (north : Bool) (x₀ : E3)
    (ψ₀ se : ℝ) : E7 → CoreCover I.P I.AH :=
  fun v ↦ toCoreCover I d (endChartU I.P I.AH n₀ north x₀ ψ₀ se (sqBall 1 v))

end Approx
end EinsteinSmallDiameter
