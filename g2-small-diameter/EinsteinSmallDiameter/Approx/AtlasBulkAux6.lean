import EinsteinSmallDiameter.Approx.AtlasBulkAux5

/-!
# Bulk atlas, auxiliary 6: scaling of the horizontal flow

`hFlow (a • ξ) p = flowOf (hVec ξ) a p` for small `a` (time rescaling of an integral curve), `hFlow 0 p = p`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip

local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem abx_hLift_smul (I : ConstructionInput) (c : ℝ) (w : E6) (p : BulkCover I.D) :
    hLift I (c • w) p = c • hLift I w p := by
  unfold hLift
  have : E7.ofFun (Fin.cons 0 (fun a : Fin 6 => (c • w) a)) =
      c • E7.ofFun (Fin.cons 0 (fun a : Fin 6 => w a)) := by
    ext i
    rw [E7.coord_smul, E7.coord_ofFun, E7.coord_ofFun]
    refine Fin.cases ?_ (fun a => ?_) i
    · simp
    · simp
  rw [this, map_smul]

theorem abx_hVec_smul (I : ConstructionInput) (c : ℝ) (w : E6) :
    hVec I (c • w) = c • hVec I w := by
  funext q
  exact abx_hLift_smul I c w q

/-- Rescaling: for `|a| < ε/2` where `(-ε, ε)` lies in the flow domain of `hVec ξ` through `p`, the time-one flow of
`a • ξ` is the time-`a` flow of `ξ`. -/
theorem abx_hFlow_scale (I : ConstructionInput) (ξ : E6) (p : BulkCover I.D) {ε a : ℝ}
    (hε : ∀ τ, |τ| < ε → (τ, p) ∈ TauCeti.flowDomain (hVec I ξ)) (ha : |a| * 2 < ε) :
    hFlow I (a • ξ) p = TauCeti.flowOf (hVec I ξ) a p := by
  have hv := abx_hVec_smooth1 I ξ
  have hcurve := TauCeti.isMIntegralCurveOn_flowOf hv p
  have hc := hcurve.comp_mul a
  rw [← abx_hVec_smul] at hc
  have hsub : Ioo (-2 : ℝ) 2 ⊆ {t | t * a ∈ {t | (t, p) ∈ TauCeti.flowDomain (hVec I ξ)}} := by
    intro t ht
    apply hε
    have h1 : |t| < 2 := abs_lt.2 ⟨ht.1, ht.2⟩
    rw [abs_mul]
    nlinarith [abs_nonneg t, abs_nonneg a]
  have hc' := hc.mono hsub
  have hγ0 : (fun s => TauCeti.flowOf (hVec I ξ) s p) ((0 : ℝ) * a) = p := by
    simp
  have hv' := abx_hVec_smooth1 I (a • ξ)
  have key := hc'.eqOn_maximalIntegralCurve hv' (a := -2) (b := 2) ⟨by norm_num, by norm_num⟩ hγ0
  rw [abx_hFlow_eq]
  have h1 := key (show (1 : ℝ) ∈ Ioo (-2 : ℝ) 2 from ⟨by norm_num, by norm_num⟩)
  simpa [TauCeti.flowOf_apply, Function.comp] using h1

end Approx
end EinsteinSmallDiameter
