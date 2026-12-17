import EinsteinSmallDiameter.Approx.AtlasPartsAux3
import EinsteinSmallDiameter.Approx.ShellSplit
import EinsteinSmallDiameter.Approx.Maps
import EinsteinSmallDiameter.Approx.AtlasMemberAux3

/-!
# AtlasMemberAux1: metric comparison `g_app ≥ c g_prod` on `{g_s r_Y ≤ b}` for ONE member

The shared lemma of the "early member" lemmas (`coreEnd_raw_member`, `coreCpt_raw_member`, `bulk_raw_member`).
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Existence.AtlasPartsAux Assembly

/-- **Metric comparison for a fixed member.** For a smooth positive 3-form `om` on `M = I.sevenManifold.M`
(for instance `(Sf.S k).φ`) and every `b`, there is `c > 0` such that on the whole sublevel set `{g_s r_Y ≤ b}` of the
core cover the metric of `coreMap^*om` is bounded below by `c` times the metric of `φ_prod`:
`c · g_prod(v,v) ≤ g_{coreMap^*om}(v,v)` for all `v : E7` (tangent vectors at `q`, read through `formInner`).
The hypothesis `b < r₁` is needed (`CoreCover = {g_s r_Y < r₁}` is open: for `b ≥ r₁` the set is not compact mod the group).
Proof by compactness modulo `coreGroup` (both forms are invariant, the sublevel set is compact mod the group). -/
theorem member_metric_compare (I : ConstructionInput) (F : Fam)
    (om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ 3) (hom : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om)
    (hpos : ∀ x, IsPositive (om x)) (b : ℝ) (hb : b < I.P.r1) :
    ∃ c : ℝ, 0 < c ∧ ∀ q : CoreCover I.P I.AH, I.P.gs * I.AH.r q.1.2 ≤ b → ∀ v : E7,
      c * formInner (phiProd I.P I.AH q) v v ≤
        formInner (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (coreMap I F) om q) v v :=
  amem3_main I F om hom hpos b hb

end Approx
end EinsteinSmallDiameter
