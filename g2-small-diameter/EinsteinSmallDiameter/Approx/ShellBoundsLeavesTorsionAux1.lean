import EinsteinSmallDiameter.Approx.ShellBoundsLeavesDefs
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlue
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Covering lift of a ball chart (helpers of `sblt_lift_chart`)

The quotient map `BulkCover → Bulk` by the free, properly discontinuous action of `Π̂` is a covering map
(`isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul`); a map of the unit ball (convex, hence simply connected,
locally path connected) into `Bulk` lifts, through a prescribed point, to `BulkCover`; the lift is smooth because the
quotient map is a local diffeomorphism.
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

namespace SBLTAux1

/-- The quotient map of the bulk cover is a covering map. -/
theorem quotient_isCovering (I : ConstructionInput) :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D))) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Pihat)
    (E := BulkCover I.D)).isCoveringMap

/-- **Covering lift of a ball chart** (statement of `sblt_lift_chart`). -/
theorem lift_chart (I : ConstructionInput) (F : Fam) (Φc : E7 → CoreCover I.P I.AH)
    (hΦ : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φc (ball 0 1))
    (hR : ∀ p ∈ ball (0 : E7) 1, I.P.R < I.P.gs * I.AH.r (Φc p).1.2)
    (p₀ : BulkCover I.D) (hp₀ : I.N.ν F (Φc 0) = Quotient.mk _ p₀) :
    ∃ ΦB : E7 → BulkCover I.D, ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ΦB (ball 0 1) ∧ ΦB 0 = p₀ ∧
      ∀ p ∈ ball (0 : E7) 1, bulkMap I (ΦB p) = coreMap I F (Φc p) := by
  classical
  set π : BulkCover I.D → Bulk I.D := Quotient.mk (MulAction.orbitRel Pihat (BulkCover I.D)) with hπ
  have hcov : IsCoveringMap π := quotient_isCovering I
  have hmk : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ π :=
    TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞) (G := Pihat) (M := BulkCover I.D)
  have hνs := I.N.ν_localDiffeo F
  have hνm : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.N.ν F) {q | I.P.R < I.P.gs * I.AH.r q.1.2} :=
    hνs.contMDiffOn
  have hmem0 : (0 : E7) ∈ ball (0 : E7) 1 := mem_ball_self one_pos
  have hconv : Convex ℝ (ball (0 : E7) 1) := convex_ball 0 1
  haveI : ContractibleSpace (ball (0 : E7) 1) := hconv.contractibleSpace ⟨0, hmem0⟩
  haveI : LocallyPathConnectedSpace (ball (0 : E7) 1) := isOpen_ball.locallyPathConnectedSpace
  have hΦc : Continuous (fun v : ball (0 : E7) 1 => Φc v) :=
    hΦ.continuousOn.comp_continuous continuous_subtype_val (fun v => v.2)
  have hfc : Continuous (fun v : ball (0 : E7) 1 => I.N.ν F (Φc v)) :=
    hνm.continuousOn.comp_continuous hΦc (fun v => hR v v.2)
  let f : C(ball (0 : E7) 1, Bulk I.D) := ⟨_, hfc⟩
  obtain ⟨Fl, ⟨hF0, hFf⟩, -⟩ := hcov.existsUnique_continuousMap_lifts f ⟨0, hmem0⟩ p₀ (by
    show π p₀ = I.N.ν F (Φc 0)
    exact hp₀.symm)
  let ΦB : E7 → BulkCover I.D := fun v => if h : v ∈ ball (0 : E7) 1 then Fl ⟨v, h⟩ else p₀
  have hΦB : ∀ v (h : v ∈ ball (0 : E7) 1), ΦB v = Fl ⟨v, h⟩ := fun v h => dif_pos h
  have hπΦB : ∀ v ∈ ball (0 : E7) 1, π (ΦB v) = I.N.ν F (Φc v) := fun v h => by
    rw [hΦB v h]
    exact congrFun hFf ⟨v, h⟩
  have hcontB : ContinuousOn ΦB (ball (0 : E7) 1) := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : (ball (0 : E7) 1).domRestrict ΦB = Fl := by
      funext v; exact hΦB v v.2
    rw [this]; exact Fl.continuous
  refine ⟨ΦB, ?_, ?_, ?_⟩
  · intro v hv
    have hvo : ball (0 : E7) 1 ∈ 𝓝 v := isOpen_ball.mem_nhds hv
    have hp := hmk (ΦB v)
    set σ := hp.localInverse with hσ
    have hsm : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun w => I.N.ν F (Φc w)) v := by
      have h1 : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φc v := hΦ.contMDiffAt hvo
      have hopen : IsOpen {q : CoreCover I.P I.AH | I.P.R < I.P.gs * I.AH.r q.1.2} :=
        ConstructionInput.isOpen_overlapCover I.P I.AH
      have h2 : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (I.N.ν F) (Φc v) :=
        (hνm (Φc v) (hR v hv)).contMDiffAt (hopen.mem_nhds (hR v hv))
      exact h2.comp v h1
    have hsrc : ∀ᶠ w in 𝓝 v, ΦB w ∈ (hp.localInverse).target := by
      have hc : ContinuousAt ΦB v := hcontB.continuousAt hvo
      exact hc.eventually (hp.localInverse.open_target.mem_nhds hp.localInverse_mem_target)
    have heq : ΦB =ᶠ[𝓝 v] fun w => σ (I.N.ν F (Φc w)) := by
      filter_upwards [hsrc, hvo] with w hw hw'
      rw [← hπΦB w hw']
      exact (hp.localInverse_left_inv hw).symm
    have hat : ContMDiffAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun w => σ (I.N.ν F (Φc w))) v := by
      have hm : (I.N.ν F (Φc v)) ∈ σ.source := by
        rw [← hπΦB v hv]
        exact hp.localInverse_mem_source
      have := (hp.contMDiffOn_localInverse (I.N.ν F (Φc v)) hm).contMDiffAt
        (σ.open_source.mem_nhds hm)
      exact this.comp v hsm
    exact (hat.congr_of_eventuallyEq heq).contMDiffWithinAt
  · rw [hΦB 0 hmem0]; exact hF0
  · intro v hv
    have h1 := hπΦB v hv
    have := coreMap_bulkMap I F (Φc v) (ΦB v) (hR v hv) h1.symm
    exact this.symm

end SBLTAux1

end Approx
end EinsteinSmallDiameter
