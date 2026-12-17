import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN3a
import EinsteinSmallDiameter.Approx.PointRef

open scoped ContDiff Manifold NNReal ENNReal Topology
open Bundle Manifold Filter Metric Set
/-!
# Near-plane coframe, file b: the coframe reading of `φ₀^b` and the deck identity

* `cofrMap I Ψ q = cofr(Ψ q) ∘ DΨ(q)` — the coframe `(θ̃, e)` read through a chart; `chartReading Ψ φ₀^b = (cofrMap Ψ)^*φ₀`
  (`n3_chartReading_phiStd0`, via `n3_phiStd0_at`: `φ₀^b = cofr^*stdPhi`, copy of `bt_phiAdd_std` with `c_F := 1`);
* `n3_cofr_identity`: if `Ψ = h • Λ ∘ T` on an open `U` (`h` a deck element) then
  `(cofrMap Ψ q)^*φ₀ = (DT q)^*((cofrMap Λ (T q))^*φ₀)` (invariance `phiStd0_pihat_inv`, chain rule `chartReading_chain`).
-/

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNear
namespace N3
open Construction Existence Nil Models BulkTorsion
local notation "𝓘₇" => 𝓘(ℝ, E7)

theorem n3_kTh_at (I : ConstructionInput) (p : BulkCover I.D) (i j : Fin 6) :
    (kTh I.D i j p : Alt 3) = ContinuousAlternatingMap.wedge (covAlt I p 0)
      (ContinuousAlternatingMap.wedge (covAlt I p i.succ) (covAlt I p j.succ) : Alt 2) := by
  have := Phi1RR2.rough_wedge_apply (thetaCover I.D).val
    (TauCeti.RoughForm.wedge (coframeCover I.D i) (coframeCover I.D j)) p
  unfold kTh
  refine this.trans ?_
  rw [Phi1RR2.rough_wedge_apply]
  rfl

theorem n3_kE_at (I : ConstructionInput) (p : BulkCover I.D) (i j k : Fin 6) :
    (kE I.D i j k p : Alt 3) = ContinuousAlternatingMap.wedge (covAlt I p i.succ)
      (ContinuousAlternatingMap.wedge (covAlt I p j.succ) (covAlt I p k.succ) : Alt 2) := by
  have := Phi1RR2.rough_wedge_apply (coframeCover I.D i)
    (TauCeti.RoughForm.wedge (coframeCover I.D j) (coframeCover I.D k)) p
  unfold kE
  refine this.trans ?_
  rw [Phi1RR2.rough_wedge_apply]
  rfl

theorem n3_phiStd0_at (I : ConstructionInput) (p : BulkCover I.D) :
    (phiStd0 I p : Alt 3) = pullAlt (cofr I p) stdPhi := by
  have h3 := pullAlt_cofr_e3 I p
  rw [stdPhi_eq_e3s]
  simp only [bt_pullAlt_add, bt_pullAlt_neg, bt_pullAlt_sub, h3]
  unfold phiStd0
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, n3_kTh_at, n3_kE_at]
  rfl

/-- The coframe map of a chart: `q ↦ (θ̃, e)(Ψ q) ∘ DΨ(q)`. -/
noncomputable def cofrMap (I : ConstructionInput) (Ψ : E7 → BulkCover I.D) (q : E7) : E7 →L[ℝ] E7 :=
  (cofr I (Ψ q)).comp (show E7 →L[ℝ] E7 from mfderiv 𝓘₇ 𝓘₇ Ψ q)

theorem n3_chartReading_phiStd0 (I : ConstructionInput) (Ψ : E7 → BulkCover I.D) (q : E7) :
    chartReading Ψ (phiStd0 I) q = pullAlt (cofrMap I Ψ q) stdPhi := by
  unfold cofrMap
  rw [pullAlt_comp, ← n3_phiStd0_at]
  rfl

theorem n3_chartReading_deck (I : ConstructionInput) (h : Pihat) (Λ : E7 → BulkCover I.D) (z : E7)
    (hΛ : MDifferentiableAt 𝓘₇ 𝓘₇ Λ z) :
    chartReading (fun p => h • Λ p) (phiStd0 I) z = chartReading Λ (phiStd0 I) z := by
  have hh := ksmul_mdiff I.D h (Λ z)
  have hinv := phiStd0_pihat_inv I h
  have h1 : (fun p => h • Λ p) = (fun p : BulkCover I.D => h • p) ∘ Λ := rfl
  unfold chartReading
  rw [h1, mfderiv_comp z hh hΛ]
  ext v
  have h2 := congrArg (fun f => f (Λ z) (fun i => (mfderiv 𝓘₇ 𝓘₇ Λ z (v i) : TangentSpace 𝓘₇ (Λ z)))) hinv
  have h3 := (TauCeti.mpullback_apply (I := 𝓘₇) (I' := 𝓘₇) (fun p : BulkCover I.D => h • p) (phiStd0 I) (Λ z)
    (fun i => (mfderiv 𝓘₇ 𝓘₇ Λ z (v i) : TangentSpace 𝓘₇ (Λ z)))).symm.trans h2
  exact h3

theorem n3_cofr_identity (I : ConstructionInput) (h : Pihat) (Ψ Λ : E7 → BulkCover I.D) (T : E7 → E7) (U : Set E7)
    (hU : IsOpen U) (hΛ : ContMDiffOn 𝓘₇ 𝓘₇ ∞ Λ (ball 0 1)) (hT : ContDiffOn ℝ ∞ T U)
    (hTU : ∀ q ∈ U, T q ∈ ball (0 : E7) 1) (hΨ : ∀ q ∈ U, Ψ q = h • Λ (T q)) :
    ∀ q ∈ U, pullAlt (cofrMap I Ψ q) stdPhi =
      pullAlt (fderiv ℝ T q) (pullAlt (cofrMap I Λ (T q)) stdPhi) := by
  intro q hq
  have hTd : DifferentiableAt ℝ T q := (hT.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hΛd : MDifferentiableAt 𝓘₇ 𝓘₇ Λ (T q) :=
    ((hΛ (T q) (hTU q hq)).contMDiffAt (isOpen_ball.mem_nhds (hTU q hq))).mdifferentiableAt (by simp)
  have hev : Ψ =ᶠ[nhds q] (fun p => h • Λ p) ∘ T := by
    filter_upwards [hU.mem_nhds hq] with p hp
    exact hΨ p hp
  have hΛh : MDifferentiableAt 𝓘₇ 𝓘₇ (fun p => h • Λ p) (T q) := by
    have hh := ksmul_mdiff I.D h (Λ (T q))
    exact hh.comp (T q) hΛd
  rw [← n3_chartReading_phiStd0, ← n3_chartReading_phiStd0]
  rw [chartReading_chain (phiStd0 I) q hev hΛh hTd, n3_chartReading_deck I h Λ (T q) hΛd]

end N3
end ArrNear
end Approx
end EinsteinSmallDiameter
