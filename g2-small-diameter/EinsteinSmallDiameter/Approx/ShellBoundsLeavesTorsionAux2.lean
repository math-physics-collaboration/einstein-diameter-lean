import EinsteinSmallDiameter.Approx.ShellBoundsLeavesTorsionAux1

/-!
# The `φ_add`-reading of a lifted chart is the `ω`-reading of the core chart (helpers of `sblt_omega_reading`)
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

namespace SBLTAux2

/-- Chain rule for readings, pointwise differentiability only. -/
theorem reading_comp_at {N M : Type} [TopologicalSpace N] [ChartedSpace E7 N] [TopologicalSpace M]
    [ChartedSpace E7 M] {f : N → M} {Φ : E7 → N} {p : E7} {k : ℕ}
    (hf : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) f (Φ p)) (hΦ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φ p)
    (κ : TauCeti.RoughForm 𝓘(ℝ, E7) M ℝ k) :
    chartReading (f ∘ Φ) κ p = chartReading Φ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f κ) p := by
  unfold chartReading
  rw [mfderiv_comp p hf hΦ]
  ext v
  rfl

/-- The `φ_add`-reading of `ΦB` is the `ω`-reading of `Φc` (statement of `sblt_omega_reading`). -/
theorem omega_reading {I : ConstructionInput} {K : ℝ → ℝ} (S : ShellData I K) (hL : ShellLow S) (F : Fam)
    (Φc : E7 → CoreCover I.P I.AH) (ΦB : E7 → BulkCover I.D)
    (hΦc : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φc (ball 0 1)) (hΦB : ContMDiffOn 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ ΦB (ball 0 1))
    (hreg : ∀ p ∈ ball (0 : E7) 1, 3 * Scales.rc I.P / 4 ≤ I.P.gs * I.AH.r (Φc p).1.2)
    (hcomm : ∀ p ∈ ball (0 : E7) 1, bulkMap I (ΦB p) = coreMap I F (Φc p)) :
    ∀ p ∈ ball (0 : E7) 1, chartReading ΦB (phiAdd I) p = chartReading Φc (omegaOf S F) p := by
  intro v hv
  have hvo : ball (0 : E7) 1 ∈ 𝓝 v := isOpen_ball.mem_nhds hv
  have hν : ∀ w ∈ ball (0 : E7) 1, I.N.ν F (Φc w) = Quotient.mk _ (ΦB w) := fun w hw =>
    (sblg_coreMap_eq_bulkMap I (hcomm w hw).symm).2
  obtain ⟨U, hU, hqU, ℓ, hℓ, hℓq, hℓν, hℓφ⟩ :=
    hL.split F (Φc v) (ΦB v) (hreg v hv) (hν v hv)
  have hπ := TauCeti.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, E7)) (n := ∞)
      (G := Pihat) (M := BulkCover I.D) (ΦB v)
  set σ := hπ.localInverse with hσ
  have hcB : ContinuousAt ΦB v := (hΦB.contMDiffAt hvo).continuousAt
  have hcC : ContinuousAt Φc v := (hΦc.contMDiffAt hvo).continuousAt
  have hcℓ : ContinuousAt ℓ (Φc v) := (hℓ.contMDiffAt (hU.mem_nhds hqU)).continuousAt
  have hcℓΦ : ContinuousAt (fun w => ℓ (Φc w)) v := ContinuousAt.comp (g := ℓ) hcℓ hcC
  have e1 : ∀ᶠ w in 𝓝 v, ΦB w ∈ σ.target :=
    hcB.eventually (σ.open_target.mem_nhds hπ.localInverse_mem_target)
  have e2 : ∀ᶠ w in 𝓝 v, ℓ (Φc w) ∈ σ.target :=
    hcℓΦ.eventually (σ.open_target.mem_nhds (by show ℓ (Φc v) ∈ σ.target; rw [hℓq]; exact hπ.localInverse_mem_target))
  have e3 : ∀ᶠ w in 𝓝 v, Φc w ∈ U := hcC.eventually (hU.mem_nhds hqU)
  have heq : ΦB =ᶠ[𝓝 v] ℓ ∘ Φc := by
    filter_upwards [e1, e2, e3, hvo] with w a b c d
    have h1 : σ (Quotient.mk _ (ΦB w)) = ΦB w := hπ.localInverse_left_inv a
    have h2 : σ (Quotient.mk _ (ℓ (Φc w))) = ℓ (Φc w) := hπ.localInverse_left_inv b
    have h3 : (Quotient.mk _ (ΦB w) : Bulk I.D) = Quotient.mk _ (ℓ (Φc w)) := by
      rw [← hν w d, hℓν _ c]
    show ΦB w = ℓ (Φc w)
    rw [← h1, ← h2, h3]
  have hdB : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ΦB v := (hΦB.contMDiffAt hvo).mdifferentiableAt (by simp)
  have hdC : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φc v := (hΦc.contMDiffAt hvo).mdifferentiableAt (by simp)
  have hdℓ : MDifferentiableAt 𝓘(ℝ, E7) 𝓘(ℝ, E7) ℓ (Φc v) :=
    (hℓ.contMDiffAt (hU.mem_nhds hqU)).mdifferentiableAt (by simp)
  have hread : chartReading ΦB (phiAdd I) v = chartReading (ℓ ∘ Φc) (phiAdd I) v := by
    unfold chartReading
    rw [heq.mfderiv_eq, heq.self_of_nhds]
    rfl
  rw [hread, reading_comp_at hdℓ hdC]
  have hk := hℓφ _ hqU
  exact congrArg (fun w : Alt 3 => w.compContinuousLinearMap (mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) Φc v)) hk

end SBLTAux2

end Approx
end EinsteinSmallDiameter
