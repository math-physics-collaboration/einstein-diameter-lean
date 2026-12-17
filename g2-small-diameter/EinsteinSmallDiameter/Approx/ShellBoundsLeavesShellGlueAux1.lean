import EinsteinSmallDiameter.Approx.ShellBoundsLeavesCore
import EinsteinSmallDiameter.Approx.ShellBoundsLeavesGlue
import EinsteinSmallDiameter.Approx.Phi1RefReadingAux4

/-!
# Easy lemmas of `ShellBoundsLeavesShellGlue`
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil

theorem sblsga_pull_smooth {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E7 Y] [IsManifold 𝓘(ℝ, E7) ∞ Y] {k : ℕ} {f : X → Y}
    (hf : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f) {om : TauCeti.RoughForm 𝓘(ℝ, E7) Y ℝ k}
    (hom : TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ om) :
    TauCeti.IsSmoothForm 𝓘(ℝ, E7) ∞ (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) := by
  rw [TauCeti.isSmoothForm_def]
  intro x
  exact ContMDiffAt.mpullback_form ((TauCeti.isSmoothForm_def ∞ _).mp hom (f x)) (hf x) (by simp)

theorem sblsga_pull_pos {X Y : Type} [TopologicalSpace X] [ChartedSpace E7 X] [IsManifold 𝓘(ℝ, E7) ∞ X]
    [TopologicalSpace Y] [ChartedSpace E7 Y] [IsManifold 𝓘(ℝ, E7) ∞ Y] {f : X → Y}
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ f) {om : TauCeti.RoughForm 𝓘(ℝ, E7) Y ℝ 3}
    (hom : ∀ y, IsPositive (om y)) (x : X) :
    IsPositive (atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) x) := by
  obtain ⟨B0, hB⟩ := hf.isInvertible_mfderiv (by simp) x
  let B : E7 ≃L[ℝ] E7 := B0
  have h : atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) f om) x =
      pullAlt (B : E7 →L[ℝ] E7) (om (f x)) := by
    ext v
    show om (f x) (fun i => mfderiv 𝓘(ℝ, E7) 𝓘(ℝ, E7) f x (v i)) = _
    rw [← hB]; rfl
  rw [h]
  exact csAux_isPositive_pullAlt (hom _) B

theorem sblsga_invB (I : ConstructionInput) {k : ℕ} (om : TauCeti.RoughForm 𝓘(ℝ, E7) I.sevenManifold.M ℝ k)
    (g : Pihat) (p : BulkCover I.D) :
    atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (fun p' : BulkCover I.D ↦ g • p')
      (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om)) p =
      atPoint (TauCeti.mpullback 𝓘(ℝ, E7) 𝓘(ℝ, E7) (bulkMap I) om) p := by
  have hg : ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ (fun p' : BulkCover I.D ↦ g • p') :=
    contMDiff_const_smul g
  have h := TauCeti.mpullback_comp_at (I := 𝓘(ℝ, E7)) (I' := 𝓘(ℝ, E7)) (I'' := 𝓘(ℝ, E7))
    (hg.mdifferentiableAt (by simp) (x := p))
    ((bulkMap_smooth I).mdifferentiableAt (by simp) (x := g • p)) om
  have hc : (bulkMap I) ∘ (fun p' : BulkCover I.D ↦ g • p') = bulkMap I :=
    funext fun p' ↦ bulkMap_invariant I g p'
  rw [hc] at h
  exact h.symm

theorem sblsga_chartReading_sub {X : Type} [TopologicalSpace X] [ChartedSpace E7 X] {k : ℕ} (Ψ : E7 → X)
    (a b : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k) (p : E7) :
    chartReading Ψ (fun x ↦ (a x - b x)) p = chartReading Ψ a p - chartReading Ψ b p := by
  unfold chartReading
  ext v
  rfl

theorem sblsga_close3_field (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) {Kc K' : ℝ → ℝ}
    {e e' : ℝ} (h : CoreChartSmall I Kc 0 (2 * Scales.rc I.P)
      (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd I.P I.AH) q : Alt 3)) 3 e)
    (hK : ∀ A, Kc A * e ≤ K' A * e') :
    ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ Metric.ball (0 : E7) 1, I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧
        s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
        ENNReal.ofReal A →
      (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
      (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
      holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 •
        (chartReading Φ (phiC S F) p - chartReading Φ (phiProd I.P I.AH) p)) ≤ ENNReal.ofReal (K' A * e') := by
  intro Φ s A hs hΦ hr h1 h2 h3
  have hnn : 0 ≤ I.P.gs := I.P.gs_pos.le
  have hr' : ∀ p ∈ Metric.ball (0 : E7) 1, 0 ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧
      I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧ s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2) :=
    fun p hp ↦ ⟨mul_nonneg hnn (I.AH.r_nonneg _), (hr p hp).1, (hr p hp).2⟩
  have h0 := h Φ s A hs hΦ hr' h1 h2 h3
  have e1 : (fun p ↦ s⁻¹ ^ 3 • (chartReading Φ (phiC S F) p - chartReading Φ (phiProd I.P I.AH) p)) =
      fun p ↦ s⁻¹ ^ 3 • chartReading Φ
        (fun q ↦ (atPoint (phiC S F) q - atPoint (phiProd I.P I.AH) q : Alt 3)) p := by
    funext p
    rw [← sblsga_chartReading_sub]
    rfl
  rw [e1]
  exact h0.trans (ENNReal.ofReal_le_ofReal (hK A))

theorem sblsga_torsion3_field (I : ConstructionInput) {K : ℝ → ℝ} (S : ShellData I K) (F : Fam) {Kt K' : ℝ → ℝ}
    {e e' : ℝ} (h : CoreChartSmall I Kt (Scales.rc I.P / 2) (2 * Scales.rc I.P)
      (fun q ↦ torsionOf (Scales.τ₀ I.P) (phiC S F) q) 2 (|Scales.τ₀ I.P| * e))
    (hK : ∀ A, Kt A * (|Scales.τ₀ I.P| * e) ≤ K' A * |Scales.τ₀ I.P| * e') :
    ∀ (Φ : E7 → CoreCover I.P I.AH) (s A : ℝ), 0 < s → ContMDiff 𝓘(ℝ, E7) 𝓘(ℝ, E7) ∞ Φ →
      (∀ p ∈ Metric.ball (0 : E7) 1, Scales.rc I.P / 2 ≤ I.P.gs * I.AH.r (Φ p).1.2 ∧
        I.P.gs * I.AH.r (Φ p).1.2 ≤ 2 * Scales.rc I.P ∧ s ≤ max I.P.gs (I.P.gs * I.AH.r (Φ p).1.2)) →
      holderENormOn 3 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) ≤
        ENNReal.ofReal A →
      (∀ p ∈ Metric.ball (0 : E7) 1, ∀ v : E7,
        A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p) v‖ ^ 2) →
      (∀ p ∈ Metric.ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ (phiProd I.P I.AH) p)) →
      holderENormOn 2 0 (Metric.ball 0 1) (fun p ↦ s⁻¹ ^ 4 •
        chartReading Φ (torsionOf (Scales.τ₀ I.P) (phiC S F)) p) ≤
        ENNReal.ofReal (K' A * |Scales.τ₀ I.P| * e') := by
  intro Φ s A hs hΦ hr h1 h2 h3
  exact (h Φ s A hs hΦ hr h1 h2 h3).trans (ENNReal.ofReal_le_ofReal (hK A))

end Approx
end EinsteinSmallDiameter
