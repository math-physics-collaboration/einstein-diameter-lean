import EinsteinSmallDiameter.Approx.ShellReduceAux7

/-!
# `ccs_of_pointRef` (helper for `ShellReduce.lean`): assembly
-/

open scoped ContDiff ENNReal NNReal Manifold
open Filter Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ShellReduceAux8

open Existence Assembly ShellReduceAux ShellReduceAux5 ShellReduceAux6 ShellReduceAux7

theorem cd_pull_comp (k : ℕ) {U : Set E7} (hU : IsOpen U) {τ : E7 → E7} {om : E7 → Alt k}
    (hτ : ContDiffOn ℝ ∞ τ U) (hmaps : Set.MapsTo τ U (ball (0 : E7) 1))
    (hom : ContDiffOn ℝ 3 om (ball (0 : E7) 1)) :
    ContDiffOn ℝ 3 (fun y ↦ pullAlt (fderiv ℝ τ y) (om (τ y))) U := by
  have h1 : ContDiffOn ℝ 3 (fderiv ℝ τ) U := hτ.fderiv_of_isOpen hU (m := 3) (by simp)
  have h2 : ContDiffOn ℝ 3 (fun y ↦ om (τ y)) U := hom.comp (hτ.of_le (by simp)) hmaps
  exact (((contDiff_pull_joint k).of_le (by simp)).contDiffOn (s := Set.univ)).comp (h1.prodMk h2)
    (fun _ _ ↦ Set.mem_univ _)

theorem pos_of_holder {f : E7 → Alt 3} {A : ℝ} {p : E7} (hp : p ∈ ball (0 : E7) 1) (hpos : IsPositive (f p))
    (h : holderENormOn 3 0 (ball (0 : E7) 1) f ≤ ENNReal.ofReal A) : 0 < A := by
  by_contra hA
  have h0 : ‖iteratedFDeriv ℝ 0 f p‖ₑ ≤ 0 := by
    have := (AtlasPartsAux4.apa4_it_le 3 0 (s := ball (0 : E7) 1) f (j := 0) (by norm_num) hp).trans h
    rwa [ENNReal.ofReal_of_nonpos (not_lt.1 hA)] at this
  have h1 : ‖iteratedFDeriv ℝ 0 f p‖ = 0 := by
    rw [← ofReal_norm_eq_enorm] at h0
    exact le_antisymm (ENNReal.ofReal_eq_zero.1 (le_antisymm h0 zero_le)) (norm_nonneg _)
  rw [norm_iteratedFDeriv_zero] at h1
  exact pos_ne_zero hpos (norm_eq_zero.1 h1)

theorem ccs_main (A A₀ : ℝ) (k j : ℕ) (hj : j ≤ 3) :
    ∃ Kc : ℝ, 0 ≤ Kc ∧ ∀ (X : Type) [TopologicalSpace X] [ChartedSpace E7 X]
      (φr : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ 3) (om : TauCeti.RoughForm 𝓘(ℝ, E7) X ℝ k)
      (Φ : E7 → X) (s e : ℝ), 0 < s → 0 ≤ e →
      holderENormOn 3 0 (ball 0 1) (fun p ↦ s⁻¹ ^ 3 • chartReading Φ φr p) ≤ ENNReal.ofReal A →
      (∀ p ∈ ball (0 : E7) 1, ∀ v : E7, A⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (s⁻¹ ^ 3 • chartReading Φ φr p) v‖ ^ 2) →
      (∀ p ∈ ball (0 : E7) 1, IsPositive (s⁻¹ ^ 3 • chartReading Φ φr p)) →
      (∀ p ∈ ball (0 : E7) 1, ∃ (U : Set E7) (τ : E7 → E7) (ω₂ : E7 → Alt 3) (ωo : E7 → Alt k),
        IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ τ U ∧ Set.MapsTo τ U (ball 0 1) ∧
        ContDiffOn ℝ 3 ω₂ (ball 0 1) ∧ ContDiffOn ℝ j ωo (ball 0 1) ∧
        holderENormOn 3 0 (ball 0 1) ω₂ ≤ ENNReal.ofReal A₀ ∧
        (∀ y ∈ ball (0 : E7) 1, IsPositive (ω₂ y) ∧ ∀ v : E7, A₀⁻¹ * ‖v‖ ^ 2 ≤ ‖frame (ω₂ y) v‖ ^ 2) ∧
        holderENormOn j 0 (ball 0 1) ωo ≤ ENNReal.ofReal e ∧
        (∀ y ∈ U, s⁻¹ ^ 3 • chartReading Φ φr y = pullAlt (fderiv ℝ τ y) (ω₂ (τ y))) ∧
        (∀ y ∈ U, s⁻¹ ^ k • chartReading Φ om y = pullAlt (fderiv ℝ τ y) (ωo (τ y)))) →
      holderENormOn j 0 (ball 0 1) (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) ≤ ENNReal.ofReal (Kc * e) := by
  obtain ⟨C, hC⟩ := isometry_transfer_main (max A A₀)
  obtain ⟨K, hK0, hK⟩ := jet_pullback k j hj C
  refine ⟨(j + 3) * K, by positivity, ?_⟩
  intro X _ _ φr om Φ s e hs he hA1 hA2 hA3 hPR
  have hApos : 0 < A := pos_of_holder (mem_ball_self one_pos) (hA3 0 (mem_ball_self one_pos)) hA1
  -- smoothness of the reading of `φr`
  have hcd1 : ContDiffOn ℝ 3 (fun p ↦ s⁻¹ ^ 3 • chartReading Φ φr p) (ball (0 : E7) 1) := by
    intro y hy
    obtain ⟨U, τ, ω₂, ωo, hU, hyU, hτ, hmaps, hω₂, -, -, -, -, h3, -⟩ := hPR y hy
    have hg := cd_pull_comp 3 hU hτ hmaps hω₂
    have hat : ContDiffAt ℝ 3 (fun y ↦ pullAlt (fderiv ℝ τ y) (ω₂ (τ y))) y :=
      hg.contDiffAt (hU.mem_nhds hyU)
    have := hat.congr_of_eventuallyEq (f₁ := fun p ↦ s⁻¹ ^ 3 • chartReading Φ φr p) (by
      filter_upwards [hU.mem_nhds hyU] with z hz using h3 z hz)
    exact this.contDiffWithinAt
  have hrd : ∀ i ≤ j, ∀ p ∈ ball (0 : E7) 1,
      ‖iteratedFDeriv ℝ i (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) p‖ ≤ K * e := by
    intro i hi p hp
    obtain ⟨U, τ, ω₂, ωo, hU, hpU, hτ, hmaps, hω₂, hωocd, hω₂h, hω₂p, hωoh, h3, hk⟩ := hPR p hp
    have hA0pos : 0 < A₀ := pos_of_holder (hmaps hpU) (hω₂p _ (hmaps hpU)).1 hω₂h
    have hle : A ≤ max A A₀ := le_max_left _ _
    have hle0 : A₀ ≤ max A A₀ := le_max_right _ _
    have hU' : IsOpen (U ∩ ball (0 : E7) 1) := hU.inter isOpen_ball
    have hτb := hC (U ∩ ball (0 : E7) 1) (fun y ↦ s⁻¹ ^ 3 • chartReading Φ φr y) ω₂ τ hU' Set.inter_subset_right
      hcd1 hω₂ (hA1.trans (ENNReal.ofReal_le_ofReal hle)) (hω₂h.trans (ENNReal.ofReal_le_ofReal hle0))
      (fun q hq ↦ ⟨hA3 q hq, fun v ↦ le_trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ hApos hle) (by positivity)) (hA2 q hq v)⟩)
      (fun q hq ↦ ⟨(hω₂p q hq).1, fun v ↦ le_trans (mul_le_mul_of_nonneg_right
        (inv_anti₀ hA0pos hle0) (by positivity)) ((hω₂p q hq).2 v)⟩)
      (hτ.mono Set.inter_subset_left) (hmaps.mono_left Set.inter_subset_left)
      (fun y hy ↦ (h3 y hy.1).symm)
    have hjet := hK (U ∩ ball (0 : E7) 1) τ ωo e he hU' (hτ.mono Set.inter_subset_left)
      (hmaps.mono_left Set.inter_subset_left) (fun i' h1 h4 y hy ↦ hτb i' h1 h4 y hy) hωocd hωoh
      p ⟨hpU, hp⟩ i hi
    have heqf : (fun p ↦ s⁻¹ ^ k • chartReading Φ om p) =ᶠ[nhds p]
        (fun y ↦ pullAlt (fderiv ℝ τ y) (ωo (τ y))) := by
      filter_upwards [hU.mem_nhds hpU] with z hz using hk z hz
    have := (Filter.EventuallyEq.iteratedFDeriv ℝ heqf i).eq_of_nhds
    rw [this]
    exact hjet
  have := holder_of_jets (F := Alt k) (s := ball (0 : E7) 1) (j := j) (B := K * e) (by positivity) hrd
  refine this.trans (le_of_eq ?_)
  congr 1
  ring

end ShellReduceAux8
end Approx
end EinsteinSmallDiameter
