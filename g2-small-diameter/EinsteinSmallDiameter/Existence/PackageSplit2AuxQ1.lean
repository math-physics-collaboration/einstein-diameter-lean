import EinsteinSmallDiameter.Existence.HolderDiff

/-!
# Helpers of `PackageSplit2.lean`: integrals of Hölder families

`hq_h0_int`: if each `f t` (`t ∈ [0,1]`) has `C^{0,α}(s)`-norm `≤ c` and `t ↦ f t p` is continuous,
then `p ↦ ∫₀¹ f t p dt` has `C^{0,α}(s)`-norm `≤ 2c`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter MeasureTheory Metric Set

namespace EinsteinSmallDiameter
namespace Existence

section Q1
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem hq_h0_int (α : ℝ≥0) (s : Set E7) (f : ℝ → E7 → W) (c : ℝ≥0∞)
    (hc : ∀ p ∈ s, ContinuousOn (fun t => f t p) (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, holderENormOn 0 α s (f t) ≤ c) :
    holderENormOn 0 α s (fun p => ∫ t in (0 : ℝ)..1, f t p) ≤ 2 * c := by
  rcases eq_or_ne c ⊤ with rfl | hctop
  · simp
  obtain ⟨r, hr0, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ c = ENNReal.ofReal r :=
    ⟨c.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hctop).symm⟩
  have hsup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, ‖f t x‖ ≤ r := by
    intro t ht x hx
    have h1 : ‖f t x‖ₑ ≤ holderENormOn 0 α s (f t) := by
      rw [holderENormOn_zero_eq]
      exact le_trans (le_iSup₂ (f := fun x (_ : x ∈ s) => ‖f t x‖ₑ) x hx) le_self_add
    rw [← ofReal_norm] at h1
    exact (ENNReal.ofReal_le_ofReal_iff hr0).1 (h1.trans (h t ht))
  have hhol : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ s, ∀ y ∈ s,
      ‖f t x - f t y‖ ≤ r * dist x y ^ (α : ℝ) := by
    intro t ht x hx y hy
    have h1 := edist_le_holder_domRestrict (α := α) (s := s) (f t) hx hy
    have h2 : eHolderNorm α (s.domRestrict (f t)) ≤ ENNReal.ofReal r := by
      refine le_trans ?_ (h t ht)
      rw [holderENormOn_zero_eq]; exact le_add_self
    have h3 : edist (f t x) (f t y) ≤ ENNReal.ofReal r * edist x y ^ (α : ℝ) :=
      h1.trans (mul_le_mul' h2 le_rfl)
    rw [edist_dist (f t x) (f t y), edist_dist x y,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← ENNReal.ofReal_mul hr0,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    rwa [← dist_eq_norm]
  rw [holderENormOn_zero_eq, two_mul]
  refine add_le_add ?_ ?_
  · refine iSup₂_le fun x hx => ?_
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
      (f := fun t => f t x) (C := r) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact hsup t ⟨ht.1.le, ht.2⟩ x hx)
    simpa using this
  · refine holder_domRestrict_le fun x hx y hy => ?_
    have hix : IntervalIntegrable (fun t => f t x) volume 0 1 :=
      (hc x hx).intervalIntegrable_of_Icc zero_le_one
    have hiy : IntervalIntegrable (fun t => f t y) volume 0 1 :=
      (hc y hy).intervalIntegrable_of_Icc zero_le_one
    have hmain : dist (∫ t in (0 : ℝ)..1, f t x) (∫ t in (0 : ℝ)..1, f t y) ≤ r * dist x y ^ (α : ℝ) := by
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hix hiy]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (f := fun t => f t x - f t y) (C := r * dist x y ^ (α : ℝ)) (fun t ht => by
          rw [uIoc_of_le zero_le_one] at ht
          exact hhol t ⟨ht.1.le, ht.2⟩ x hx y hy)
      simpa using this
    rw [edist_dist (∫ t in (0 : ℝ)..1, f t x) (∫ t in (0 : ℝ)..1, f t y), edist_dist x y,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity), ← ENNReal.ofReal_mul hr0]
    exact ENNReal.ofReal_le_ofReal hmain

end Q1

end Existence
end EinsteinSmallDiameter
