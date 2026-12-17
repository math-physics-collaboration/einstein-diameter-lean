import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Volume helpers: ratio bound for `kernel_volume_of_parts` (abstract measure).
-/

open MeasureTheory
open scoped ENNReal

namespace EinsteinSmallDiameter
namespace Approx

theorem vol1_inv_mul_le_one {X : Type*} [MeasurableSpace X] (V : Measure X) (S : Set X) :
    (V Set.univ)⁻¹ * V S ≤ 1 := by
  have hS : V S ≤ V Set.univ := measure_mono (Set.subset_univ S)
  by_cases h0 : V Set.univ = 0
  · have : V S = 0 := le_antisymm (h0 ▸ hS) bot_le
    rw [this]; simp
  by_cases ht : V Set.univ = ⊤
  · simp [ht]
  calc (V Set.univ)⁻¹ * V S ≤ (V Set.univ)⁻¹ * V Set.univ := by gcongr
    _ = 1 := ENNReal.inv_mul_cancel h0 ht

/-- One member, early or arbitrary: the set is empty below `gs` and the ratio is at most one. -/
theorem vol1_early {X : Type*} [MeasurableSpace X] (V : Measure X) (r : X → ℝ) (gs Lb : ℝ)
    (hgs : 0 < gs) (hLb : gs < Lb) (σ : ℝ) (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    (V Set.univ)⁻¹ * V {x | min (max (r x) gs) Lb ≤ σ * Lb} ≤
      ENNReal.ofReal ((Lb / gs) ^ 2 * σ ^ 2) := by
  by_cases h : σ * Lb < gs
  · have : {x | min (max (r x) gs) Lb ≤ σ * Lb} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_min (lt_of_lt_of_le h (le_max_right _ _)) (by nlinarith [hσ.1, hσ.2])
    rw [this]; simp
  · push_neg at h
    refine (vol1_inv_mul_le_one V _).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have : 1 ≤ (Lb / gs * σ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hgs]; linarith
    nlinarith

/-- One late member. -/
theorem vol1_late {X : Type*} [MeasurableSpace X] (V : Measure X) (r : X → ℝ) (gs LT Lb c A B : ℝ)
    (hgs : 0 < gs) (h4 : 4 * gs ≤ LT) (hLT : LT < Lb) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h1 : ENNReal.ofReal (c * (gs * LT ^ 2 * Lb ^ 4)) ≤ V Set.univ)
    (h2 : ∀ t : ℝ, gs ≤ t → t ≤ LT / 4 → V {x | r x ≤ t} ≤
      ENNReal.ofReal (A * gs * t ^ 3 * LT * Lb ^ 2))
    (h3 : ∀ t : ℝ, LT / 4 ≤ t → t ≤ Lb → V {x | LT / 4 ≤ r x ∧ r x ≤ t} ≤
      ENNReal.ofReal (B * (t / Lb) ^ 2 * (gs * LT ^ 2 * Lb ^ 4)))
    (σ : ℝ) (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) :
    (V Set.univ)⁻¹ * V {x | min (max (r x) gs) Lb ≤ σ * Lb} ≤
      ENNReal.ofReal (max 1 ((A + B) / c) * σ ^ 2) := by
  have hLb : 0 < Lb := by linarith
  have hLT0 : 0 < LT := by linarith
  set vr := gs * LT ^ 2 * Lb ^ 4 with hvr
  have hvr0 : 0 < vr := by positivity
  by_cases hσ1 : σ = 1
  · refine (vol1_inv_mul_le_one V _).trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    subst hσ1; simp
  have hσ1' : σ < 1 := lt_of_le_of_ne hσ.2 hσ1
  set t := σ * Lb with ht
  have ht0 : 0 < t := mul_pos hσ.1 hLb
  have htLb : t < Lb := by rw [ht]; nlinarith [hσ.1]
  by_cases hlow : t < gs
  · have : {x | min (max (r x) gs) Lb ≤ σ * Lb} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_min (lt_of_lt_of_le hlow (le_max_right _ _)) (by linarith)
    rw [this]; simp
  push_neg at hlow
  have hsub : {x | min (max (r x) gs) Lb ≤ σ * Lb} ⊆ {x | r x ≤ t} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    by_cases hm : max (r x) gs ≤ Lb
    · rw [min_eq_left hm] at hx; exact le_trans (le_max_left _ _) hx
    · push_neg at hm; rw [min_eq_right hm.le] at hx; linarith
  have hσ2 : σ ^ 2 * vr = t ^ 2 * gs * LT ^ 2 * Lb ^ 2 := by
    rw [ht, hvr]; ring
  -- bound on the volume
  have hV : V {x | min (max (r x) gs) Lb ≤ σ * Lb} ≤ ENNReal.ofReal ((A + B) * σ ^ 2 * vr) := by
    refine (measure_mono hsub).trans ?_
    by_cases hc4 : t ≤ LT / 4
    · refine (h2 t hlow hc4).trans (ENNReal.ofReal_le_ofReal ?_)
      have : t ^ 3 * LT ≤ t ^ 2 * LT ^ 2 := by
        have : t * LT ≤ LT ^ 2 := by nlinarith
        have h2' : 0 ≤ t ^ 2 := by positivity
        nlinarith
      have e : (A + B) * σ ^ 2 * vr = (A + B) * (t ^ 2 * gs * LT ^ 2 * Lb ^ 2) := by
        rw [mul_assoc, hσ2]
      rw [e]
      have : A * gs * t ^ 3 * LT * Lb ^ 2 = A * gs * Lb ^ 2 * (t ^ 3 * LT) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left ‹t ^ 3 * LT ≤ t ^ 2 * LT ^ 2› (mul_nonneg (mul_nonneg hA hgs.le) (sq_nonneg Lb)),
        mul_nonneg hA (mul_nonneg (mul_nonneg (sq_nonneg t) hgs.le) (mul_nonneg (sq_nonneg LT) (sq_nonneg Lb))), mul_nonneg hB (mul_nonneg (mul_nonneg (sq_nonneg t) hgs.le) (mul_nonneg (sq_nonneg LT) (sq_nonneg Lb)))]
    · push_neg at hc4
      have hsplit : {x | r x ≤ t} ⊆ {x | r x ≤ LT / 4} ∪ {x | LT / 4 ≤ r x ∧ r x ≤ t} := by
        intro x hx
        by_cases h : r x ≤ LT / 4
        · exact Or.inl h
        · exact Or.inr ⟨(not_le.mp h).le, hx⟩
      refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
      have hg4 : gs ≤ LT / 4 := by linarith
      have e1 := h2 (LT / 4) hg4 le_rfl
      have e2 := h3 t hc4.le htLb.le
      refine (add_le_add e1 e2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have e : (A + B) * σ ^ 2 * vr = (A + B) * (t ^ 2 * gs * LT ^ 2 * Lb ^ 2) := by
        rw [mul_assoc, hσ2]
      rw [e]
      have e3 : B * (t / Lb) ^ 2 * vr = B * (t ^ 2 * gs * LT ^ 2 * Lb ^ 2) := by
        rw [hvr]; field_simp
      rw [e3]
      have hq : (LT / 4) ^ 3 * LT ≤ t ^ 2 * LT ^ 2 := by
        have : (LT / 4) ^ 2 ≤ t ^ 2 := by gcongr
        nlinarith [sq_nonneg LT, mul_pos hLT0 hLT0, pow_pos hLT0 3]
      have : A * gs * (LT / 4) ^ 3 * LT * Lb ^ 2 = A * gs * Lb ^ 2 * ((LT / 4) ^ 3 * LT) := by ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg (mul_nonneg hA hgs.le) (sq_nonneg Lb))]
  -- divide
  have hinv : (V Set.univ)⁻¹ ≤ ENNReal.ofReal (1 / (c * vr)) := by
    have hcv : 0 < c * vr := by positivity
    calc (V Set.univ)⁻¹ ≤ (ENNReal.ofReal (c * vr))⁻¹ := ENNReal.inv_le_inv.mpr (by simpa [hvr] using h1)
      _ = ENNReal.ofReal (1 / (c * vr)) := by
        rw [← ENNReal.ofReal_inv_of_pos hcv, one_div]
  calc (V Set.univ)⁻¹ * V {x | min (max (r x) gs) Lb ≤ σ * Lb}
      ≤ ENNReal.ofReal (1 / (c * vr)) * ENNReal.ofReal ((A + B) * σ ^ 2 * vr) := by gcongr
    _ = ENNReal.ofReal (1 / (c * vr) * ((A + B) * σ ^ 2 * vr)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ ≤ ENNReal.ofReal (max 1 ((A + B) / c) * σ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        have : 1 / (c * vr) * ((A + B) * σ ^ 2 * vr) = (A + B) / c * σ ^ 2 := by
          field_simp
        rw [this]
        have := le_max_right 1 ((A + B) / c)
        nlinarith [sq_nonneg σ]

end Approx
end EinsteinSmallDiameter
