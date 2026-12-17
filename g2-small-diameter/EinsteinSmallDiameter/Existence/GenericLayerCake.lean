import EinsteinSmallDiameter.G2.E7Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Generic statement for the existence theorem: layer cake bound

-/

open MeasureTheory Metric Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace EinsteinSmallDiameter
namespace Existence

/-- **Node U8 (layer cake).** Let `μ` be a probability measure, `0 < ρ ≤ L`, and suppose
`μ{ρ ≤ sL} ≤ C₁ s²` for `s ∈ (0,1]` (the approximate-kernel assumption, (a)). Then for `-2 < δ < 0`
`∫ (ρ/L)^δ dμ ≤ 1 + C₁ |δ| / (2 + δ)`.
Proof: `∫ w = ∫₀^∞ μ{w > t} dt`; the part `t < 1` is `≤ 1`; for `t ≥ 1`,
`{w > t} ⊆ {ρ ≤ t^{1/δ} L}` has measure `≤ C₁ t^{2/δ}`, and `∫₁^∞ t^{2/δ} dt = |δ|/(2+δ)`.
Library: `MeasureTheory.lintegral_eq_lintegral_meas_lt`. -/
theorem lintegral_rpow_le_of_meas_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {ρ : X → ℝ} (hρ : Measurable ρ) {L C₁ δ : ℝ} (hL : 0 < L)
    (hpos : ∀ x, 0 < ρ x) (hle : ∀ x, ρ x ≤ L) (hδ : -2 < δ) (hδ0 : δ < 0)
    (hmeas : ∀ s ∈ Ioc (0 : ℝ) 1, μ {x | ρ x ≤ s * L} ≤ ENNReal.ofReal (C₁ * s ^ 2)) :
    ∫⁻ x, ENNReal.ofReal ((ρ x / L) ^ δ) ∂μ ≤ ENNReal.ofReal (1 + C₁ * |δ| / (2 + δ)) := by
  have hC : 0 ≤ C₁ := by
    have h := hmeas 1 ⟨one_pos, le_rfl⟩
    have h1 : μ {x | ρ x ≤ 1 * L} = 1 := by
      have : {x | ρ x ≤ 1 * L} = univ := by ext x; simp [hle x]
      rw [this]; simp
    rw [h1] at h
    by_contra hneg
    push Not at hneg
    rw [ENNReal.ofReal_of_nonpos (by nlinarith)] at h
    simp at h
  have hw : Measurable fun x => (ρ x / L) ^ δ :=
    (hρ.div_const L).pow_const δ
  rw [lintegral_eq_lintegral_meas_lt μ (Eventually.of_forall fun x => by
      exact Real.rpow_nonneg (div_pos (hpos x) hL).le _) hw.aemeasurable]
  have hsplit : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit, lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
  have h1 : ∫⁻ t in Ioc (0:ℝ) 1, μ {a | t < (ρ a / L) ^ δ} ≤ 1 := by
    calc _ ≤ ∫⁻ t in Ioc (0:ℝ) 1, 1 := lintegral_mono fun t => prob_le_one
      _ = 1 := by simp
  have hp : 2 / δ < -1 := by
    rw [div_lt_iff_of_neg hδ0]; linarith
  have h2 : ∫⁻ t in Ioi (1:ℝ), μ {a | t < (ρ a / L) ^ δ}
      ≤ ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (C₁ * t ^ (2/δ)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht1 : (1:ℝ) < t := ht
    have t0 : 0 < t := by linarith
    set s := t ^ (1/δ) with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos t0 _
    have hs1 : s ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos ht1.le
      exact (div_neg_of_pos_of_neg one_pos hδ0).le
    have hss : s ^ 2 = t ^ (2/δ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul t0.le]; norm_num; ring_nf
    refine (measure_mono ?_).trans ((hmeas s ⟨hs0, hs1⟩).trans (by rw [hss]))
    intro a ha
    simp only [mem_setOf_eq] at ha ⊢
    have hx : 0 < ρ a / L := div_pos (hpos a) hL
    have : ρ a / L < s := by
      have := Real.rpow_lt_rpow_of_neg t0 ha (show 1/δ < 0 by
        exact div_neg_of_pos_of_neg one_pos hδ0)
      rw [← Real.rpow_mul hx.le] at this
      rwa [mul_one_div_cancel hδ0.ne, Real.rpow_one] at this
    rw [div_lt_iff₀ hL] at this
    exact this.le
  have hint : IntegrableOn (fun t : ℝ => C₁ * t ^ (2/δ)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt hp one_pos).const_mul C₁
  have h3 : ∫⁻ t in Ioi (1:ℝ), ENNReal.ofReal (C₁ * t ^ (2/δ))
      = ENNReal.ofReal (C₁ * |δ| / (2 + δ)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        mul_nonneg hC (Real.rpow_nonneg (by have : (1:ℝ) < t := ht; linarith) _))]
    congr 1
    rw [integral_const_mul, integral_Ioi_rpow_of_lt hp one_pos, Real.one_rpow,
      abs_of_neg hδ0]
    have hd0 : δ ≠ 0 := hδ0.ne
    have : 2 / δ + 1 = (2 + δ) / δ := by field_simp
    rw [this]
    have h2d : (2 + δ) ≠ 0 := by linarith
    field_simp
  calc _ ≤ 1 + ENNReal.ofReal (C₁ * |δ| / (2 + δ)) := add_le_add h1 (h2.trans h3.le)
    _ = _ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add one_pos.le]
      exact div_nonneg (mul_nonneg hC (abs_nonneg _)) (by linarith)

end Existence
end EinsteinSmallDiameter
