import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux6
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux8

/-!
# Bulk atlas, flow auxiliary 9: jets of the curvature components along the chart

`abx_FF_chart_jets`: along the base `Y = abxBase P s u` of a bulk chart on an open set `U` of the chart ball where `L_T/64 ≤ r_min ∘ Y`
and `ϱ ≥ ϱ₀`, the standard-frame components `FF` of the bundle curvature satisfy: `v ↦ FF (Y v)` is smooth, and its derivatives of
order `0, 1, 2` are bounded by the library bounds (`cn_FF_jets`, `cn_FF_jets2`) times the chain rule factors (`abx_comp_jets`).
ORDER 3 IS NOT AVAILABLE (third frame derivatives of `FF`: `β` of order 3, `h_F` of order 4).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

theorem abx_FF_chart_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ (N : ℕ), N₀ ≤ N → ∀ (s : ℝ) (u : E6) {U : Set E7} (hU : IsOpen U) {r : ℝ}
      (hr : ∀ q ∈ U, ‖q‖ ≤ r) {ϱ₀ : ℝ} (hϱ₀ : 0 < ϱ₀)
      (hrm : ∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT
        (toE6.symm (abxBase (Is N).P s u q)))
      (hϱ : ∀ q ∈ U, ϱ₀ ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P s u q))),
      ContDiffOn ℝ ∞ (fun q => FF (Is N) (abxBase (Is N).P s u q)) U ∧
      (∀ q ∈ U, ‖FF (Is N) (abxBase (Is N).P s u q)‖ ≤
        C * (Scales.mt (Is N).P + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * ϱ₀⁻¹)) ∧
      (∀ q ∈ U, ‖iteratedFDeriv ℝ 1 (fun q => FF (Is N) (abxBase (Is N).P s u q)) q‖ ≤
        6 * (|s| * (1 + 4 * Scales.mt (Is N).P * |s| * r)) *
          (C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * ϱ₀⁻¹ +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * ϱ₀⁻¹ ^ 2))) ∧
      (∀ q ∈ U, ‖iteratedFDeriv ℝ 2 (fun q => FF (Is N) (abxBase (Is N).P s u q)) q‖ ≤
        36 * (|s| * (1 + 4 * Scales.mt (Is N).P * |s| * r)) ^ 2 *
          (C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * ϱ₀⁻¹ ^ 2 +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * ϱ₀⁻¹ ^ 3)) +
        24 * (Scales.mt (Is N).P * s ^ 2) *
          (C * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) * ϱ₀⁻¹ +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * ϱ₀⁻¹ ^ 2))) := by
  obtain ⟨C1, N1, hC1, h1⟩ := cn_FF_jets hI hF
  obtain ⟨C2, N2, hC2, h2⟩ := cn_FF_jets2 hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨max C1 C2, max (max N1 N2) Ne, le_max_of_le_left hC1, fun N hN s u U hU r hr ϱ₀ hϱ₀ hrm hϱ => ?_⟩
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  have hm0 : 0 ≤ m := (cn_mt_pos P).le
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hLT := P.LT_pos
  have h23 := hI.L2_eq_L3 N
  have hCm : C1 ≤ max C1 C2 := le_max_left _ _
  have hCm2 : C2 ≤ max C1 C2 := le_max_right _ _
  have hi0 : 0 ≤ ϱ₀⁻¹ := inv_nonneg.2 hϱ₀.le
  have hinv : ∀ q ∈ U, (varrho P (toE6.symm (abxBase P s u q)))⁻¹ ≤ ϱ₀⁻¹ := fun q hq =>
    inv_anti₀ hϱ₀ (hϱ q hq)
  have hposq : ∀ q ∈ U, 0 < varrho P (toE6.symm (abxBase P s u q)) := fun q hq => hϱ₀.trans_le (hϱ q hq)
  have hpos : ∀ q ∈ U, abxBase P s u q ∈ posSet P := fun q hq => by
    show 0 < rmin _ _ _ (toE6.symm (abxBase P s u q))
    exact lt_of_lt_of_le (by positivity) (hrm q hq)
  have hg : ∀ q ∈ U, ContDiffAt ℝ ∞ (FF (Is N)) (abxBase P s u q) := fun q hq =>
    FF_smooth (Is N) (hF N) h23 _ (hpos q hq)
  have e0 : ∀ q ∈ U, toE6 (toE6.symm (abxBase P s u q)) = abxBase P s u q := fun q _ => by simp
  have hM1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (FF (Is N)) (abxBase P s u q)‖ ≤
      max C1 C2 * (m * E * ϱ₀⁻¹ + E * ϱ₀⁻¹ ^ 2) := by
    intro q hq i
    have := (h1 N hN1 (toE6.symm (abxBase P s u q)) (hrm q hq)).2 i
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C1 * (m * E * ϱ₀⁻¹ + E * ϱ₀⁻¹ ^ 2) := by gcongr
      _ ≤ _ := by gcongr
  have hM2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (FF (Is N))) (abxBase P s u q)‖ ≤
      max C1 C2 * (m * E * ϱ₀⁻¹ ^ 2 + E * ϱ₀⁻¹ ^ 3) := by
    intro q hq i j
    have := h2 N hN2 (toE6.symm (abxBase P s u q)) (hrm q hq) i j
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C2 * (m * E * ϱ₀⁻¹ ^ 2 + E * ϱ₀⁻¹ ^ 3) := by gcongr
      _ ≤ _ := by gcongr
  obtain ⟨hs0, hs1, hs2⟩ := abx_comp_jets P s u (FF (Is N)) hU hr hg hM1 hM2
  refine ⟨hs0, fun q hq => ?_, hs1, hs2⟩
  have := (h1 N hN1 (toE6.symm (abxBase P s u q)) (hrm q hq)).1
  rw [e0 q hq] at this
  refine this.trans ?_
  have hv := hinv q hq
  have hv0 := inv_nonneg.2 (hposq q hq).le
  calc _ ≤ C1 * (m + E * ϱ₀⁻¹) := by gcongr
    _ ≤ _ := by gcongr

end Approx
end EinsteinSmallDiameter
