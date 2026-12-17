import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux3
import EinsteinSmallDiameter.Approx.BulkTorsionReduce

/-!
# Bulk cover clause, auxiliary 5: jets of `c̃ ∘ abxBase` (`cvr_cF_gen`) and closeness to `1`
(`cvr_cF_near`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- **Closeness of `c̃` to `1`.** -/
theorem cvr_cF_near (hI : FamilyScales Is) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ∀ (y : H),
      (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ‖c6 (Is N).P (toE6 y) - 1‖ < δ := by
  obtain ⟨N₀, h⟩ := bt_cvec_near hI hδ
  refine ⟨N₀, fun N hN y hy => ?_⟩
  have := (h N hN y hy).1
  simpa [c6] using this

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem cvr_cF_gen (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / 2 ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ContDiffOn ℝ ∞ (fun q => c6 (Is N).P (abxBase (Is N).P ρ u q)) U ∧
      ∀ q ∈ U, ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun q => c6 (Is N).P (abxBase (Is N).P ρ u q)) q‖ ≤ K := by
  obtain ⟨C, hC, h12⟩ := cn_c6_jets hI
  obtain ⟨C3, hC3, h3⟩ := Jet3.cn_c6_jets3 hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨60000 * max C C3, Ne, by positivity, fun N hN ρ hρ hmρ u U hU hq1 hrm hvr => ?_⟩
  obtain ⟨hε0, hε3, hE1⟩ := hε N hN
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set Cm := max C C3 with hCm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hE1' : E ≤ 1 := hE1
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hC
  set x : ℝ := 2 / ρ with hx
  have hx0 : 0 < x := by positivity
  have hρx : ρ * x = 2 := by rw [hx]; field_simp
  have hLT := P.LT_pos
  have hinv : ∀ q ∈ U, (varrho P (toE6.symm (abxBase P ρ u q)))⁻¹ ≤ x := fun q hq => by
    have := inv_anti₀ (show 0 < ρ / 2 by positivity) (hvr q hq)
    calc _ ≤ (ρ / 2)⁻¹ := this
      _ = x := by rw [hx]; field_simp
  have hposq : ∀ q ∈ U, 0 < varrho P (toE6.symm (abxBase P ρ u q)) := fun q hq =>
    lt_of_lt_of_le (by positivity) (hvr q hq)
  have hpos : ∀ q ∈ U, abxBase P ρ u q ∈ posSet P := fun q hq => by
    show 0 < rmin _ _ _ (toE6.symm (abxBase P ρ u q))
    exact lt_of_lt_of_le (by positivity) (hrm q hq)
  have hg : ∀ q ∈ U, ContDiffAt ℝ ∞ (c6 P) (abxBase P ρ u q) := fun q hq =>
    c6_smooth P (hI.L2_eq_L3 N) _ (hpos q hq)
  have e0 : ∀ q ∈ U, toE6 (toE6.symm (abxBase P ρ u q)) = abxBase P ρ u q := fun q _ => by simp
  have hQ : 0 ≤ Cm * E := by positivity
  have hM1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (c6 P) (abxBase P ρ u q)‖ ≤ Cm * E * x := by
    intro q hq i
    have := (h12 N (toE6.symm (abxBase P ρ u q)) (hrm q hq)).1 i
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C * E * x := by gcongr; exact hinv q hq
      _ ≤ Cm * E * x := by gcongr; exact le_max_left _ _
  have hM2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (c6 P)) (abxBase P ρ u q)‖ ≤ Cm * E * x ^ 2 := by
    intro q hq i j
    have := (h12 N (toE6.symm (abxBase P ρ u q)) (hrm q hq)).2 i j
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C * E * x ^ 2 := by gcongr; exact hinv q hq
      _ ≤ Cm * E * x ^ 2 := by gcongr; exact le_max_left _ _
  have hM3 : ∀ q ∈ U, ∀ i j k : Fin 6, ‖DIter P [k] (DIter P [j] (DIter P [i] (c6 P))) (abxBase P ρ u q)‖ ≤
      Cm * E * x ^ 3 := by
    intro q hq i j k
    have := h3 N (toE6.symm (abxBase P ρ u q)) (hrm q hq) i j k
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C3 * E * x ^ 3 := by gcongr; exact hinv q hq
      _ ≤ Cm * E * x ^ 3 := by gcongr; exact le_max_right _ _
  obtain ⟨hs0, hs1, hs2⟩ := abx_comp_jets P ρ u (c6 P) hU (r := 1) hq1 hg hM1 hM2
  have hs3 := Jet3.abx_comp_jets3 P ρ u (c6 P) hU (r := 1) hq1 hg hM2 hM3
  refine ⟨hs0, fun q hq j h1 hj3 => ?_⟩
  set Ls := |ρ| * (1 + 4 * m * |ρ| * 1) with hLs
  have hLs0 : 0 ≤ Ls := by rw [hLs]; positivity
  have hLs3 : Ls ≤ 3 * ρ := by
    rw [hLs, abs_of_pos hρ]; nlinarith
  have hLs2 : Ls ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  have hLs3' : Ls ^ 3 ≤ 27 * ρ ^ 3 := by
    have := pow_le_pow_left₀ hLs0 hLs3 3
    nlinarith [this]
  have hρx2 : ρ ^ 2 * x ^ 2 = 4 := by nlinarith
  have hρx3 : ρ ^ 3 * x ^ 3 = 8 := by
    have : ρ ^ 3 * x ^ 3 = (ρ * x) ^ 3 := by ring
    rw [this, hρx]; norm_num
  have hmρ0 : 0 ≤ m * ρ := by positivity
  have hQ0 : Cm * E ≤ Cm := by nlinarith
  have hK : 0 ≤ 60000 * Cm := by positivity
  interval_cases j
  · refine (hs1 q hq).trans ?_
    have h1' : 6 * Ls * (Cm * E * x) ≤ 6 * (3 * ρ) * (Cm * E * x) := by gcongr
    have : 6 * (3 * ρ) * (Cm * E * x) = 36 * (Cm * E) := by
      have : 6 * (3 * ρ) * (Cm * E * x) = 18 * (Cm * E) * (ρ * x) := by ring
      rw [this, hρx]; ring
    nlinarith
  · refine (hs2 q hq).trans ?_
    have a1 : 36 * Ls ^ 2 * (Cm * E * x ^ 2) ≤ 36 * (9 * ρ ^ 2) * (Cm * E * x ^ 2) := by gcongr
    have a2 : 36 * (9 * ρ ^ 2) * (Cm * E * x ^ 2) = 1296 * (Cm * E) := by
      have : 36 * (9 * ρ ^ 2) * (Cm * E * x ^ 2) = 324 * (Cm * E) * (ρ ^ 2 * x ^ 2) := by ring
      rw [this, hρx2]; ring
    have a3 : 24 * (m * ρ ^ 2) * (Cm * E * x) = 24 * (Cm * E) * (m * ρ) * (ρ * x) := by ring
    rw [hρx] at a3
    have a4 : 24 * (Cm * E) * (m * ρ) * 2 ≤ 24 * (Cm * E) := by nlinarith [mul_nonneg hQ hmρ0]
    nlinarith
  · refine (hs3 q hq).trans ?_
    have a1 : 216 * Ls ^ 3 * (Cm * E * x ^ 3) ≤ 216 * (27 * ρ ^ 3) * (Cm * E * x ^ 3) := by gcongr
    have a2 : 216 * (27 * ρ ^ 3) * (Cm * E * x ^ 3) = 46656 * (Cm * E) := by
      have : 216 * (27 * ρ ^ 3) * (Cm * E * x ^ 3) = 5832 * (Cm * E) * (ρ ^ 3 * x ^ 3) := by ring
      rw [this, hρx3]; ring
    have b1 : 432 * (m * ρ ^ 2) * Ls * (Cm * E * x ^ 2) ≤ 432 * (m * ρ ^ 2) * (3 * ρ) * (Cm * E * x ^ 2) := by
      gcongr
    have b2 : 432 * (m * ρ ^ 2) * (3 * ρ) * (Cm * E * x ^ 2) = 1296 * (Cm * E) * (m * ρ) * (ρ ^ 2 * x ^ 2) := by ring
    rw [hρx2] at b2
    have b3 : 1296 * (Cm * E) * (m * ρ) * 4 ≤ 2592 * (Cm * E) := by nlinarith [mul_nonneg hQ hmρ0]
    nlinarith

end Approx
end EinsteinSmallDiameter
