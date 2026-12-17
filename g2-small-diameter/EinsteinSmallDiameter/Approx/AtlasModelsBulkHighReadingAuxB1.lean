import EinsteinSmallDiameter.Approx.AtlasBulkCoverAux5

/-!
# L4 (part 1): jets of `FF ∘ abxBase` and of `c̃ ∘ abxBase` with a free local scale `ϱ₀ = ρ/(2R)`

`hiB_FF_jets`: `‖D^j (FF∘Y)‖ ≤ K R³ (m̃ + E·2R/ρ)`, `j ≤ 3`; `hiB_cF_jets`: `‖c̃∘Y − 1‖ ≤ K E`, `‖D^j (c̃∘Y)‖ ≤ K R³ E`, `1 ≤ j ≤ 3`.
Same proofs as `cvr_FF_jets3`, `cvr_cF_gen`, with `ϱ ≥ ρ/(2R)` instead of `ρ/2` (algebra: `hiB_alg`, `ρ x = 2R`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

set_option maxHeartbeats 800000 in
theorem hiB_alg (m E ρ x C Ls R : ℝ) (hm : 0 ≤ m) (hE0 : 0 ≤ E) (hE1 : E ≤ 1) (hρ : 0 < ρ) (hR : 1 ≤ R)
    (hx : ρ * x = 2 * R) (hx0 : 0 ≤ x) (hC : 0 ≤ C) (hmρ : m * ρ ≤ 1 / 2) (hLs : Ls ≤ 3 * ρ) (hLs0 : 0 ≤ Ls) :
    C * (m + E * x) ≤ 60000 * R ^ 3 * (C * (m + E * x)) ∧
    6 * Ls * (C * (m * E * x + E * x ^ 2)) ≤ 60000 * R ^ 3 * (C * (m + E * x)) ∧
    36 * Ls ^ 2 * (C * (m * E * x ^ 2 + E * x ^ 3)) + 24 * (m * ρ ^ 2) * (C * (m * E * x + E * x ^ 2)) ≤
      60000 * R ^ 3 * (C * (m + E * x)) ∧
    216 * Ls ^ 3 * (C * (m * E * x ^ 3 + E * x ^ 4)) +
      432 * (m * ρ ^ 2) * Ls * (C * (m * E * x ^ 2 + E * x ^ 3)) ≤ 60000 * R ^ 3 * (C * (m + E * x)) := by
  have hx1 : 0 ≤ E * x := mul_nonneg hE0 hx0
  have hB0 : 0 ≤ m + E * x := by positivity
  have hS : 0 ≤ C * (m + E * x) := by positivity
  have hmE : m * E ≤ m := by nlinarith
  have hEx : m * E + E * x ≤ m + E * x := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
  have hRR : R ≤ R ^ 3 := hR2.trans hR3
  have hLs2 : Ls ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  have hLs3 : Ls ^ 3 ≤ 27 * ρ ^ 3 := by
    have := pow_le_pow_left₀ hLs0 hLs 3
    nlinarith [this]
  have hρx2 : ρ ^ 2 * x ^ 2 = 4 * R ^ 2 := by
    have : ρ ^ 2 * x ^ 2 = (ρ * x) ^ 2 := by ring
    rw [this, hx]; ring
  have hρx3 : ρ ^ 3 * x ^ 3 = 8 * R ^ 3 := by
    have : ρ ^ 3 * x ^ 3 = (ρ * x) ^ 3 := by ring
    rw [this, hx]; ring
  have key : ∀ k : ℕ, k ≤ 3 → R ^ k * (C * (m + E * x)) ≤ R ^ 3 * (C * (m + E * x)) := by
    intro k hk
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR hk) hS
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k0 := key 0 (by norm_num)
  simp only [pow_one, pow_zero, one_mul] at k0 k1
  refine ⟨by nlinarith, ?_, ?_, ?_⟩
  · have e : ρ * (m * E * x + E * x ^ 2) = 2 * R * (m * E + E * x) := by
      have : ρ * (m * E * x + E * x ^ 2) = (ρ * x) * (m * E + E * x) := by ring
      rw [this, hx]
    have h1 : 6 * Ls * (C * (m * E * x + E * x ^ 2)) ≤ 6 * (3 * ρ) * (C * (m * E * x + E * x ^ 2)) := by
      gcongr
    have h2 : 6 * (3 * ρ) * (C * (m * E * x + E * x ^ 2)) = 18 * C * (ρ * (m * E * x + E * x ^ 2)) := by ring
    rw [e] at h2
    have h3 : 18 * C * (2 * R * (m * E + E * x)) ≤ 36 * (R * (C * (m + E * x))) := by
      have := mul_le_mul_of_nonneg_left hEx (mul_nonneg hC hR0)
      nlinarith
    nlinarith
  · have e1 : ρ ^ 2 * (m * E * x ^ 2 + E * x ^ 3) = 4 * R ^ 2 * (m * E + E * x) := by
      have : ρ ^ 2 * (m * E * x ^ 2 + E * x ^ 3) = (ρ ^ 2 * x ^ 2) * (m * E + E * x) := by ring
      rw [this, hρx2]
    have e2 : ρ ^ 2 * (m * E * x + E * x ^ 2) = 2 * R * (m * E) * ρ + 4 * R ^ 2 * E := by
      have : ρ ^ 2 * (m * E * x + E * x ^ 2) = m * E * ρ * (ρ * x) + E * (ρ ^ 2 * x ^ 2) := by ring
      rw [this, hx, hρx2]; ring
    have h1 : 36 * Ls ^ 2 * (C * (m * E * x ^ 2 + E * x ^ 3)) ≤
        36 * (9 * ρ ^ 2) * (C * (m * E * x ^ 2 + E * x ^ 3)) := by gcongr
    have h1' : 36 * (9 * ρ ^ 2) * (C * (m * E * x ^ 2 + E * x ^ 3)) =
        324 * C * (ρ ^ 2 * (m * E * x ^ 2 + E * x ^ 3)) := by ring
    have h2 : 24 * (m * ρ ^ 2) * (C * (m * E * x + E * x ^ 2)) = 24 * C * m * (ρ ^ 2 * (m * E * x + E * x ^ 2)) := by ring
    rw [e1] at h1'
    rw [e2] at h2
    have h4 : 24 * C * m * (2 * R * (m * E) * ρ + 4 * R ^ 2 * E) ≤ 24 * C * (m * 5 * R ^ 2) := by
      have h5 : 2 * R * (m * E) * ρ * m ≤ R * m := by
        have : 2 * R * (m * E) * ρ * m = R * (E * (2 * (m * ρ))) * m := by ring
        rw [this]
        have : E * (2 * (m * ρ)) ≤ 1 := by nlinarith [mul_nonneg hE0 (by linarith : 0 ≤ 1 - 2 * (m * ρ))]
        nlinarith [mul_nonneg hR0 hm]
      have h6 : 4 * R ^ 2 * E * m ≤ 4 * R ^ 2 * m := by nlinarith [mul_nonneg (sq_nonneg R) hm]
      have : R * m ≤ R ^ 2 * m := by nlinarith
      have e : 24 * C * m * (2 * R * (m * E) * ρ + 4 * R ^ 2 * E) =
          24 * C * (2 * R * (m * E) * ρ * m + 4 * R ^ 2 * E * m) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h7 : 324 * C * (4 * R ^ 2 * (m * E + E * x)) ≤ 1296 * (R ^ 2 * (C * (m + E * x))) := by
      have := mul_le_mul_of_nonneg_left hEx (mul_nonneg hC (sq_nonneg R))
      nlinarith
    have h8 : 24 * C * (m * 5 * R ^ 2) ≤ 120 * (R ^ 2 * (C * (m + E * x))) := by
      have := mul_nonneg (mul_nonneg hC (sq_nonneg R)) hx1
      nlinarith [mul_nonneg (mul_nonneg hC (sq_nonneg R)) hm]
    nlinarith
  · have e1 : ρ ^ 3 * (m * E * x ^ 3 + E * x ^ 4) = 8 * R ^ 3 * (m * E + E * x) := by
      have : ρ ^ 3 * (m * E * x ^ 3 + E * x ^ 4) = (ρ ^ 3 * x ^ 3) * (m * E + E * x) := by ring
      rw [this, hρx3]
    have e2 : ρ ^ 3 * (m * E * x ^ 2 + E * x ^ 3) = 4 * R ^ 2 * (m * E) * ρ + 8 * R ^ 3 * E := by
      have : ρ ^ 3 * (m * E * x ^ 2 + E * x ^ 3) = m * E * ρ * (ρ ^ 2 * x ^ 2) + E * (ρ ^ 3 * x ^ 3) := by ring
      rw [this, hρx2, hρx3]; ring
    have h1 : 216 * Ls ^ 3 * (C * (m * E * x ^ 3 + E * x ^ 4)) ≤
        216 * (27 * ρ ^ 3) * (C * (m * E * x ^ 3 + E * x ^ 4)) := by gcongr
    have h1' : 216 * (27 * ρ ^ 3) * (C * (m * E * x ^ 3 + E * x ^ 4)) =
        5832 * C * (ρ ^ 3 * (m * E * x ^ 3 + E * x ^ 4)) := by ring
    rw [e1] at h1'
    have h2 : 432 * (m * ρ ^ 2) * Ls * (C * (m * E * x ^ 2 + E * x ^ 3)) ≤
        432 * (m * ρ ^ 2) * (3 * ρ) * (C * (m * E * x ^ 2 + E * x ^ 3)) := by gcongr
    have h2' : 432 * (m * ρ ^ 2) * (3 * ρ) * (C * (m * E * x ^ 2 + E * x ^ 3)) =
        1296 * C * m * (ρ ^ 3 * (m * E * x ^ 2 + E * x ^ 3)) := by ring
    rw [e2] at h2'
    have h5 : 1296 * C * m * (4 * R ^ 2 * (m * E) * ρ + 8 * R ^ 3 * E) ≤ 1296 * C * (m * 10 * R ^ 3) := by
      have h6 : 4 * R ^ 2 * (m * E) * ρ * m ≤ 2 * R ^ 2 * m := by
        have : 4 * R ^ 2 * (m * E) * ρ * m = R ^ 2 * (E * (4 * (m * ρ))) * m := by ring
        rw [this]
        have : E * (4 * (m * ρ)) ≤ 2 := by nlinarith [mul_nonneg hE0 (by linarith : 0 ≤ 1 - 2 * (m * ρ))]
        nlinarith [mul_nonneg (sq_nonneg R) hm]
      have h7 : 8 * R ^ 3 * E * m ≤ 8 * R ^ 3 * m := by nlinarith [mul_nonneg (pow_nonneg hR0 3) hm]
      have h8 : R ^ 2 * m ≤ R ^ 3 * m := mul_le_mul_of_nonneg_right hR3 hm
      have e : 1296 * C * m * (4 * R ^ 2 * (m * E) * ρ + 8 * R ^ 3 * E) =
          1296 * C * (4 * R ^ 2 * (m * E) * ρ * m + 8 * R ^ 3 * E * m) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    have h9 : 5832 * C * (8 * R ^ 3 * (m * E + E * x)) ≤ 46656 * (R ^ 3 * (C * (m + E * x))) := by
      have := mul_le_mul_of_nonneg_left hEx (mul_nonneg hC (pow_nonneg hR0 3))
      nlinarith
    have h10 : 1296 * C * (m * 10 * R ^ 3) ≤ 12960 * (R ^ 3 * (C * (m + E * x))) := by
      have := mul_nonneg (mul_nonneg hC (pow_nonneg hR0 3)) hx1
      nlinarith [mul_nonneg (mul_nonneg hC (pow_nonneg hR0 3)) hm]
    nlinarith

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **L4a.** Jets of `FF ∘ abxBase` of orders `≤ 3` with the local scale `ϱ ≥ ρ/(2R)`. -/
theorem hiB_FF_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ R : ℝ, 1 ≤ R → ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / (2 * R) ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ContDiffOn ℝ ∞ (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) U ∧
      ∀ q ∈ U, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun q => FF (Is N) (abxBase (Is N).P ρ u q)) q‖ ≤
        K * R ^ 3 * (Scales.mt (Is N).P + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) * (2 * R / ρ)) := by
  obtain ⟨C, N1, hC, h1⟩ := abx_FF_chart_jets hI hF
  obtain ⟨C', N3, hC', h3⟩ := Jet3.abx_FF_chart_jets3 hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨60000 * max C C', max (max N1 N3) Ne, by positivity, fun N hN ρ hρ hmρ R hR u U hU hq1 hrm hvr => ?_⟩
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN3 : N3 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set Cm := max C C' with hCm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hE1' : E ≤ 1 := hE1
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hC
  have hR0 : 0 < R := by linarith
  have hϱ₀ : 0 < ρ / (2 * R) := by positivity
  have hx : ρ * (ρ / (2 * R))⁻¹ = 2 * R := by field_simp
  have hx0 : 0 ≤ (ρ / (2 * R))⁻¹ := inv_nonneg.2 hϱ₀.le
  have hx2 : (ρ / (2 * R))⁻¹ = 2 * R / ρ := by field_simp
  set Ls := |ρ| * (1 + 4 * m * |ρ| * 1) with hLs
  have hLs0 : 0 ≤ Ls := by rw [hLs]; positivity
  have hLs3 : Ls ≤ 3 * ρ := by
    rw [hLs, abs_of_pos hρ]; nlinarith
  obtain ⟨hs0, hs1, hs2, hs3⟩ := h1 N hN1 ρ u hU (r := 1) hq1 hϱ₀ hrm hvr
  have hs3' := h3 N hN3 ρ u hU (r := 1) hq1 hϱ₀ hrm hvr
  obtain ⟨a0, a1, a2, a3⟩ := hiB_alg m E ρ (ρ / (2 * R))⁻¹ Cm Ls R hm0 hE0 hE1' hρ hR hx hx0 hCm0 hmρ hLs3 hLs0
  refine ⟨hs0, fun q hq j hj => ?_⟩
  have hCC : C ≤ Cm := le_max_left _ _
  have hCC' : C' ≤ Cm := le_max_right _ _
  have hB : 0 ≤ m + E * (ρ / (2 * R))⁻¹ := by positivity
  have hfin : ∀ T : ℝ, T ≤ 60000 * R ^ 3 * (Cm * (m + E * (ρ / (2 * R))⁻¹)) →
      T ≤ 60000 * Cm * R ^ 3 * (m + E * (2 * R / ρ)) := by
    intro T hT
    rw [← hx2]; linarith
  interval_cases j
  · rw [norm_iteratedFDeriv_zero]
    refine hfin _ ((hs1 q hq).trans ?_)
    refine le_trans ?_ a0
    gcongr
  · refine hfin _ ((hs2 q hq).trans ?_)
    refine le_trans ?_ a1
    gcongr
  · refine hfin _ ((hs3 q hq).trans ?_)
    refine le_trans ?_ a2
    gcongr
  · refine hfin _ ((hs3' q hq).trans ?_)
    refine le_trans ?_ a3
    gcongr

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
/-- **L4c.** `c̃ ∘ abxBase` is `K E`-close to `1` and its derivatives of orders `1..3` are `≤ K R³ E`. -/
theorem hiB_cF_jets (hI : FamilyScales Is) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ R : ℝ, 1 ≤ R → ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / (2 * R) ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ContDiffOn ℝ ∞ (fun q => c6 (Is N).P (abxBase (Is N).P ρ u q)) U ∧
      (∀ q ∈ U, ‖c6 (Is N).P (abxBase (Is N).P ρ u q) - 1‖ ≤
        K * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) ∧
      ∀ q ∈ U, ∀ j, 1 ≤ j → j ≤ 3 → ‖iteratedFDeriv ℝ j (fun q => c6 (Is N).P (abxBase (Is N).P ρ u q)) q‖ ≤
        K * R ^ 3 * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by
  obtain ⟨C, hC, h12⟩ := cn_c6_jets hI
  obtain ⟨C3, hC3, h3⟩ := Jet3.cn_c6_jets3 hI
  obtain ⟨Ce, Ne', he⟩ := bt_cF_bound hI
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  refine ⟨60000 * max C C3 + |Ce|, max Ne Ne', by positivity, fun N hN ρ hρ hmρ R hR u U hU hq1 hrm hvr => ?_⟩
  have hNe : Ne ≤ N := (le_max_left _ _).trans hN
  have hNe' : Ne' ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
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
  have hR0 : 0 < R := by linarith
  set x : ℝ := 2 * R / ρ with hx
  have hx0 : 0 < x := by positivity
  have hρx : ρ * x = 2 * R := by rw [hx]; field_simp
  have hLT := P.LT_pos
  have hinv : ∀ q ∈ U, (varrho P (toE6.symm (abxBase P ρ u q)))⁻¹ ≤ x := fun q hq => by
    have := inv_anti₀ (show 0 < ρ / (2 * R) by positivity) (hvr q hq)
    calc _ ≤ (ρ / (2 * R))⁻¹ := this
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
  set Ls := |ρ| * (1 + 4 * m * |ρ| * 1) with hLs
  have hLs0 : 0 ≤ Ls := by rw [hLs]; positivity
  have hLs3 : Ls ≤ 3 * ρ := by
    rw [hLs, abs_of_pos hρ]; nlinarith
  have hLs2 : Ls ^ 2 ≤ 9 * ρ ^ 2 := by nlinarith
  have hLs3' : Ls ^ 3 ≤ 27 * ρ ^ 3 := by
    have := pow_le_pow_left₀ hLs0 hLs3 3
    nlinarith [this]
  have hρx2 : ρ ^ 2 * x ^ 2 = 4 * R ^ 2 := by
    have : ρ ^ 2 * x ^ 2 = (ρ * x) ^ 2 := by ring
    rw [this, hρx]; ring
  have hρx3 : ρ ^ 3 * x ^ 3 = 8 * R ^ 3 := by
    have : ρ ^ 3 * x ^ 3 = (ρ * x) ^ 3 := by ring
    rw [this, hρx]; ring
  have hmρ0 : 0 ≤ m * ρ := by positivity
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hR3 : R ^ 2 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
  have hRQ : 0 ≤ R * (Cm * E) := by positivity
  have hRK : R * (Cm * E) ≤ R ^ 3 * (Cm * E) := by
    have := mul_le_mul_of_nonneg_right (hR2.trans hR3) hQ; linarith
  have hRK2 : R ^ 2 * (Cm * E) ≤ R ^ 3 * (Cm * E) := mul_le_mul_of_nonneg_right hR3 hQ
  have hKE : 0 ≤ R ^ 3 * E := by positivity
  have hfin : ∀ T : ℝ, T ≤ 60000 * (R ^ 3 * (Cm * E)) →
      T ≤ (60000 * Cm + |Ce|) * R ^ 3 * E := by
    intro T hT
    have : 0 ≤ |Ce| * (R ^ 3 * E) := by positivity
    nlinarith
  refine ⟨hs0, ?_, fun q hq j h1 hj3 => ?_⟩
  · intro q hq
    have hy := hrm q hq
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun F => ?_
    have h1' := he N hNe' (toE6.symm (abxBase P ρ u q)) hy F [] (by simp)
    simp only [efdIter, List.length_nil, pow_zero, mul_one] at h1'
    have hCe : |Ce| * E ≤ (60000 * Cm + |Ce|) * E := by
      have : 0 ≤ 60000 * Cm * E := by positivity
      nlinarith
    have : ‖(c6 P (abxBase P ρ u q) - 1) F‖ = ‖cF P (famOf F) (toE6.symm (abxBase P ρ u q)) - 1‖ := by
      simp [c6, cvec]
    rw [this]
    refine h1'.trans ?_
    refine le_trans ?_ hCe
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  · interval_cases j
    · refine hfin _ ((hs1 q hq).trans ?_)
      have h1' : 6 * Ls * (Cm * E * x) ≤ 6 * (3 * ρ) * (Cm * E * x) := by gcongr
      have : 6 * (3 * ρ) * (Cm * E * x) = 18 * (Cm * E) * (ρ * x) := by ring
      rw [hρx] at this
      nlinarith
    · refine hfin _ ((hs2 q hq).trans ?_)
      have a1 : 36 * Ls ^ 2 * (Cm * E * x ^ 2) ≤ 36 * (9 * ρ ^ 2) * (Cm * E * x ^ 2) := by gcongr
      have a2 : 36 * (9 * ρ ^ 2) * (Cm * E * x ^ 2) = 1296 * R ^ 2 * (Cm * E) := by
        have : 36 * (9 * ρ ^ 2) * (Cm * E * x ^ 2) = 324 * (Cm * E) * (ρ ^ 2 * x ^ 2) := by ring
        rw [this, hρx2]; ring
      have a3 : 24 * (m * ρ ^ 2) * (Cm * E * x) = 24 * (Cm * E) * (m * ρ) * (ρ * x) := by ring
      rw [hρx] at a3
      have a4 : 24 * (Cm * E) * (m * ρ) * (2 * R) ≤ 24 * (R * (Cm * E)) := by
        nlinarith [mul_nonneg hQ hmρ0, mul_nonneg hRQ hmρ0]
      nlinarith
    · refine hfin _ ((hs3 q hq).trans ?_)
      have a1 : 216 * Ls ^ 3 * (Cm * E * x ^ 3) ≤ 216 * (27 * ρ ^ 3) * (Cm * E * x ^ 3) := by gcongr
      have a2 : 216 * (27 * ρ ^ 3) * (Cm * E * x ^ 3) = 46656 * R ^ 3 * (Cm * E) := by
        have : 216 * (27 * ρ ^ 3) * (Cm * E * x ^ 3) = 5832 * (Cm * E) * (ρ ^ 3 * x ^ 3) := by ring
        rw [this, hρx3]; ring
      have b1 : 432 * (m * ρ ^ 2) * Ls * (Cm * E * x ^ 2) ≤ 432 * (m * ρ ^ 2) * (3 * ρ) * (Cm * E * x ^ 2) := by
        gcongr
      have b2 : 432 * (m * ρ ^ 2) * (3 * ρ) * (Cm * E * x ^ 2) = 1296 * (Cm * E) * (m * ρ) * (ρ ^ 2 * x ^ 2) := by ring
      rw [hρx2] at b2
      have b3 : 1296 * (Cm * E) * (m * ρ) * (4 * R ^ 2) ≤ 2592 * (R ^ 2 * (Cm * E)) := by
        nlinarith [mul_nonneg hQ hmρ0, mul_nonneg (mul_nonneg hQ hmρ0) (sq_nonneg R)]
      nlinarith

end Approx
end EinsteinSmallDiameter
