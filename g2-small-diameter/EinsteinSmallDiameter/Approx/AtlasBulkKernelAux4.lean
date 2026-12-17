import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux2
import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux3

/-!
# Bulk kernel clause, auxiliary 4: `C²` bounds of the reading of `dθ̃`

`G(x) = pullAlt (abxLam P ρ x) (FF (abxBase P ρ u x))` has `‖D^j G‖ ≤ K ρ` for `j ≤ 2`, uniformly in `N ≥ N₀`, the scale `ρ`
(with `m̃ρ ≤ 1/2`) and the chart centre, provided the chart stays in `{rmin ≥ L_T/64}` and `ϱ ≥ ρ/2` on it.
(Frame derivatives of `FF` from `cn_FF_jets`, `cn_FF_jets2`; `ChartNorm.abk_R_bounds` in degree `2`.)
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

variable {Is : ℕ → ConstructionInput}

/-- `Λ ↦ pullAlt (c • Λ)` scales a `2`-form by `c²`. -/
theorem abk_pull_smul (c : ℝ) (L : E7 →L[ℝ] E7) (om : Alt 2) : pullAlt (c • L) om = c ^ 2 • pullAlt L om := by
  ext v
  simp only [pullAlt_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  have := om.toContinuousMultilinearMap.map_smul_univ (fun _ => c) (fun i => L (v i))
  simp only [Fin.prod_const, smul_eq_mul] at this
  simpa using this

set_option maxSynthPendingDepth 3 in
set_option maxHeartbeats 800000 in
theorem abk_G_jets (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (K N₀ : ℝ), 0 ≤ K ∧ ∀ N : ℕ, N₀ ≤ N → ∀ (ρ : ℝ), 0 < ρ → Scales.mt (Is N).P * ρ ≤ 1 / 2 →
      ∀ (u : E6) {U : Set E7}, IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
      (∀ q ∈ U, (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (toE6.symm (abxBase (Is N).P ρ u q))) →
      (∀ q ∈ U, ρ / 2 ≤ varrho (Is N).P (toE6.symm (abxBase (Is N).P ρ u q))) →
      ∀ q ∈ U, ∀ j ≤ 2, ‖iteratedFDeriv ℝ j
        (fun p => pullAlt (abxLam (Is N).P ρ p) (FF (Is N) (abxBase (Is N).P ρ u p))) q‖ ≤ K * ρ := by
  obtain ⟨C1, N1, hC1, h1⟩ := cn_FF_jets hI hF
  obtain ⟨C2, N2, hC2, h2⟩ := cn_FF_jets2 hI hF
  obtain ⟨Ne, hε⟩ := bt_eps_small hI 1 one_pos
  obtain ⟨K0, hK0, hR⟩ := abk_R_bounds 2 9 6 0 4 (by norm_num) (by norm_num) le_rfl (by norm_num)
  refine ⟨K0 * max C1 C2 * (5 / 2), max (max N1 N2) Ne, by positivity, fun N hN ρ hρ hmρ u U hU hq1 hrm hvr q hq j hj => ?_⟩
  have hN1 : N1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hN2 : N2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  obtain ⟨hε0, hε3, hE1⟩ := hε N hNe
  set P := (Is N).P with hP
  set E := Scales.ε P * Real.log (1 / Scales.ε P) with hE
  set m := Scales.mt P with hm
  set Cm := max C1 C2 with hCm
  have hm0 : 0 ≤ m := abx_mt_nonneg P
  have hE0 : 0 ≤ E := by
    refine mul_nonneg hε0.le (Real.log_nonneg ?_)
    rw [le_div_iff₀ hε0]; linarith
  have hCm0 : 0 ≤ Cm := le_max_of_le_left hC1
  have hLT := P.LT_pos
  have h23 := hI.L2_eq_L3 N
  have hρi : 0 < ρ⁻¹ := inv_pos.2 hρ
  have hinv : ∀ q ∈ U, (varrho P (toE6.symm (abxBase P ρ u q)))⁻¹ ≤ 2 / ρ := fun q hq => by
    have hp : 0 < ρ / 2 := by positivity
    have := inv_anti₀ hp (hvr q hq)
    calc _ ≤ (ρ / 2)⁻¹ := this
      _ = 2 / ρ := by field_simp
  have hposq : ∀ q ∈ U, 0 < varrho P (toE6.symm (abxBase P ρ u q)) := fun q hq =>
    lt_of_lt_of_le (by positivity) (hvr q hq)
  have hpos : ∀ q ∈ U, abxBase P ρ u q ∈ posSet P := fun q hq => by
    show 0 < rmin _ _ _ (toE6.symm (abxBase P ρ u q))
    exact lt_of_lt_of_le (by positivity) (hrm q hq)
  have hg : ∀ q ∈ U, ContDiffAt ℝ ∞ (FF (Is N)) (abxBase P ρ u q) := fun q hq =>
    FF_smooth (Is N) (hF N) h23 _ (hpos q hq)
  have e0 : ∀ q ∈ U, toE6 (toE6.symm (abxBase P ρ u q)) = abxBase P ρ u q := fun q _ => by simp
  set B : ℝ := Cm * (m + 2 * E / ρ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hb0 : ∀ q ∈ U, ‖FF (Is N) (abxBase P ρ u q)‖ ≤ B := by
    intro q hq
    have := (h1 N hN1 (toE6.symm (abxBase P ρ u q)) (hrm q hq)).1
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    calc _ ≤ C1 * (m + E * (2 / ρ)) := by gcongr
      _ ≤ Cm * (m + E * (2 / ρ)) := by gcongr; exact le_max_left _ _
      _ = B := by rw [hB]; congr 1; ring
  have hb1 : ∀ q ∈ U, ∀ i : Fin 6, ‖DIter P [i] (FF (Is N)) (abxBase P ρ u q)‖ ≤ 4 * B / ρ := by
    intro q hq i
    have := (h1 N hN1 (toE6.symm (abxBase P ρ u q)) (hrm q hq)).2 i
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    have hE1' : E ≤ 1 := hE1
    calc _ ≤ C1 * (m * E * (2 / ρ) + E * (2 / ρ) ^ 2) := by gcongr
      _ ≤ Cm * (m * E * (2 / ρ) + E * (2 / ρ) ^ 2) := by gcongr; exact le_max_left _ _
      _ ≤ Cm * (4 * m / ρ + 8 * E / ρ ^ 2) := by
          gcongr
          · have : m * E * (2 / ρ) ≤ m * 1 * (2 / ρ) := by gcongr
            have h2' : m * 1 * (2 / ρ) ≤ 4 * m / ρ := by
              rw [mul_one, div_eq_mul_inv, div_eq_mul_inv]; nlinarith [mul_nonneg hm0 hρi.le]
            linarith
          · rw [div_pow]; have : (2:ℝ) ^ 2 = 4 := by norm_num
            rw [this, mul_div_assoc']; apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
      _ = 4 * B / ρ := by rw [hB]; field_simp; ring
  have hb2 : ∀ q ∈ U, ∀ i j : Fin 6, ‖DIter P [j] (DIter P [i] (FF (Is N))) (abxBase P ρ u q)‖ ≤ 4 * B / ρ ^ 2 := by
    intro q hq i j
    have := h2 N hN2 (toE6.symm (abxBase P ρ u q)) (hrm q hq) i j
    rw [e0 q hq] at this
    refine this.trans ?_
    have hv := hinv q hq
    have hv0 := inv_nonneg.2 (hposq q hq).le
    have hE1' : E ≤ 1 := hE1
    calc _ ≤ C2 * (m * E * (2 / ρ) ^ 2 + E * (2 / ρ) ^ 3) := by gcongr
      _ ≤ Cm * (m * E * (2 / ρ) ^ 2 + E * (2 / ρ) ^ 3) := by gcongr; exact le_max_right _ _
      _ ≤ Cm * (4 * m / ρ ^ 2 + 8 * E / ρ ^ 3) := by
          gcongr
          · have : m * E * (2 / ρ) ^ 2 ≤ m * 1 * (2 / ρ) ^ 2 := by gcongr
            have h2' : m * 1 * (2 / ρ) ^ 2 = 4 * m / ρ ^ 2 := by field_simp; norm_num
            linarith
          · have : (2 / ρ) ^ 3 = 8 / ρ ^ 3 := by rw [div_pow]; norm_num
            rw [this]; exact le_of_eq (by ring)
      _ = 4 * B / ρ ^ 2 := by rw [hB]; field_simp; ring
  -- the rescaled coframe
  set Λh : E7 → E7 →L[ℝ] E7 := fun p => ρ⁻¹ • abxLam P ρ p with hΛh
  have hΛc : ContDiff ℝ ∞ Λh := (abxLam_contDiff P ρ).const_smul ρ⁻¹
  have hYc := abx_base_contDiff P ρ u
  have hrel : FrameRel P ρ Λh (abxBase P ρ u) U := by
    intro q hq v
    have := abx_frameRel P ρ u q (mem_univ q) v
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hΛh, ContinuousLinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hfd : fderiv ℝ Λh = fun _ => ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0 := by
    funext p
    have hd : DifferentiableAt ℝ (abxLam P ρ) p := ((abxLam_contDiff P ρ).differentiable (by simp)) p
    show fderiv ℝ (ρ⁻¹ • abxLam P ρ) p = _
    rw [fderiv_const_smul hd, abk_lam_fderiv_const]
  have hnorm : ∀ q ∈ U, ‖Λh q‖ ≤ 9 ∧ ‖fderiv ℝ Λh q‖ ≤ 6 ∧
      ∀ e a b, ‖fderiv ℝ (fderiv ℝ Λh) q e a b‖ ≤ 0 * ‖e‖ * ‖a‖ * ‖b‖ := by
    intro q hq
    have hq' := hq1 q hq
    have hmq : m * ρ * ‖q‖ ≤ 1 / 2 := by
      calc m * ρ * ‖q‖ ≤ m * ρ * 1 := by gcongr
        _ ≤ 1 / 2 := by linarith
    refine ⟨?_, ?_, fun e a b => ?_⟩
    · have h := abk_lam_norm P ρ q
      rw [hΛh]
      show ‖ρ⁻¹ • abxLam P ρ q‖ ≤ 9
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρi]
      calc ρ⁻¹ * ‖abxLam P ρ q‖ ≤ ρ⁻¹ * (3 * (|ρ| * (1 + 4 * m * |ρ| * ‖q‖))) := by gcongr
        _ = 3 * (1 + 4 * (m * ρ * ‖q‖)) := by rw [abs_of_pos hρ]; field_simp
        _ ≤ 9 := by linarith
    · rw [hfd]
      show ‖ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0‖ ≤ 6
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρi]
      have h := abk_lam_fderiv_norm P ρ 0
      calc ρ⁻¹ * ‖fderiv ℝ (abxLam P ρ) 0‖ ≤ ρ⁻¹ * (12 * (m * ρ ^ 2)) := by gcongr
        _ = 12 * (m * ρ) := by field_simp
        _ ≤ 6 := by linarith
    · rw [hfd, (hasFDerivAt_const (ρ⁻¹ • fderiv ℝ (abxLam P ρ) 0) q).fderiv]
      simp
  have hRes := hR hρ hU hΛc hYc hrel hnorm (t6 := FF (Is N)) hB0 hg hb0 hb1 hb2 q hq j hj
  -- relate to the unscaled reading
  have hfun : (fun p => pullAlt (abxLam P ρ p) (FF (Is N) (abxBase P ρ u p))) =
      fun p => ρ ^ 2 • pullAlt (Λh p) (FF (Is N) (abxBase P ρ u p)) := by
    funext p
    rw [← abk_pull_smul]
    congr 1
    simp only [hΛh, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  have hpair : ContDiffAt ℝ ∞ (fun p => (Λh p, FF (Is N) (abxBase P ρ u p))) q :=
    hΛc.contDiffAt.prodMk ((hg q hq).comp q hYc.contDiffAt)
  have hcd : ContDiffAt ℝ ∞ (fun p => pullAlt (Λh p) (FF (Is N) (abxBase P ρ u p))) q :=
    ContDiffAt.comp (g := fun z : (E7 →L[ℝ] E7) × Alt 2 => pullAlt z.1 z.2) q
      ((csn_contDiff_pullAlt_joint 2).contDiffAt (x := (Λh q, FF (Is N) (abxBase P ρ u q)))) hpair
  rw [hfun, iteratedFDeriv_const_smul_apply' (hcd.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hfin := mul_le_mul_of_nonneg_left hRes (sq_nonneg ρ)
  have e5 : ρ ^ 2 * (K0 * B) ≤ K0 * Cm * (5 / 2) * ρ := by
    have : ρ ^ 2 * (K0 * B) = K0 * Cm * ρ * (m * ρ + 2 * E) := by rw [hB]; field_simp
    rw [this]
    have h1' : m * ρ + 2 * E ≤ 5 / 2 := by linarith [(show E ≤ 1 from hE1)]
    have : 0 ≤ K0 * Cm * ρ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1' this]
  exact hfin.trans e5

end Approx
end EinsteinSmallDiameter
