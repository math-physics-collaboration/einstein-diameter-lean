import EinsteinSmallDiameter.Approx.ReducedFarSkel
import EinsteinSmallDiameter.Approx.ReducedFarMid
import EinsteinSmallDiameter.Approx.ReducedFarF
import EinsteinSmallDiameter.Approx.BetaBound15

/-!
# `kd_mid`, part 2: frame bound of `F − F₀` on `2R ≤ r_min ≤ L_T/4`

`rmid_F_mid`: for `L_T/64 ≤ r_min` (same proof as `rfd_F_frame`, which is the case `r_min ≥ L_T/4`, here without the lift);
`rmid_F_frame`: `‖F_frame − F₀s‖ ≤ C(g_s/r² + m̃)` on `2R ≤ r_min ≤ L_T/4`, from `bt_beta_near` (`r_min ≤ L_T/64`) and `rmid_F_mid`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion Curv

variable {Is : ℕ → ConstructionInput}

/-- Same as `rfd_F_frame` for `L_T/64 ≤ r_min` (no lift: the point is a bulk-cover point). -/
theorem rmid_F_mid (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (∃ p : BulkCover (Is N).D, bulkProj (Is N).D p = y) →
      (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ‖frameExp (Is N).P y (Fval (Is N) y) - F0s (Scales.mt (Is N).P)‖ ≤
        C * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y +
          Scales.mt (Is N).P * ((Is N).P.gs / rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
  obtain ⟨Cb, Nb, hCb⟩ := bt_beta_bound hI hF
  obtain ⟨Cg, Ng, hCg⟩ := hF_grad_sharp hI
  obtain ⟨K, hK0, hK⟩ := rfd_starS_bound
  obtain ⟨Ne, hεs⟩ := bt_eps_small hI 1 one_pos
  obtain ⟨R₁, hR₁, hRe⟩ := hI.R_eq
  refine ⟨|Cb| + 4 * K * |Cg|, max (max Nb Ng) Ne, fun N hN y hp hy => ?_⟩
  have hNb : Nb ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNg : Ng ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  have hLT := (Is N).P.LT_pos
  have hRs := hI.R_small N
  have hRpos : 0 ≤ (Is N).P.R := by rw [hRe N]; exact mul_nonneg hR₁.le (Is N).P.gs_pos.le
  obtain ⟨p, rfl⟩ := hp
  set y := bulkProj (Is N).D p with hyd
  have hy64 : (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := hy
  have hrpos : 0 < rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := by linarith
  obtain ⟨hε0, hε1, -⟩ := hεs N hNe
  have hlog : 0 ≤ Real.log (1 / Scales.ε (Is N).P) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hε0]; linarith
  have hmt := mt_pos (Is N).P
  have hLb : 0 < Scales.Lb (Is N).P := by
    unfold Scales.Lb
    have := (Is N).P.L2_pos; have := (Is N).P.L3_pos
    positivity
  have hϱ : 0 < varrho (Is N).P y := lt_min hrpos hLb
  -- decomposition
  have hdec : frameExp (Is N).P y (Fval (Is N) y) - F0s (Scales.mt (Is N).P) =
      betaStd (Is N) y - ∑ F : Fin 4, starS F (fun a => dH (hFi (Is N).P F) y (frameVec (Is N).P y a)) := by
    rw [bt_frameExp_Fval (Is N) p]; abel
  rw [hdec]
  refine (norm_sub_le _ _).trans ?_
  -- beta
  have hβ := hCb N hNb y hy64 [] (by simp)
  simp only [efdIter, List.length_nil, pow_zero, mul_one] at hβ
  have hβ' : ‖betaStd (Is N) y‖ ≤ |Cb| * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
    refine hβ.trans ?_
    have h0 : 0 ≤ Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :=
      mul_nonneg hmt.le (mul_nonneg hε0.le hlog)
    nlinarith [le_abs_self Cb]
  -- potentials
  have hu : ∀ F : Fin 4, ‖(fun a => dH (hFi (Is N).P F) y (frameVec (Is N).P y a))‖ ≤
      |Cg| * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y) := by
    intro F
    have hB : 0 ≤ |Cg| * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y) := by
      have := (Is N).P.gs_pos
      positivity
    refine (pi_norm_le_iff_of_nonneg hB).2 fun a => ?_
    have h := hCg N hNg F (varrho (Is N).P y) y hϱ (min_le_right _ _) (fun pl _ =>
      (min_le_left _ _).trans (rmin_le_rPlane _ _ _ pl y)) a
    have e : efd (Is N).P a (hFi (Is N).P F) y = dH (hFi (Is N).P F) y (frameVec (Is N).P y a) := rfl
    rw [e] at h
    refine h.trans ?_
    have e2 : ((Is N).P.gs / varrho (Is N).P y + Scales.ε (Is N).P) * (varrho (Is N).P y)⁻¹ =
        (Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y := by
      field_simp
    rw [mul_assoc, e2]
    have h0 : 0 ≤ (Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y := by
      have := (Is N).P.gs_pos
      positivity
    nlinarith [le_abs_self Cg]
  have hS : ‖∑ F : Fin 4, starS F (fun a => dH (hFi (Is N).P F) y (frameVec (Is N).P y a))‖ ≤
      4 * K * (|Cg| * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y)) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ F ∈ (Finset.univ : Finset (Fin 4)), ‖starS F (fun a => dH (hFi (Is N).P F) y (frameVec (Is N).P y a))‖ ≤
        K * (|Cg| * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y)) :=
      fun F _ => (hK F _).trans (mul_le_mul_of_nonneg_left (hu F) hK0)
    refine (Finset.sum_le_sum this).trans ?_
    simp
    nlinarith [hK0]
  have hgs := (Is N).P.gs_pos
  have hterm : 0 ≤ Scales.mt (Is N).P * ((Is N).P.gs / rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y) := by positivity
  have hpot : 0 ≤ (Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y := by positivity
  have hEL : 0 ≤ Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) :=
    mul_nonneg hmt.le (mul_nonneg hε0.le hlog)
  calc _ ≤ |Cb| * (Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) +
        4 * K * (|Cg| * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y)) :=
        add_le_add hβ' hS
    _ ≤ _ := by
      have hCb0 := abs_nonneg Cb
      have hCg0 := abs_nonneg Cg
      nlinarith [mul_nonneg hCb0 hterm, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK0) hCg0,
        mul_nonneg hCb0 hEL, mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hK0) hCg0) hpot]

/-- **Frame bound of the curvature on `2R ≤ r_min ≤ L_T/4`**: `‖F_frame − F₀s‖ ≤ C(g_s/r² + m̃)`. -/
theorem rmid_F_frame (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), 0 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N → ∀ p : BulkCover (Is N).D,
      2 * (Is N).P.R ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) →
      rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) ≤ (Is N).P.LT / 4 →
      ‖frameExp (Is N).P (bulkProj (Is N).D p) (Fval (Is N) (bulkProj (Is N).D p)) - F0s (Scales.mt (Is N).P)‖ ≤
        C * ((Is N).P.gs / (rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p)) ^ 2 + Scales.mt (Is N).P) := by
  obtain ⟨Cn, Nn, hCn0, hCn⟩ := bt_beta_near hI hF
  obtain ⟨CF, NF, hCF⟩ := rmid_F_mid hI hF
  obtain ⟨Ne, hεs⟩ := bt_eps_small hI (1 / 4) (by norm_num)
  refine ⟨Cn + 3 * |CF|, max (max Nn NF) Ne, by positivity, fun N hN p h2R hr4 => ?_⟩
  have hNn : Nn ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNF : NF ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  have hF1 := hCF N hNF
  have hCn1 := hCn N hNn p
  set r := rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT (bulkProj (Is N).D p) with hr
  have hRpos := (Is N).P.R_pos
  have hgs := (Is N).P.gs_pos
  have hLT := (Is N).P.LT_pos
  have hmt := mt_pos (Is N).P
  have hr0 : 0 < r := by linarith
  have hX : 0 ≤ (Is N).P.gs / r ^ 2 + Scales.mt (Is N).P := by positivity
  by_cases h64 : r ≤ (Is N).P.LT / 64
  · refine (hCn1 hr0 h64).trans ?_
    nlinarith [mul_nonneg (abs_nonneg CF) hX]
  · push_neg at h64
    have hF2 := hF1 (bulkProj (Is N).D p) ⟨p, rfl⟩ h64.le
    obtain ⟨hε0, hε3, hεδ⟩ := hεs N hNe
    have hlog : 0 ≤ Real.log (1 / Scales.ε (Is N).P) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hε0]; linarith
    have hLb := lb_ge_LT (Is N).P
    have hϱ : varrho (Is N).P (bulkProj (Is N).D p) = r := by
      unfold varrho
      exact min_eq_left (by linarith)
    rw [hϱ] at hF2
    have hε : Scales.ε (Is N).P = (Is N).P.gs / (Is N).P.LT := rfl
    have hgsr : (Is N).P.gs ≤ r := by
      have := rfm_two_gs_lt_R (Is N); linarith
    have e1 : Scales.ε (Is N).P / r ≤ (Is N).P.gs / r ^ 2 := by
      rw [hε, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have : r * (Is N).P.LT ≥ r * r := by nlinarith
      nlinarith [mul_pos hgs hr0]
    have e2 : Scales.mt (Is N).P * ((Is N).P.gs / r) ≤ Scales.mt (Is N).P := by
      have : (Is N).P.gs / r ≤ 1 := (div_le_one hr0).2 hgsr
      nlinarith
    have e3 : Scales.mt (Is N).P * (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤ Scales.mt (Is N).P := by
      nlinarith
    have hE0 : 0 ≤ (Is N).P.gs / r ^ 2 + Scales.ε (Is N).P / r + Scales.mt (Is N).P *
        ((Is N).P.gs / r + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) := by
      have : 0 ≤ Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P) := mul_nonneg hε0.le hlog
      positivity
    have hE : (Is N).P.gs / r ^ 2 + Scales.ε (Is N).P / r + Scales.mt (Is N).P *
        ((Is N).P.gs / r + Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P)) ≤
        3 * ((Is N).P.gs / r ^ 2 + Scales.mt (Is N).P) := by
      nlinarith [mul_add (Scales.mt (Is N).P) ((Is N).P.gs / r) (Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))]
    have h5 := mul_le_mul_of_nonneg_left hE (abs_nonneg CF)
    have h6 := mul_nonneg (sub_nonneg.2 (le_abs_self CF)) hE0
    nlinarith [mul_nonneg hCn0 hX, mul_nonneg (abs_nonneg CF) hX]

end Approx
end EinsteinSmallDiameter
