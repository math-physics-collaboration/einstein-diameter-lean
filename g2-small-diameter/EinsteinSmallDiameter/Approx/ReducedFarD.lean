import EinsteinSmallDiameter.Approx.ReducedFarKb
import EinsteinSmallDiameter.Approx.BulkTorsion
import EinsteinSmallDiameter.Approx.BulkTorsionReduce
import EinsteinSmallDiameter.Approx.CFBound

/-!
# `kdf_F_frame`

`‖F_frame − F₀s‖ ≤ C(g_s/ϱ² + ε/ϱ + m̃(g_s/r + ε log(1/ε)))` on `{r_min ≥ L_T/4}`, from `bt_frameExp_Fval`,
`bt_beta_bound` and `hF_grad_sharp`.
-/

open scoped ContDiff Manifold NNReal ENNReal Topology
open Filter

namespace EinsteinSmallDiameter
namespace Approx
open Construction Existence Nil BulkTorsion Curv

variable {Is : ℕ → ConstructionInput}

/-- Every `y ∈ H` with `R < r_min(y)` lies under a point of the bulk cover. -/
theorem rfd_lift (I : ConstructionInput) (y : H) (hy : I.P.R < rmin I.P.L2 I.P.L3 I.P.LT y)
    (hR : 0 ≤ I.P.R) : ∃ p : BulkCover I.D, bulkProj I.D p = y := by
  have hpos : 0 < rmin I.P.L2 I.P.L3 I.P.LT y := lt_of_le_of_lt hR hy
  have hm : y ∈ (HcircOpens : Set H) := (rmin_pos_iff I.P.L2_pos I.P.L3_pos I.P.LT_pos y).1 hpos
  obtain ⟨p0, hp0⟩ := I.D.proj_surjective ⟨y, hm⟩
  have hp : p0 ∈ (bulkCoverOpens I.D : Set I.D.P) := by
    show I.P.R < rTot I.D p0
    unfold rTot
    rw [hp0]; exact hy
  exact ⟨⟨p0, hp⟩, by unfold bulkProj; show ((I.D.proj p0 : HcircOpens) : H) = y; rw [hp0]⟩

/-- `‖starS F u‖ ≤ K‖u‖`. -/
theorem rfd_starS_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : Fin 4) (u : Fin 6 → ℝ), ‖starS F u‖ ≤ K * ‖u‖ := by
  have per : ∀ F : Fin 4, ∃ K : ℝ, 0 ≤ K ∧ ∀ u : Fin 6 → ℝ, ‖starS F u‖ ≤ K * ‖u‖ := by
    intro F
    set K := |sgF F| * (‖e2s (trI F 1).succ (trI F 2).succ‖ + ‖e2s (trI F 2).succ (trI F 0).succ‖ +
      ‖e2s (trI F 0).succ (trI F 1).succ‖) with hK
    refine ⟨K, by positivity, fun u => ?_⟩
    unfold starS
    have hu : ∀ i, |u i| ≤ ‖u‖ := fun i => by
      have := norm_le_pi_norm u i
      rwa [Real.norm_eq_abs] at this
    refine (norm_smul _ _).trans_le ?_
    rw [Real.norm_eq_abs, hK, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (norm_add₃_le).trans ?_
    simp only [norm_smul, Real.norm_eq_abs]
    have h0 := hu (trI F 0); have h1 := hu (trI F 1); have h2 := hu (trI F 2)
    nlinarith [mul_le_mul_of_nonneg_right h0 (norm_nonneg (e2s (trI F 1).succ (trI F 2).succ)),
      mul_le_mul_of_nonneg_right h1 (norm_nonneg (e2s (trI F 2).succ (trI F 0).succ)),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg (e2s (trI F 0).succ (trI F 1).succ))]
  choose K hK0 hK using per
  refine ⟨∑ F, K F, Finset.sum_nonneg fun F _ => hK0 F, fun F u => ?_⟩
  refine (hK F u).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := K) (fun F _ => hK0 F) (Finset.mem_univ F))
    (norm_nonneg _)

/-- **`kdf_F_frame`.** -/
theorem rfd_F_frame (hI : FamilyScales Is) (hF : ∀ N, HasPaperCurvature (Is N)) :
    ∃ (C N₀ : ℝ), ∀ N : ℕ, N₀ ≤ N → ∀ y : H, (Is N).P.LT / 4 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y →
      ‖frameExp (Is N).P y (Fval (Is N) y) - F0s (Scales.mt (Is N).P)‖ ≤
        C * ((Is N).P.gs / varrho (Is N).P y ^ 2 + Scales.ε (Is N).P / varrho (Is N).P y +
          Scales.mt (Is N).P * ((Is N).P.gs / rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y +
            Scales.ε (Is N).P * Real.log (1 / Scales.ε (Is N).P))) := by
  obtain ⟨Cb, Nb, hCb⟩ := bt_beta_bound hI hF
  obtain ⟨Cg, Ng, hCg⟩ := hF_grad_sharp hI
  obtain ⟨K, hK0, hK⟩ := rfd_starS_bound
  obtain ⟨Ne, hεs⟩ := bt_eps_small hI 1 one_pos
  obtain ⟨R₁, hR₁, hRe⟩ := hI.R_eq
  refine ⟨|Cb| + 4 * K * |Cg|, max (max Nb Ng) Ne, fun N hN y hy => ?_⟩
  have hNb : Nb ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have hNg : Ng ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have hNe : Ne ≤ N := (le_max_right _ _).trans hN
  have hLT := (Is N).P.LT_pos
  have hRs := hI.R_small N
  have hRpos : 0 ≤ (Is N).P.R := by rw [hRe N]; exact mul_nonneg hR₁.le (Is N).P.gs_pos.le
  have hlift := rfd_lift (Is N) y (by linarith) hRpos
  obtain ⟨p, rfl⟩ := hlift
  set y := bulkProj (Is N).D p with hyd
  have hy64 : (Is N).P.LT / 64 ≤ rmin (Is N).P.L2 (Is N).P.L3 (Is N).P.LT y := by linarith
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

end Approx
end EinsteinSmallDiameter
