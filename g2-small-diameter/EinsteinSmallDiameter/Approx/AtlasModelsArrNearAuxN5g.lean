import EinsteinSmallDiameter.Approx.AtlasModelsArrNearAuxN5f
import EinsteinSmallDiameter.Approx.Gauge8ExtLeavesODE

/-!
# `arrN_theta`, part g: the transition `κ = Ψ̂⁻¹ ∘ abxBase` and its jets

* `n5psiInv`: an explicit inverse of the frame-normalised chart `Ψ̂ = psiHat P Fm n₀` (`n5_psiHat_psiInv`).
* `n5_kappa_ode`: `Dκ(q) = Σ_c (abxLam_c q) ⊗ vD(κ q, c)` (`abx_base_coframe`, `coframe_dual`).
* `n5_kappa_jets`: `‖Dⁱκ‖ ≤ Cκ ρ` (`1 ≤ i ≤ 3`) where `‖q‖ ≤ 1`, `m̃ρ ≤ 1/4`, `m̃‖κ‖ ≤ 1/4`
  (`ODEAux1.main_aux` for `Θ = ρ⁻¹κ`, `vD` affine with linear part `≤ 4m̃`).
-/

open scoped ContDiff Manifold ENNReal NNReal Topology
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace ArrNearN5

open Construction Construction.PrequantumCert Existence Nil Curv RminLip BulkTorsion ChartNorm EndDefs GaugeExtX
open GaugeExtX.JFAux GaugeExtX.CoefAux2a Curv.CD

/-- The inverse of `Ψ̂ = psiHat P Fm n₀` in closed form. -/
noncomputable def n5psiInv (P : Params) (Fm : Fam) (n₀ : E3) (z : E6) : NX :=
  (WithLp.toLp 2 ![P.LT * ((psiE Fm z 0 - n₀ 0) - n₀ 1 * (psiE Fm z 2 - n₀ 2)), P.L2 * (psiE Fm z 1 - n₀ 1),
      P.L3 * (psiE Fm z 2 - n₀ 2)],
    WithLp.toLp 2 ![P.L2 * psiE Fm z 3, P.L3 * psiE Fm z 4,
      P.LT * (psiE Fm z 5 - psiE Fm z 1 * psiE Fm z 4 - psiE Fm z 2 * psiE Fm z 3)])

theorem n5_psiHat_psiInv (P : Params) (Fm : Fam) (n₀ : E3) (z : E6) :
    psiHat P Fm n₀ (n5psiInv P Fm n₀ z) = z := by
  have h2 := P.L2_pos.ne'
  have h3 := P.L3_pos.ne'
  have hT := P.LT_pos.ne'
  set w := psiE Fm z with hw
  have hpc : prodChart ((nxPt P n₀ (n5psiInv P Fm n₀ z)).1 0) ((nxPt P n₀ (n5psiInv P Fm n₀ z)).1 1)
      ((nxPt P n₀ (n5psiInv P Fm n₀ z)).1 2) ((nxPt P n₀ (n5psiInv P Fm n₀ z)).2 0 / P.L2)
      ((nxPt P n₀ (n5psiInv P Fm n₀ z)).2 1 / P.L3) ((nxPt P n₀ (n5psiInv P Fm n₀ z)).2 2 / P.LT) =
      toE6.symm w := by
    simp only [prodChart, nxPt, n5psiInv, nMulL, lamScale]
    ext <;> simp [← hw] <;> field_simp <;> ring
  have hpsi : toE6.symm w = (Phi Fm)⁻¹ (toE6.symm z) := by
    rw [hw]; unfold psiE; simp
  simp only [psiHat, npd6C, chartF]
  rw [hpc, hpsi]
  simp

theorem n5_psiInv_contDiff (P : Params) (Fm : Fam) (n₀ : E3) : ContDiff ℝ ∞ (n5psiInv P Fm n₀) := by
  have hc : ∀ i : Fin 6, ContDiff ℝ ∞ (fun z => psiE Fm z i) := fun i =>
    (EuclideanSpace.proj i : E6 →L[ℝ] ℝ).contDiff.comp (contDiff_psiE Fm)
  have h1 : ContDiff ℝ ∞ (fun z => (WithLp.toLp 2 ![P.LT * ((psiE Fm z 0 - n₀ 0) - n₀ 1 * (psiE Fm z 2 - n₀ 2)),
      P.L2 * (psiE Fm z 1 - n₀ 1), P.L3 * (psiE Fm z 2 - n₀ 2)] : E3)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
    refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · exact contDiff_const.mul (((hc 0).sub contDiff_const).sub (contDiff_const.mul ((hc 2).sub contDiff_const)))
    · exact contDiff_const.mul ((hc 1).sub contDiff_const)
    · exact contDiff_const.mul ((hc 2).sub contDiff_const)
  have h2 : ContDiff ℝ ∞ (fun z => (WithLp.toLp 2 ![P.L2 * psiE Fm z 3, P.L3 * psiE Fm z 4,
      P.LT * (psiE Fm z 5 - psiE Fm z 1 * psiE Fm z 4 - psiE Fm z 2 * psiE Fm z 3)] : E3)) := by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp ?_
    refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · exact contDiff_const.mul (hc 3)
    · exact contDiff_const.mul (hc 4)
    · exact contDiff_const.mul (((hc 5).sub ((hc 1).mul (hc 4))).sub ((hc 2).mul (hc 3)))
  exact h1.prodMk h2

/-- The coframe row `c` of the bulk chart, `q ↦ e^{c+1} ∘ abxLam ρ q`. -/
noncomputable def n5Lam (P : Params) (ρ : ℝ) (c : Fin 6) (q : E7) : E7 →L[ℝ] ℝ :=
  (E7.coord c.succ : E7 →L[ℝ] ℝ).comp (abxLam P ρ q)

/-- **The ODE of the transition** `κ = Ψ̂⁻¹ ∘ abxBase`. -/
theorem n5_kappa_ode (P : Params) (Fm : Fam) (n₀ : E3) (ρ : ℝ) (u : E6) (q : E7) :
    fderiv ℝ (fun q => n5psiInv P Fm n₀ (abxBase P ρ u q)) q =
      ∑ c : Fin 6, (n5Lam P ρ c q).smulRight (DJet.vD P Fm (n5psiInv P Fm n₀ (abxBase P ρ u q)) c) := by
  set κ := fun q => n5psiInv P Fm n₀ (abxBase P ρ u q) with hκ
  have hκd : DifferentiableAt ℝ κ q :=
    ((n5_psiInv_contDiff P Fm n₀).comp (abx_base_contDiff P ρ u)).differentiable (by simp) q
  have hψd : DifferentiableAt ℝ (psiHat P Fm n₀) (κ q) :=
    (contDiff_psiHat P Fm n₀).differentiable (by simp) _
  have hcomp : psiHat P Fm n₀ ∘ κ = abxBase P ρ u := by
    funext q'; exact n5_psiHat_psiInv P Fm n₀ _
  ext w : 1
  set x := fderiv ℝ κ q w with hx
  have hch : ∀ c, chartCoframe P Fm n₀ c (κ q) x = n5Lam P ρ c q w := by
    intro c
    unfold chartCoframe
    rw [ContinuousLinearMap.comp_apply]
    have e1 : fderiv ℝ (psiHat P Fm n₀) (κ q) x = fderiv ℝ (abxBase P ρ u) q w := by
      rw [← hcomp, fderiv_comp q hψd hκd]; rfl
    have e2 : psiHat P Fm n₀ (κ q) = abxBase P ρ u q := n5_psiHat_psiInv P Fm n₀ _
    rw [e1, e2, abx_base_coframe, n5Lam, ContinuousLinearMap.comp_apply, abxLam_coord]
  have hdual := (DJet.coframe_dual P Fm n₀ (κ q)).2 x
  rw [ContinuousLinearMap.sum_apply]
  simp only [ContinuousLinearMap.smulRight_apply]
  rw [← hdual]
  exact Finset.sum_congr rfl fun c _ => by rw [hch c]

/-- The linear part of the dual frame `v0`. -/
noncomputable def n5Lv0 (P : Params) (k : Fin 6) : NX →L[ℝ] NX :=
  match k with
  | 0 => 0
  | 1 => (-2 * Scales.mt P) • (pr2 1).smulRight (((0 : E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : NX)
  | 2 => (2 * Scales.mt P) • (pr1 1).smulRight ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : E3)) : NX) +
      (-2 * Scales.mt P) • (pr2 0).smulRight (((0 : E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : NX)
  | 3 => 0
  | 4 => (2 * Scales.mt P) • (pr2 0).smulRight ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : E3)) : NX)
  | 5 => 0

theorem n5_v0_affine (P : Params) (k : Fin 6) (ξ : NX) : DJet.v0 P ξ k = DJet.v0 P 0 k + n5Lv0 P k ξ := by
  fin_cases k <;> ext i <;> fin_cases i <;> simp [DJet.v0, n5Lv0, pr1_apply, pr2_apply] <;> ring

theorem n5_single_norm (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : E3)‖ = 1 := by simp

theorem n5_smul_sr_norm (c : ℝ) (f : NX →L[ℝ] ℝ) (v : NX) (hf : ‖f‖ ≤ 1) (hv : ‖v‖ = 1) :
    ‖c • f.smulRight v‖ ≤ |c| := by
  rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply, hv, mul_one]
  exact mul_le_of_le_one_right (abs_nonneg c) hf

theorem n5_Lv0_norm (P : Params) (hm : 0 ≤ Scales.mt P) (k : Fin 6) : ‖n5Lv0 P k‖ ≤ 4 * Scales.mt P := by
  have hv1 : ‖(((0 : E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : NX)‖ = 1 := by
    rw [Prod.norm_def]; simp
  have hv2 : ‖((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : E3)) : NX)‖ = 1 := by
    rw [Prod.norm_def]; simp
  have ha1 : |(-2 * Scales.mt P)| = 2 * Scales.mt P := by rw [abs_of_nonpos (by linarith)]; ring
  have ha2 : |(2 * Scales.mt P)| = 2 * Scales.mt P := abs_of_nonneg (by linarith)
  fin_cases k
  · simp [n5Lv0]; positivity
  · have := n5_smul_sr_norm (-2 * Scales.mt P) (pr2 1) _ (norm_pr2_le 1) hv1
    show ‖(-2 * Scales.mt P) • (pr2 1).smulRight (((0 : E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : NX)‖ ≤ _
    linarith
  · have h1 := n5_smul_sr_norm (2 * Scales.mt P) (pr1 1) _ (norm_pr1_le 1) hv2
    have h2 := n5_smul_sr_norm (-2 * Scales.mt P) (pr2 0) _ (norm_pr2_le 0) hv1
    show ‖(2 * Scales.mt P) • (pr1 1).smulRight ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : E3)) : NX) +
      (-2 * Scales.mt P) • (pr2 0).smulRight (((0 : E3), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) : NX)‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    linarith
  · simp [n5Lv0]; positivity
  · have := n5_smul_sr_norm (2 * Scales.mt P) (pr2 0) _ (norm_pr2_le 0) hv2
    show ‖(2 * Scales.mt P) • (pr2 0).smulRight ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (0 : E3)) : NX)‖ ≤ _
    linarith
  · simp [n5Lv0]; positivity

theorem n5_v0_zero_norm (P : Params) (k : Fin 6) : ‖DJet.v0 P 0 k‖ ≤ 1 := by
  fin_cases k <;> simp [DJet.v0, Prod.norm_def]

/-- The linear part of `vD c`. -/
noncomputable def n5LvD (P : Params) (Fm : Fam) (c : Fin 6) : NX →L[ℝ] NX :=
  BulkTorsion.psiSign Fm c • n5Lv0 P (BulkTorsion.psiPerm Fm c)

theorem n5_psiSign_abs (Fm : Fam) (c : Fin 6) : |BulkTorsion.psiSign Fm c| = 1 := by
  cases Fm <;> fin_cases c <;> simp [BulkTorsion.psiSign]

theorem n5_vD_affine (P : Params) (Fm : Fam) (c : Fin 6) (ξ : NX) :
    DJet.vD P Fm ξ c = DJet.vD P Fm 0 c + n5LvD P Fm c ξ := by
  unfold DJet.vD n5LvD
  rw [n5_v0_affine P _ ξ, smul_add, ContinuousLinearMap.smul_apply]

theorem n5_vD_bound (P : Params) (hm : 0 ≤ Scales.mt P) (Fm : Fam) (c : Fin 6) (ξ : NX)
    (hξ : Scales.mt P * ‖ξ‖ ≤ 1 / 4) : ‖DJet.vD P Fm ξ c‖ ≤ 2 := by
  rw [n5_vD_affine]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖DJet.vD P Fm 0 c‖ ≤ 1 := by
    unfold DJet.vD; rw [norm_smul, Real.norm_eq_abs, n5_psiSign_abs, one_mul]; exact n5_v0_zero_norm P _
  have h2 : ‖n5LvD P Fm c ξ‖ ≤ 4 * Scales.mt P * ‖ξ‖ := by
    unfold n5LvD
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, n5_psiSign_abs, one_mul]
    exact ((n5Lv0 P _).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (n5_Lv0_norm P hm _) (norm_nonneg _))
  nlinarith

theorem n5_LvD_norm (P : Params) (hm : 0 ≤ Scales.mt P) (Fm : Fam) (c : Fin 6) :
    ‖n5LvD P Fm c‖ ≤ 4 * Scales.mt P := by
  unfold n5LvD
  rw [norm_smul, Real.norm_eq_abs, n5_psiSign_abs, one_mul]
  exact n5_Lv0_norm P hm _

theorem n5_coord_norm (i : Fin 7) : ‖(E7.coord i : E7 →L[ℝ] ℝ)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul, Real.norm_eq_abs]; exact cn_abs_coord_le i p

set_option maxHeartbeats 800000 in
/-- **Jets of the transition** `κ = Ψ̂⁻¹ ∘ abxBase ρ u`: `‖Dⁱκ‖ ≤ Cκ ρ`, `1 ≤ i ≤ 3`. -/
theorem n5_kappa_jets : ∃ Cκ : ℝ, 0 ≤ Cκ ∧ ∀ (P : Params) (Fm : Fam) (n₀ : E3) (ρ : ℝ) (u : E6) (U : Set E7),
    0 < ρ → Scales.mt P * ρ ≤ 1 / 4 → IsOpen U → (∀ q ∈ U, ‖q‖ ≤ 1) →
    (∀ q ∈ U, Scales.mt P * ‖n5psiInv P Fm n₀ (abxBase P ρ u q)‖ ≤ 1 / 4) →
    ∀ i : ℕ, 1 ≤ i → i ≤ 3 → ∀ q ∈ U,
      ‖iteratedFDeriv ℝ i (fun q => n5psiInv P Fm n₀ (abxBase P ρ u q)) q‖ ≤ Cκ * ρ := by
  refine ⟨ODEAux1.Bseq 18 (1 / 2) 3, ODEAux1.Bseq_nonneg _ _ _, ?_⟩
  intro P Fm n₀ ρ u U hρ hmρ hU hq1 hκb i hi1 hi3 q hq
  have hm := abx_mt_nonneg P
  set κ := fun q => n5psiInv P Fm n₀ (abxBase P ρ u q) with hκ
  have hκc : ContDiff ℝ ∞ κ := (n5_psiInv_contDiff P Fm n₀).comp (abx_base_contDiff P ρ u)
  set Θ : E7 → NX := fun q => ρ⁻¹ • κ q with hΘ
  have hΘc : ContDiff ℝ ∞ Θ := hκc.const_smul ρ⁻¹
  set p : Fin 6 → E7 → (E7 →L[ℝ] ℝ) := fun c q => (2 * ρ⁻¹) • n5Lam P ρ c q with hp
  set w : Fin 6 → NX := fun c => (1 / 2 : ℝ) • DJet.vD P Fm 0 c with hw
  set M : Fin 6 → NX →L[ℝ] NX := fun c => (ρ / 2) • n5LvD P Fm c with hM
  -- the coordinate rows as a fixed linear map of `ρ⁻¹ abxLam`
  have hpL : ∀ c, p c = fun q => (ContinuousLinearMap.compL ℝ E7 E7 ℝ ((2 : ℝ) • (E7.coord c.succ : E7 →L[ℝ] ℝ)))
      (ρ⁻¹ • abxLam P ρ q) := by
    intro c; funext q'
    ext v
    simp only [hp, n5Lam, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply, smul_eq_mul, map_smul]
    ring
  have hpc : ∀ c, ContDiff ℝ ∞ (p c) := by
    intro c; rw [hpL c]
    exact (ContinuousLinearMap.compL ℝ E7 E7 ℝ ((2 : ℝ) • (E7.coord c.succ : E7 →L[ℝ] ℝ))).contDiff.comp
      ((abxLam_contDiff P ρ).const_smul ρ⁻¹)
  have hD : ∀ ξ ∈ U, fderiv ℝ Θ ξ = ∑ c : Fin 6, (p c ξ).smulRight (w c + M c (Θ ξ)) := by
    intro ξ _
    have hκd : DifferentiableAt ℝ κ ξ := hκc.differentiable (by simp) ξ
    rw [show Θ = fun q => ρ⁻¹ • κ q from rfl, fderiv_fun_const_smul hκd, hκ, n5_kappa_ode, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ext v : 1
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply, hp, hw, hM, hΘ]
    rw [n5_vD_affine P Fm c (n5psiInv P Fm n₀ (abxBase P ρ u ξ))]
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_add, smul_smul, smul_eq_mul]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    congr 1 <;> congr 1 <;> field_simp
  have hwb : ∀ c, ∀ ξ ∈ U, ‖w c + M c (Θ ξ)‖ ≤ 1 := by
    intro c ξ hξ
    have e : w c + M c (Θ ξ) = (1 / 2 : ℝ) • DJet.vD P Fm (κ ξ) c := by
      rw [n5_vD_affine P Fm c (κ ξ)]
      simp only [hw, hM, hΘ, ContinuousLinearMap.smul_apply, map_smul, smul_smul, smul_add]
      congr 2
      field_simp
    rw [e, norm_smul, Real.norm_eq_abs]
    have := n5_vD_bound P hm Fm c (κ ξ) (hκb ξ hξ)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hMb : ∀ c, ‖M c‖ ≤ (1 / 2) / 1 := by
    intro c
    simp only [hM]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have := n5_LvD_norm P hm Fm c
    nlinarith
  have hpb : ∀ c, ∀ m ≤ 2, ∀ ξ ∈ U, ‖iteratedFDeriv ℝ m (p c) ξ‖ ≤ 18 * (1 : ℝ) ^ (-(m : ℤ)) := by
    intro c m hm2 ξ hξ
    rw [one_zpow, mul_one, hpL c]
    have hl := cvr_lamh_jets P hρ (by linarith) (hq1 ξ hξ)
    set A := ContinuousLinearMap.compL ℝ E7 E7 ℝ ((2 : ℝ) • (E7.coord c.succ : E7 →L[ℝ] ℝ)) with hA
    have h2c : ‖(2 : ℝ) • (E7.coord c.succ : E7 →L[ℝ] ℝ)‖ ≤ 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have := n5_coord_norm c.succ
      linarith
    have hAn : ‖A‖ ≤ 2 := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
      rw [hA, ContinuousLinearMap.compL_apply]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      gcongr
    have hfc : ContDiff ℝ ∞ (fun q => ρ⁻¹ • abxLam P ρ q) := (abxLam_contDiff P ρ).const_smul ρ⁻¹
    have e : (fun q => A (ρ⁻¹ • abxLam P ρ q)) = A ∘ (fun q => ρ⁻¹ • abxLam P ρ q) := rfl
    rw [e, A.iteratedFDeriv_comp_left hfc.contDiffAt (by exact_mod_cast le_top)]
    refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
    have hjm : ‖iteratedFDeriv ℝ m (fun q => ρ⁻¹ • abxLam P ρ q) ξ‖ ≤ 9 := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; rw [norm_iteratedFDeriv_zero]; exact hl.1
      · exact (hl.2 m h0 (by omega)).trans (by norm_num)
    calc ‖A‖ * ‖iteratedFDeriv ℝ m (fun q => ρ⁻¹ • abxLam P ρ q) ξ‖ ≤ 2 * 9 := by gcongr
      _ = 18 := by norm_num
  have hmain := ODEAux1.main_aux 2 18 (1 / 2) (by norm_num) (by norm_num) Θ p w M U 1 hU one_pos
    hΘc.contDiffOn (fun c => (hpc c).contDiffOn) hD hwb hMb hpb 3 le_rfl i hi1 hi3 q hq
  rw [one_zpow, mul_one] at hmain
  have hκe : κ = fun q => ρ • Θ q := by
    funext q'; simp only [hΘ, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
  rw [hκe, iteratedFDeriv_const_smul_apply' (hΘc.contDiffAt.of_le (by exact_mod_cast le_top)), norm_smul,
    Real.norm_eq_abs, abs_of_pos hρ]
  calc ρ * ‖iteratedFDeriv ℝ i Θ q‖ ≤ ρ * ODEAux1.Bseq 18 (1 / 2) 3 := by gcongr
    _ = ODEAux1.Bseq 18 (1 / 2) 3 * ρ := by ring

end ArrNearN5
end Approx
end EinsteinSmallDiameter
