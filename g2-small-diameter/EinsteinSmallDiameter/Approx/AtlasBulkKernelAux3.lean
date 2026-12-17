import EinsteinSmallDiameter.Approx.AtlasBulkKernelAux1
import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux9

/-!
# Bulk kernel clause, auxiliary 3: the affine coframe `abxLam`

Norm bounds for `abxLam P s q` and its derivative, and `D² abxLam = 0` (it is affine in `q`).
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

/-- A vector of `ℝ⁷` with `0`-th coordinate `0` and the other six of size `≤ c` has norm `≤ 3c`. -/
theorem abk_vec_bound (x : E7) {c : ℝ} (hc : 0 ≤ c) (h0 : E7.coord 0 x = 0)
    (h : ∀ j : Fin 6, |E7.coord j.succ x| ≤ c) : ‖x‖ ≤ 3 * c := by
  have h1 := E7.norm_sq_eq x
  rw [Fin.sum_univ_succ, h0] at h1
  have h2 : ∀ j : Fin 6, E7.coord j.succ x * E7.coord j.succ x ≤ c ^ 2 := fun j => by
    have := h j
    nlinarith [abs_nonneg (E7.coord j.succ x), sq_abs (E7.coord j.succ x)]
  have h3 : ∑ j : Fin 6, E7.coord j.succ x * E7.coord j.succ x ≤ 6 * c ^ 2 := by
    refine (Finset.sum_le_sum fun j _ => h2 j).trans ?_
    simp
  have h4 : ‖x‖ ^ 2 ≤ (3 * c) ^ 2 := by nlinarith [sq_nonneg c]
  exact le_of_sq_le_sq h4 (by positivity)

theorem abk_lam_coord0 (P : Params) (s : ℝ) (q v : E7) : E7.coord 0 (abxLam P s q v) = 0 := by
  simp only [abxLam, covMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, E7.coord_ofFun,
    Fin.cons_zero]
  rfl

/-- `‖abxLam P s q‖ ≤ 3 |s| (1 + 4 m̃ |s| ‖q‖)`. -/
theorem abk_lam_norm (P : Params) (s : ℝ) (q : E7) :
    ‖abxLam P s q‖ ≤ 3 * (|s| * (1 + 4 * Scales.mt P * |s| * ‖q‖)) := by
  have hL := abx_Ls_nonneg P s (norm_nonneg q)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have := abk_vec_bound (abxLam P s q v) (c := |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) * ‖v‖)
    (by positivity) (abk_lam_coord0 P s q v) (fun j => by
      rw [abxLam_coord]; exact abxE_abs_le P s q v j)
  linarith

theorem abk_lam_fderiv_coord0 (P : Params) (s : ℝ) (q w v : E7) :
    E7.coord 0 (fderiv ℝ (abxLam P s) q w v) = 0 := by
  have hΛd : DifferentiableAt ℝ (abxLam P s) q := ((abxLam_contDiff P s).differentiable (by simp)) q
  have e1 : fderiv ℝ (fun q' => abxLam P s q' v) q w = fderiv ℝ (abxLam P s) q w v := cn_fd_apply hΛd v w
  have hD : HasFDerivAt (fun q' => abxLam P s q' v) (fderiv ℝ (fun q' => abxLam P s q' v) q) q :=
    (((abxLam_contDiff P s).differentiable (by simp)).clm_apply (differentiable_const v) q).hasFDerivAt
  have h1 : HasFDerivAt (fun q' => E7.coord 0 (abxLam P s q' v))
      ((E7.coord 0).comp (fderiv ℝ (fun q' => abxLam P s q' v) q)) q :=
    (E7.coord 0).hasFDerivAt.comp q hD
  have e2 : (fun q' => E7.coord 0 (abxLam P s q' v)) = fun _ => (0 : ℝ) := by
    funext q'; exact abk_lam_coord0 P s q' v
  rw [e2] at h1
  have h2 := congrArg (fun L => L w) (h1.unique (hasFDerivAt_const (0 : ℝ) q))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at h2
  rw [← e1]
  exact h2

/-- `‖D abxLam‖ ≤ 12 m̃ s²`. -/
theorem abk_lam_fderiv_norm (P : Params) (s : ℝ) (q : E7) :
    ‖fderiv ℝ (abxLam P s) q‖ ≤ 12 * (Scales.mt P * s ^ 2) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have h12 : 0 ≤ 12 * (Scales.mt P * s ^ 2) := by positivity
  refine cn_opNorm_le _ h12 fun w => ?_
  refine cn_opNorm_le _ (by positivity) fun v => ?_
  have := abk_vec_bound (fderiv ℝ (abxLam P s) q w v) (c := 4 * (Scales.mt P * s ^ 2) * ‖w‖ * ‖v‖)
    (by positivity) (abk_lam_fderiv_coord0 P s q w v) (fun j => by
      rw [abxLam_fderiv_coord]
      have h := cn_nrm2 (abxTE P 1 s j) w v
      have h2 := abxTE_norm P zero_le_one s j
      rw [one_mul] at h2
      rw [← Real.norm_eq_abs]
      refine h.trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (norm_nonneg w)) (norm_nonneg v)
      linarith)
  linarith

/-- `abxLam` is affine: its derivative does not depend on the point. -/
theorem abk_lam_fderiv_const (P : Params) (s : ℝ) (q : E7) :
    fderiv ℝ (abxLam P s) q = fderiv ℝ (abxLam P s) 0 := by
  refine ContinuousLinearMap.ext fun w => ContinuousLinearMap.ext fun v => ?_
  refine E7.ext fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [abk_lam_fderiv_coord0, abk_lam_fderiv_coord0]
  · rw [abxLam_fderiv_coord, abxLam_fderiv_coord]

theorem abk_lam_fderiv2 (P : Params) (s : ℝ) (q e a b : E7) :
    fderiv ℝ (fderiv ℝ (abxLam P s)) q e a b = 0 := by
  have : fderiv ℝ (abxLam P s) = fun _ => fderiv ℝ (abxLam P s) 0 := funext (abk_lam_fderiv_const P s)
  rw [this, (hasFDerivAt_const (fderiv ℝ (abxLam P s) 0) q).fderiv]
  rfl

end Approx
end EinsteinSmallDiameter
