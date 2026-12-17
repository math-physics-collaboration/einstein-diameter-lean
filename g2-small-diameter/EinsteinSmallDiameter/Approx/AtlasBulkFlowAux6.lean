import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux5
import EinsteinSmallDiameter.Approx.ChartNormFC

/-!
# Bulk atlas, flow auxiliary 6: jets of `g ∘ abxBase` from frame derivatives of `g`

`abxBase P s u` satisfies the frame relation `d(abxBase) = Σ_i (abxE …)_i E_i(abxBase)` (`FrameRel`, `ρ = 1`) with the coframe
`Λ_q v = (0, abxE P (s v16 q)(s v16 v))`, affine in `q`. The frame chain rules `fc1`, `fc2` of `ChartNormFC` (orders `1`, `2`)
then bound the derivatives of order `≤ 2` of `v ↦ g (abxBase P s u v)` by the frame derivatives of `g` of order `≤ 2`
(`abx_comp_jets`). Order `3` would need a third frame chain rule AND third frame derivatives of the curvature components, which are
not in the library.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

local notation "𝓘₇" => 𝓘(ℝ, E7)

/-- The coframe `Λ_q : v ↦ (0, abxE (s v16 q) (s v16 v))` as a continuous linear map `E7 → E7`. -/
noncomputable def abxLam (P : Params) (s : ℝ) (q : E7) : E7 →L[ℝ] E7 :=
  covMap (Fin.cons 0 (fun a : Fin 6 => abxCE 1 s a + abxTE P 1 s a q))

theorem abxLam_coord (P : Params) (s : ℝ) (q v : E7) (j : Fin 6) :
    E7.coord j.succ (abxLam P s q v) = abxE P (s • v16 q) (s • v16 v) j := by
  have h := abx_E_affine P 1 s j q v
  rw [one_mul] at h
  rw [h]
  simp only [abxLam, covMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, E7.coord_ofFun,
    Fin.cons_succ]
  rfl

theorem abxLam_contDiff (P : Params) (s : ℝ) : ContDiff ℝ ∞ (abxLam P s) := by
  rw [contDiff_clm_apply_iff]
  intro v
  have h : ContDiff ℝ ∞ (fun q : E7 => (Fin.cons 0 (fun a : Fin 6 => abxCE 1 s a v + abxTE P 1 s a q v) : Fin 7 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using contDiff_const
    · simp only [Fin.cons_succ]
      exact contDiff_const.add (((ContinuousLinearMap.apply ℝ ℝ v).comp (abxTE P 1 s a)).contDiff)
  have e : (fun q : E7 => abxLam P s q v) =
      fun q : E7 => E7.ofFun (Fin.cons 0 (fun a : Fin 6 => abxCE 1 s a v + abxTE P 1 s a q v) : Fin 7 → ℝ) := by
    funext q
    simp only [abxLam, covMap, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    funext i
    refine Fin.cases ?_ (fun a => ?_) i <;> simp
  rw [e]
  exact (EuclideanSpace.equiv (Fin 7) ℝ).symm.contDiff.comp h

theorem abxLam_fderiv_coord (P : Params) (s : ℝ) (q w v : E7) (j : Fin 6) :
    E7.coord j.succ (fderiv ℝ (abxLam P s) q w v) = abxTE P 1 s j w v := by
  have hΛd : DifferentiableAt ℝ (abxLam P s) q := ((abxLam_contDiff P s).differentiable (by simp)) q
  have e1 : fderiv ℝ (fun q' => abxLam P s q' v) q w = fderiv ℝ (abxLam P s) q w v := cn_fd_apply hΛd v w
  have hD : HasFDerivAt (fun q' => abxLam P s q' v) (fderiv ℝ (fun q' => abxLam P s q' v) q) q :=
    (((abxLam_contDiff P s).differentiable (by simp)).clm_apply (differentiable_const v) q).hasFDerivAt
  have h1 : HasFDerivAt (fun q' => E7.coord j.succ (abxLam P s q' v))
      ((E7.coord j.succ).comp (fderiv ℝ (fun q' => abxLam P s q' v) q)) q :=
    (E7.coord j.succ).hasFDerivAt.comp q hD
  have h2 : HasFDerivAt (fun q' => abxCE 1 s j v + abxTE P 1 s j q' v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (abxTE P 1 s j)) q :=
    (((ContinuousLinearMap.apply ℝ ℝ v).comp (abxTE P 1 s j)).hasFDerivAt).const_add _
  have e2 : (fun q' => E7.coord j.succ (abxLam P s q' v)) = fun q' => abxCE 1 s j v + abxTE P 1 s j q' v := by
    funext q'
    rw [abxLam_coord]
    have := abx_E_affine P 1 s j q' v
    rw [one_mul] at this
    exact this
  rw [e2] at h1
  have := congrArg (fun L => L w) (h1.unique h2)
  simp only [ContinuousLinearMap.comp_apply] at this
  rw [← e1]
  exact this

theorem abx_frameRel (P : Params) (s : ℝ) (u : E6) :
    FrameRel P 1 (abxLam P s) (abxBase P s u) Set.univ := by
  intro q _ v
  have h := abx_vec_frame P (toE6.symm (abxBase P s u q)) (fderiv ℝ (abxBase P s u) q v)
  refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
  rw [one_smul, abxLam_coord, abx_base_coframe]
  rfl

theorem abx_Ls_nonneg (P : Params) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ |s| * (1 + 4 * Scales.mt P * |s| * r) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  exact mul_nonneg (abs_nonneg _) (by
    have := mul_nonneg (mul_nonneg hm (abs_nonneg s)) hr; linarith)

theorem abx_base_contDiff (P : Params) (s : ℝ) (u : E6) : ContDiff ℝ ∞ (abxBase P s u) := by
  have h0 : ContDiff ℝ ∞ (fun w : E6 => abxCFt P w u 1) := (abx_cf_contDiff P u).of_le (by simp)
  exact h0.comp (abx_v16_contDiff.const_smul s)

/-- `|abxE| ≤ |s| (1 + 4 m̃ |s| ‖q‖) ‖v‖`. -/
theorem abxE_abs_le (P : Params) (s : ℝ) (q v : E7) (i : Fin 6) :
    |abxE P (s • v16 q) (s • v16 v) i| ≤ |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) * ‖v‖ := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  rw [abx_E_eq_Bx]
  have hη : ‖s • v16 v‖ ≤ |s| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abx_v16_norm v) (abs_nonneg _)
  have hw : ‖s • v16 q‖ ≤ |s| * ‖q‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (abx_v16_norm q) (abs_nonneg _)
  have h1 : |(s • v16 v) i| ≤ |s| * ‖v‖ := by
    have := PiLp.norm_apply_le (s • v16 v) i
    rw [Real.norm_eq_abs] at this
    exact this.trans hη
  have h2 := abxBx_bound i (s • v16 q) (s • v16 v)
  have h3 : 4 * ‖s • v16 q‖ * ‖s • v16 v‖ ≤ 4 * (|s| * ‖q‖) * (|s| * ‖v‖) :=
    mul_le_mul (by linarith) hη (norm_nonneg _) (by positivity)
  calc _ ≤ |(s • v16 v) i| + |Scales.mt P * abxBx i (s • v16 q) (s • v16 v)| := abs_add_le _ _
    _ ≤ |s| * ‖v‖ + Scales.mt P * (4 * (|s| * ‖q‖) * (|s| * ‖v‖)) := by
        rw [abs_mul, abs_of_nonneg hm]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left (h2.trans h3) hm)
    _ = _ := by ring

/-- **Jets of `g ∘ abxBase` from frame derivatives of `g`** (orders `1`, `2`). On an open set `U` of the chart ball
(`‖q‖ ≤ r`), with `Ls = |s| (1 + 4 m̃ |s| r)`:
`‖D(g∘Y)‖ ≤ 6 Ls M₁`, `‖D²(g∘Y)‖ ≤ 36 Ls² M₂ + 24 m̃ s² M₁`, where `M₁ ≥ ‖E_i g‖`, `M₂ ≥ ‖E_j E_i g‖` along `Y = abxBase`. -/
theorem abx_comp_jets (P : Params) (s : ℝ) (u : E6) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : E6 → V) {U : Set E7} (hU : IsOpen U) {r : ℝ} (hr : ∀ q ∈ U, ‖q‖ ≤ r)
    (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (abxBase P s u q)) {M₁ M₂ : ℝ}
    (h1 : ∀ q ∈ U, ∀ i, ‖DIter P [i] g (abxBase P s u q)‖ ≤ M₁)
    (h2 : ∀ q ∈ U, ∀ i j, ‖DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤ M₂) :
    ContDiffOn ℝ ∞ (fun q => g (abxBase P s u q)) U ∧
      (∀ q ∈ U, ‖iteratedFDeriv ℝ 1 (fun q => g (abxBase P s u q)) q‖ ≤
        6 * (|s| * (1 + 4 * Scales.mt P * |s| * r)) * M₁) ∧
      (∀ q ∈ U, ‖iteratedFDeriv ℝ 2 (fun q => g (abxBase P s u q)) q‖ ≤
        36 * (|s| * (1 + 4 * Scales.mt P * |s| * r)) ^ 2 * M₂ + 24 * (Scales.mt P * s ^ 2) * M₁) := by
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hY := abx_base_contDiff P s u
  have hΛ := abxLam_contDiff P s
  have hrel : FrameRel P 1 (abxLam P s) (abxBase P s u) U := fun q _ v => abx_frameRel P s u q (mem_univ q) v
  have hYd : Differentiable ℝ (abxBase P s u) := hY.differentiable (by simp)
  have hLs : ∀ q ∈ U, 0 ≤ |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) := fun q _ =>
    abx_Ls_nonneg P s (norm_nonneg q)
  have hgY : ∀ q ∈ U, ContDiffAt ℝ ∞ (fun p => g (abxBase P s u p)) q := fun q hq =>
    (hg q hq).comp q hY.contDiffAt
  have hcoord : ∀ q v (i : Fin 6), |E7.coord i.succ ((1 : ℝ) • abxLam P s q v)| ≤
      |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) * ‖v‖ := fun q v i => by
    rw [one_smul, abxLam_coord]; exact abxE_abs_le P s q v i
  refine ⟨fun q hq => (hgY q hq).contDiffWithinAt, fun q hq => ?_, fun q hq => ?_⟩
  · set Ls := |s| * (1 + 4 * Scales.mt P * |s| * r) with hLsr
    have hqr := hr q hq
    have hLq : |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) ≤ Ls := by
      rw [hLsr]; gcongr
    rw [norm_iteratedFDeriv_one]
    have hM := (h1 q hq 0).trans' (norm_nonneg _)
    have hLn : 0 ≤ Ls := abx_Ls_nonneg P s ((norm_nonneg q).trans hqr)
    have hM0 : 0 ≤ M₁ := (norm_nonneg _).trans (h1 q hq 0)
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fc1 hrel hYd (mem_univ q |> fun _ => hq) ((hg q hq).differentiableAt (by simp)) v]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ‖E7.coord i.succ ((1 : ℝ) • abxLam P s q v) •
        DIter P [i] g (abxBase P s u q)‖ ≤ Ls * ‖v‖ * M₁ := by
      intro i _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hcoord q v i).trans (mul_le_mul_of_nonneg_right hLq (norm_nonneg _))) (h1 q hq i)
        (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [norm_nonneg v]
  · set Ls := |s| * (1 + 4 * Scales.mt P * |s| * r) with hLsr
    have hqr := hr q hq
    have hLq : |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) ≤ Ls := by
      rw [hLsr]; gcongr
    have hLn : 0 ≤ Ls := abx_Ls_nonneg P s ((norm_nonneg q).trans hqr)
    have hM1 : 0 ≤ M₁ := (norm_nonneg _).trans (h1 q hq 0)
    have hM2 : 0 ≤ M₂ := (norm_nonneg _).trans (h2 q hq 0 0)
    have hn : ‖iteratedFDeriv ℝ 2 (fun q => g (abxBase P s u q)) q‖ =
        ‖fderiv ℝ (fderiv ℝ (fun q => g (abxBase P s u q))) q‖ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    rw [hn]
    have hB : 0 ≤ 36 * Ls ^ 2 * M₂ + 24 * (Scales.mt P * s ^ 2) * M₁ := by positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hB fun w => ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fc2 hrel hU hY hΛ hg hq w v]
    refine (norm_sum_le _ _).trans ?_
    have hTE : ∀ i : Fin 6, |abxTE P 1 s i w v| ≤ 4 * (Scales.mt P * s ^ 2) * ‖w‖ * ‖v‖ := fun i => by
      have h := abxTE_norm P zero_le_one s i
      have h' := (abxTE P 1 s i).le_opNorm w
      have h'' := ((abxTE P 1 s i) w).le_opNorm v
      rw [Real.norm_eq_abs] at h''
      calc |abxTE P 1 s i w v| ≤ ‖(abxTE P 1 s i) w‖ * ‖v‖ := h''
        _ ≤ (‖abxTE P 1 s i‖ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right h' (norm_nonneg _)
        _ ≤ (4 * (1 * Scales.mt P * s ^ 2) * ‖w‖) * ‖v‖ := by gcongr
        _ = _ := by ring
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 6)),
        ‖E7.coord i.succ ((1 : ℝ) • abxLam P s q v) •
            ∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w) • DIter P [j] (DIter P [i] g) (abxBase P s u q) +
          E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q w v) • DIter P [i] g (abxBase P s u q)‖ ≤
        (6 * Ls ^ 2 * M₂ + 4 * (Scales.mt P * s ^ 2) * M₁) * ‖w‖ * ‖v‖ := by
      intro i _
      refine (norm_add_le _ _).trans ?_
      have ha : ‖E7.coord i.succ ((1 : ℝ) • abxLam P s q v) •
            ∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w) • DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤
          (Ls * ‖v‖) * (6 * (Ls * ‖w‖) * M₂) := by
        rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul ((hcoord q v i).trans (mul_le_mul_of_nonneg_right hLq (norm_nonneg _))) ?_
          (norm_nonneg _) (by positivity)
        refine (norm_sum_le _ _).trans ?_
        have hj : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
            ‖E7.coord j.succ ((1 : ℝ) • abxLam P s q w) • DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤
              (Ls * ‖w‖) * M₂ := by
          intro j _
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul ((hcoord q w j).trans (mul_le_mul_of_nonneg_right hLq (norm_nonneg _))) (h2 q hq i j)
            (norm_nonneg _) (by positivity)
        refine (Finset.sum_le_card_nsmul _ _ _ hj).trans ?_
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith [norm_nonneg w]
      have hb : ‖E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q w v) • DIter P [i] g (abxBase P s u q)‖ ≤
          4 * (Scales.mt P * s ^ 2) * ‖w‖ * ‖v‖ * M₁ := by
        rw [norm_smul, Real.norm_eq_abs, one_smul, abxLam_fderiv_coord]
        exact mul_le_mul (hTE i) (h1 q hq i) (norm_nonneg _) (by positivity)
      nlinarith [ha, hb]
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [norm_nonneg w, norm_nonneg v, mul_nonneg (norm_nonneg w) (norm_nonneg v)]

end Approx
end EinsteinSmallDiameter
