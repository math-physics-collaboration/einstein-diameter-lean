import EinsteinSmallDiameter.Approx.AtlasBulkFlowAux6
import EinsteinSmallDiameter.Approx.AtlasBulkJet3Aux7

/-!
# Third derivative of `g ∘ abxBase` (companion of `abx_comp_jets`)

The coframe `abxLam` is affine in `q`, so its second derivative vanishes in the coordinates that enter `fc3`; the third derivative of
`g ∘ Y` is then bounded by `216 Ls³ M₃ + 432 (m̃ s²) Ls M₂` with `Ls = |s|(1 + 4m̃|s|r)`.
-/

open scoped ContDiff Manifold
open Set Filter Topology Bundle Manifold Metric

namespace EinsteinSmallDiameter
namespace Approx
namespace Jet3

open Construction Existence Nil Curv RminLip BulkTorsion ChartNorm

/-- The second derivative of the coframe has vanishing coordinates `1..6`. -/
theorem abxLam_fderiv2_coord (P : Params) (s : ℝ) (q u w v : E7) (j : Fin 6) :
    E7.coord j.succ (fderiv ℝ (fderiv ℝ (abxLam P s)) q u w v) = 0 := by
  have hΛ' : ContDiff ℝ ∞ (fderiv ℝ (abxLam P s)) := (abxLam_contDiff P s).fderiv_right (m := ∞) (by simp)
  have hΛ'd : Differentiable ℝ (fderiv ℝ (abxLam P s)) := hΛ'.differentiable (by simp)
  let A2 : E7 → E7 →L[ℝ] E7 := fun q' => fderiv ℝ (abxLam P s) q' w
  have hA2d : DifferentiableAt ℝ A2 q := (hΛ'd q).clm_apply (differentiableAt_const w)
  have hA2e : fderiv ℝ A2 q u = fderiv ℝ (fderiv ℝ (abxLam P s)) q u w := cn_fd_apply (hΛ'd q) w u
  have hc := j3_coef_hasFDerivAt hA2d 1 j.succ v
  have hconst : (fun q' => E7.coord j.succ ((1 : ℝ) • A2 q' v)) = fun _ => abxTE P 1 s j w v := by
    funext q'
    rw [one_smul]
    exact abxLam_fderiv_coord P s q' w v j
  rw [hconst] at hc
  have h0 := congrArg (fun L => L u) (hc.unique (hasFDerivAt_const _ q))
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.zero_apply] at h0
  rw [hA2e] at h0
  simpa [E7.coord_smul] using h0

theorem abx_comp_jets3 (P : Params) (s : ℝ) (u : E6) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : E6 → V) {U : Set E7} (hU : IsOpen U) {r : ℝ} (hr : ∀ q ∈ U, ‖q‖ ≤ r)
    (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (abxBase P s u q)) {M₂ M₃ : ℝ}
    (h2 : ∀ q ∈ U, ∀ i j, ‖DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤ M₂)
    (h3 : ∀ q ∈ U, ∀ i j k, ‖DIter P [k] (DIter P [j] (DIter P [i] g)) (abxBase P s u q)‖ ≤ M₃) :
    ∀ q ∈ U, ‖iteratedFDeriv ℝ 3 (fun q => g (abxBase P s u q)) q‖ ≤
      216 * (|s| * (1 + 4 * Scales.mt P * |s| * r)) ^ 3 * M₃ +
        432 * (Scales.mt P * s ^ 2) * (|s| * (1 + 4 * Scales.mt P * |s| * r)) * M₂ := by
  intro q hq
  have hm : 0 ≤ Scales.mt P := abx_mt_nonneg P
  have hY := abx_base_contDiff P s u
  have hΛ := abxLam_contDiff P s
  have hrel : FrameRel P 1 (abxLam P s) (abxBase P s u) U := fun q _ v => abx_frameRel P s u q (mem_univ q) v
  set Ls := |s| * (1 + 4 * Scales.mt P * |s| * r) with hLsr
  have hqr := hr q hq
  have hLq : |s| * (1 + 4 * Scales.mt P * |s| * ‖q‖) ≤ Ls := by
    rw [hLsr]; gcongr
  have hLn : 0 ≤ Ls := abx_Ls_nonneg P s ((norm_nonneg q).trans hqr)
  have hM2 : 0 ≤ M₂ := (norm_nonneg _).trans (h2 q hq 0 0)
  have hM3 : 0 ≤ M₃ := (norm_nonneg _).trans (h3 q hq 0 0 0)
  have hcoord : ∀ x (i : Fin 6), |E7.coord i.succ ((1 : ℝ) • abxLam P s q x)| ≤ Ls * ‖x‖ := fun x i => by
    rw [one_smul, abxLam_coord]
    exact (abxE_abs_le P s q x i).trans (mul_le_mul_of_nonneg_right hLq (norm_nonneg _))
  have hTE : ∀ (i : Fin 6) (a b : E7), |abxTE P 1 s i a b| ≤ 4 * (Scales.mt P * s ^ 2) * ‖a‖ * ‖b‖ := fun i a b => by
    have h := abxTE_norm P zero_le_one s i
    have h' := (abxTE P 1 s i).le_opNorm a
    have h'' := ((abxTE P 1 s i) a).le_opNorm b
    rw [Real.norm_eq_abs] at h''
    calc |abxTE P 1 s i a b| ≤ ‖(abxTE P 1 s i) a‖ * ‖b‖ := h''
      _ ≤ (‖abxTE P 1 s i‖ * ‖a‖) * ‖b‖ := mul_le_mul_of_nonneg_right h' (norm_nonneg _)
      _ ≤ (4 * (1 * Scales.mt P * s ^ 2) * ‖a‖) * ‖b‖ := by gcongr
      _ = _ := by ring
  have hdΛ : ∀ (i : Fin 6) (a b : E7), |E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q a b)| ≤
      4 * (Scales.mt P * s ^ 2) * ‖a‖ * ‖b‖ := fun i a b => by
    rw [one_smul, abxLam_fderiv_coord]; exact hTE i a b
  set T := 4 * (Scales.mt P * s ^ 2) with hT
  have hT0 : 0 ≤ T := by positivity
  have hn : ‖iteratedFDeriv ℝ 3 (fun q => g (abxBase P s u q)) q‖ =
      ‖iteratedFDeriv ℝ 2 (fderiv ℝ (fun q => g (abxBase P s u q))) q‖ :=
    (norm_iteratedFDeriv_fderiv (n := 2)).symm
  rw [hn]
  have hB : 0 ≤ 216 * Ls ^ 3 * M₃ + 432 * (Scales.mt P * s ^ 2) * Ls * M₂ := by positivity
  refine ContinuousMultilinearMap.opNorm_le_bound hB (fun m => ?_)
  rw [iteratedFDeriv_two_apply]
  simp only [Fin.prod_univ_two]
  set u' := m 0
  set w' := m 1
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v' => ?_
  rw [fc3 hrel hU hY hΛ hg hq u' w' v']
  refine (norm_sum_le _ _).trans ?_
  -- the inner sums
  have hS2 : ∀ (i : Fin 6) (x y : E7), ‖∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q x) •
      DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤ 6 * (Ls * ‖x‖) * M₂ := fun i x y => by
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
        ‖E7.coord j.succ ((1 : ℝ) • abxLam P s q x) • DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤
          (Ls * ‖x‖) * M₂ := fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hcoord x j) (h2 q hq i j) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ hj).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [norm_nonneg x]
  have hS2d : ∀ (i : Fin 6) (a b : E7), ‖∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q a b) •
      DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤ 6 * (T * ‖a‖ * ‖b‖) * M₂ := fun i a b => by
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
        ‖E7.coord j.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q a b) • DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤
          (T * ‖a‖ * ‖b‖) * M₂ := fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hdΛ j a b) (h2 q hq i j) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_card_nsmul _ _ _ hj).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [norm_nonneg a, norm_nonneg b]
  have hS3 : ∀ (i : Fin 6), ‖∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w') •
      ∑ k : Fin 6, E7.coord k.succ ((1 : ℝ) • abxLam P s q u') •
        DIter P [k] (DIter P [j] (DIter P [i] g)) (abxBase P s u q)‖ ≤
      6 * (Ls * ‖w'‖) * (6 * (Ls * ‖u'‖) * M₃) := fun i => by
    refine (norm_sum_le _ _).trans ?_
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin 6)),
        ‖E7.coord j.succ ((1 : ℝ) • abxLam P s q w') •
          ∑ k : Fin 6, E7.coord k.succ ((1 : ℝ) • abxLam P s q u') •
            DIter P [k] (DIter P [j] (DIter P [i] g)) (abxBase P s u q)‖ ≤
          (Ls * ‖w'‖) * (6 * (Ls * ‖u'‖) * M₃) := fun j _ => by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hcoord w' j) ?_ (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans ?_
      have hk : ∀ k ∈ (Finset.univ : Finset (Fin 6)),
          ‖E7.coord k.succ ((1 : ℝ) • abxLam P s q u') • DIter P [k] (DIter P [j] (DIter P [i] g)) (abxBase P s u q)‖ ≤
            (Ls * ‖u'‖) * M₃ := fun k _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hcoord u' k) (h3 q hq i j k) (norm_nonneg _) (by positivity)
      refine (Finset.sum_le_card_nsmul _ _ _ hk).trans ?_
      simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      nlinarith [norm_nonneg u']
    refine (Finset.sum_le_card_nsmul _ _ _ hj).trans ?_
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    nlinarith [norm_nonneg w', norm_nonneg u']
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin 6)), ‖
      (E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q u' v') •
            ∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w') • DIter P [j] (DIter P [i] g) (abxBase P s u q) +
          E7.coord i.succ ((1 : ℝ) • abxLam P s q v') •
            (∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q u' w') •
                DIter P [j] (DIter P [i] g) (abxBase P s u q) +
              ∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w') •
                ∑ k : Fin 6, E7.coord k.succ ((1 : ℝ) • abxLam P s q u') •
                  DIter P [k] (DIter P [j] (DIter P [i] g)) (abxBase P s u q)) +
          E7.coord i.succ ((1 : ℝ) • fderiv ℝ (fderiv ℝ (abxLam P s)) q u' w' v') • DIter P [i] g (abxBase P s u q) +
          E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q w' v') •
            ∑ k : Fin 6, E7.coord k.succ ((1 : ℝ) • abxLam P s q u') •
              DIter P [k] (DIter P [i] g) (abxBase P s u q))‖ ≤
      (216 * Ls ^ 3 * M₃ + 432 * (Scales.mt P * s ^ 2) * Ls * M₂) / 6 * ‖u'‖ * ‖w'‖ * ‖v'‖ := by
    intro i _
    have z0 : E7.coord i.succ ((1 : ℝ) • fderiv ℝ (fderiv ℝ (abxLam P s)) q u' w' v') = 0 := by
      rw [one_smul]; exact abxLam_fderiv2_coord P s q u' w' v' i
    rw [z0, zero_smul, add_zero]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    have a1 : ‖E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q u' v') •
        ∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w') • DIter P [j] (DIter P [i] g) (abxBase P s u q)‖ ≤
        (T * ‖u'‖ * ‖v'‖) * (6 * (Ls * ‖w'‖) * M₂) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hdΛ i u' v') (hS2 i w' w') (norm_nonneg _) (by positivity)
    have a2 : ‖E7.coord i.succ ((1 : ℝ) • abxLam P s q v') •
        (∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q u' w') •
            DIter P [j] (DIter P [i] g) (abxBase P s u q) +
          ∑ j : Fin 6, E7.coord j.succ ((1 : ℝ) • abxLam P s q w') •
            ∑ k : Fin 6, E7.coord k.succ ((1 : ℝ) • abxLam P s q u') •
              DIter P [k] (DIter P [j] (DIter P [i] g)) (abxBase P s u q))‖ ≤
        (Ls * ‖v'‖) * (6 * (T * ‖u'‖ * ‖w'‖) * M₂ + 6 * (Ls * ‖w'‖) * (6 * (Ls * ‖u'‖) * M₃)) := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul (hcoord v' i) ?_ (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add (hS2d i u' w') (hS3 i))
    have a4 : ‖E7.coord i.succ ((1 : ℝ) • fderiv ℝ (abxLam P s) q w' v') •
        ∑ k : Fin 6, E7.coord k.succ ((1 : ℝ) • abxLam P s q u') • DIter P [k] (DIter P [i] g) (abxBase P s u q)‖ ≤
        (T * ‖w'‖ * ‖v'‖) * (6 * (Ls * ‖u'‖) * M₂) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hdΛ i w' v') (hS2 i u' u') (norm_nonneg _) (by positivity)
    have hTe : T = 4 * (Scales.mt P * s ^ 2) := hT
    have n1 := norm_nonneg u'
    have n2 := norm_nonneg w'
    have n3 := norm_nonneg v'
    have hk : 0 ≤ ‖u'‖ * ‖w'‖ * ‖v'‖ := by positivity
    have hL3 : 0 ≤ Ls ^ 3 * M₃ := by positivity
    have hL2 : 0 ≤ (Scales.mt P * s ^ 2) * Ls * M₂ := by positivity
    have key : (T * ‖u'‖ * ‖v'‖) * (6 * (Ls * ‖w'‖) * M₂) +
        (Ls * ‖v'‖) * (6 * (T * ‖u'‖ * ‖w'‖) * M₂ + 6 * (Ls * ‖w'‖) * (6 * (Ls * ‖u'‖) * M₃)) +
        (T * ‖w'‖ * ‖v'‖) * (6 * (Ls * ‖u'‖) * M₂) =
        (216 * Ls ^ 3 * M₃ + 432 * (Scales.mt P * s ^ 2) * Ls * M₂) / 6 * ‖u'‖ * ‖w'‖ * ‖v'‖ := by
      rw [hTe]; ring
    linarith [a1, a2, a4, key]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [norm_nonneg u', norm_nonneg w', norm_nonneg v']

end Jet3
end Approx
end EinsteinSmallDiameter
