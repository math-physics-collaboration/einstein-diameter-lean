import EinsteinSmallDiameter.Approx.BulkTorsionAssembly
import EinsteinSmallDiameter.G2.E7Basic

/-!
# `ChartNormFC`: the frame chain rule on `ℝ⁷` (`ChartNorm*`)

For `Y : ℝ⁷ → ℝ⁶` with `dY_q v = Σ_i (ρΛ_q v)_{i+1} E_i(Y q)` (`E_i` the frame), the derivatives of `g ∘ Y`
are given by the frame derivatives `DIter [i] g`, `DIter [j,i] g` of `g`.
-/

open scoped ContDiff Manifold
open Filter

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace EinsteinSmallDiameter
namespace Approx
namespace ChartNorm

open Construction Existence Nil Curv BulkTorsion

theorem cn_abs_coord_le (i : Fin 7) (p : E7) : |E7.coord i p| ≤ ‖p‖ := by
  have h1 : ‖p‖ ^ 2 = ∑ j, E7.coord j p * E7.coord j p := E7.norm_sq_eq p
  have h2 : E7.coord i p * E7.coord i p ≤ ∑ j, E7.coord j p * E7.coord j p :=
    Finset.single_le_sum (f := fun j ↦ E7.coord j p * E7.coord j p) (fun j _ ↦ mul_self_nonneg _)
      (Finset.mem_univ i)
  have h3 : E7.coord i p ^ 2 ≤ ‖p‖ ^ 2 := by
    rw [h1]; nlinarith [h2]
  exact abs_le_of_sq_le_sq h3 (norm_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The relation `dY = Σ_i (ρΛ·)_{i+1} E_i(Y)` on `U`. -/
def FrameRel (P : Params) (ρ : ℝ) (Λ : E7 → E7 →L[ℝ] E7) (Y : E7 → E6) (U : Set E7) : Prop :=
  ∀ q ∈ U, ∀ v, fderiv ℝ Y q v = ∑ i : Fin 6, E7.coord i.succ (ρ • Λ q v) • Xf P i (Y q)

theorem cn_fd_apply {D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : D → D →L[ℝ] F} {p : D}
    (hf : DifferentiableAt ℝ f p) (c e : D) :
    fderiv ℝ (fun q => f q c) p e = fderiv ℝ f p e c := by
  rw [fderiv_clm_apply hf (differentiableAt_const c : DifferentiableAt ℝ (fun _ : D => c) p)]
  simp

/-- First frame chain rule. -/
theorem fc1 {P : Params} {ρ : ℝ} {Λ : E7 → E7 →L[ℝ] E7} {Y : E7 → E6} {U : Set E7}
    (hrel : FrameRel P ρ Λ Y U) (hY : Differentiable ℝ Y) {g : E6 → V} {q : E7} (hq : q ∈ U)
    (hg : DifferentiableAt ℝ g (Y q)) (v : E7) :
    fderiv ℝ (fun p => g (Y p)) q v =
      ∑ i : Fin 6, E7.coord i.succ (ρ • Λ q v) • DIter P [i] g (Y q) := by
  show fderiv ℝ (g ∘ Y) q v = _
  rw [fderiv_comp q hg (hY q)]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hrel q hq v, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul]
  rfl

/-- Second frame chain rule. -/
theorem fc2 {P : Params} {ρ : ℝ} {Λ : E7 → E7 →L[ℝ] E7} {Y : E7 → E6} {U : Set E7}
    (hrel : FrameRel P ρ Λ Y U) (hU : IsOpen U) (hY : ContDiff ℝ ∞ Y) (hΛ : ContDiff ℝ ∞ Λ)
    {g : E6 → V} (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (Y q)) {q : E7} (hq : q ∈ U) (w v : E7) :
    fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q w v =
      ∑ i : Fin 6, (E7.coord i.succ (ρ • Λ q v) •
          ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q w) • DIter P [j] (DIter P [i] g) (Y q) +
        E7.coord i.succ (ρ • fderiv ℝ Λ q w v) • DIter P [i] g (Y q)) := by
  have hYd : Differentiable ℝ Y := hY.differentiable (by simp)
  have hgY : ∀ q' ∈ U, ContDiffAt ℝ ∞ (fun p => g (Y p)) q' := fun q' hq' =>
    (hg q' hq').comp q' (hY.contDiffAt)
  have hdd : DifferentiableAt ℝ (fderiv ℝ (fun p => g (Y p))) q :=
    ((hgY q hq).fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hev : (fun q' => fderiv ℝ (fun p => g (Y p)) q' v) =ᶠ[nhds q]
      (fun q' => ∑ i : Fin 6, E7.coord i.succ (ρ • Λ q' v) • DIter P [i] g (Y q')) := by
    filter_upwards [hU.mem_nhds hq] with q' hq'
    exact fc1 hrel hYd hq' (((hg q' hq').differentiableAt (by simp))) v
  have h1 : fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q w v =
      fderiv ℝ (fun q' => fderiv ℝ (fun p => g (Y p)) q' v) q w := (cn_fd_apply hdd v w).symm
  rw [h1, hev.fderiv_eq]
  -- derivative of the sum
  have hcoef : ∀ i : Fin 6, HasFDerivAt (fun q' => E7.coord i.succ (ρ • Λ q' v))
      ((ρ • (E7.coord i.succ).comp (ContinuousLinearMap.apply ℝ E7 v)).comp (fderiv ℝ Λ q)) q := by
    intro i
    have hL : HasFDerivAt (fun A : E7 →L[ℝ] E7 => (ρ • (E7.coord i.succ).comp (ContinuousLinearMap.apply ℝ E7 v)) A)
        (ρ • (E7.coord i.succ).comp (ContinuousLinearMap.apply ℝ E7 v)) (Λ q) :=
      (ρ • (E7.coord i.succ).comp (ContinuousLinearMap.apply ℝ E7 v)).hasFDerivAt
    have hc := hL.comp q ((hΛ.differentiable (by simp) q).hasFDerivAt)
    have e : (fun q' => E7.coord i.succ (ρ • Λ q' v)) =
        (fun A : E7 →L[ℝ] E7 => (ρ • (E7.coord i.succ).comp (ContinuousLinearMap.apply ℝ E7 v)) A) ∘ Λ := by
      funext q'
      simp [E7.coord_smul]
    rw [e]
    exact hc
  have hci : ∀ i : Fin 6, DifferentiableAt ℝ (fun q' => E7.coord i.succ (ρ • Λ q' v)) q :=
    fun i => (hcoef i).differentiableAt
  have hgd : ∀ (l : List (Fin 6)), ∀ z ∈ Y '' U, ContDiffAt ℝ ∞ (DIter P l g) z :=
    DIter_contDiffAt P g (fun z hz => by
      obtain ⟨q', hq', rfl⟩ := hz; exact hg q' hq')
  have hGi : ∀ i : Fin 6, DifferentiableAt ℝ (fun q' => DIter P [i] g (Y q')) q := by
    intro i
    have := (hgd [i] (Y q) ⟨q, hq, rfl⟩).comp q hY.contDiffAt
    exact (this.differentiableAt (by simp))
  have hA : ∀ i ∈ Finset.univ, DifferentiableAt ℝ
      (fun q' => E7.coord i.succ (ρ • Λ q' v) • DIter P [i] g (Y q')) q :=
    fun i _ => (hci i).smul (hGi i)
  rw [fderiv_fun_sum hA]
  simp only [ContinuousLinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fderiv_fun_smul (hci i) (hGi i)]
  have hGi' := fc1 hrel hYd hq ((hgd [i] (Y q) ⟨q, hq, rfl⟩).differentiableAt (by simp)) w
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply,
    (hcoef i).fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_smul', Pi.smul_apply,
    ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [hGi']
  simp only [E7.coord_smul, smul_eq_mul]

/-- `|coord_i(ρ x)| ≤ |ρ| ‖x‖`. -/
theorem cn_coord_smul_le (ρ : ℝ) (i : Fin 7) (x : E7) : ‖E7.coord i (ρ • x)‖ ≤ |ρ| * ‖x‖ := by
  rw [Real.norm_eq_abs, E7.coord_smul, abs_mul]
  exact mul_le_mul_of_nonneg_left (cn_abs_coord_le i x) (abs_nonneg _)

/-- First-order bound from the frame chain rule. -/
theorem fc1_bound {P : Params} {ρ : ℝ} {Λ : E7 → E7 →L[ℝ] E7} {Y : E7 → E6} {U : Set E7}
    (hrel : FrameRel P ρ Λ Y U) (hY : Differentiable ℝ Y) {g : E6 → V} {q : E7} (hq : q ∈ U)
    (hg : DifferentiableAt ℝ g (Y q)) {b1 : ℝ} (hb1 : ∀ i, ‖DIter P [i] g (Y q)‖ ≤ b1) (v : E7) :
    ‖fderiv ℝ (fun p => g (Y p)) q v‖ ≤ 6 * (|ρ| * ‖Λ q‖ * ‖v‖) * b1 := by
  rw [fc1 hrel hY hq hg v]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i : Fin 6, ‖E7.coord i.succ (ρ • Λ q v) • DIter P [i] g (Y q)‖ ≤ (|ρ| * ‖Λ q‖ * ‖v‖) * b1 := by
    intro i
    rw [norm_smul]
    have h1 : ‖E7.coord i.succ (ρ • Λ q v)‖ ≤ |ρ| * ‖Λ q‖ * ‖v‖ :=
      (cn_coord_smul_le ρ _ _).trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left ((Λ q).le_opNorm v) (abs_nonneg _))
    exact mul_le_mul h1 (hb1 i) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => this i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

theorem cn_nrm2 {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B]
    [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C] (T : A →L[ℝ] B →L[ℝ] C) (x : A) (y : B) :
    ‖T x y‖ ≤ ‖T‖ * ‖x‖ * ‖y‖ := by
  calc ‖T x y‖ ≤ ‖T x‖ * ‖y‖ := (T x).le_opNorm y
    _ ≤ (‖T‖ * ‖x‖) * ‖y‖ := by gcongr; exact T.le_opNorm x

/-- Second-order bound from the frame chain rule. -/
theorem fc2_bound {P : Params} {ρ : ℝ} {Λ : E7 → E7 →L[ℝ] E7} {Y : E7 → E6} {U : Set E7}
    (hrel : FrameRel P ρ Λ Y U) (hU : IsOpen U) (hY : ContDiff ℝ ∞ Y) (hΛ : ContDiff ℝ ∞ Λ)
    {g : E6 → V} (hg : ∀ q ∈ U, ContDiffAt ℝ ∞ g (Y q)) {q : E7} (hq : q ∈ U) {b1 b2 : ℝ}
    (hb1 : ∀ i, ‖DIter P [i] g (Y q)‖ ≤ b1) (hb2 : ∀ i j, ‖DIter P [j] (DIter P [i] g) (Y q)‖ ≤ b2)
    (w v : E7) :
    ‖fderiv ℝ (fderiv ℝ (fun p => g (Y p))) q w v‖ ≤
      6 * (|ρ| * ‖fderiv ℝ Λ q‖ * ‖w‖ * ‖v‖) * b1 +
        36 * (|ρ| * ‖Λ q‖ * ‖v‖) * (|ρ| * ‖Λ q‖ * ‖w‖) * b2 := by
  rw [fc2 hrel hU hY hΛ hg hq w v]
  refine (norm_sum_le _ _).trans ?_
  have hΛv : ‖Λ q v‖ ≤ ‖Λ q‖ * ‖v‖ := (Λ q).le_opNorm v
  have hΛw : ‖Λ q w‖ ≤ ‖Λ q‖ * ‖w‖ := (Λ q).le_opNorm w
  have hdΛ : ‖fderiv ℝ Λ q w v‖ ≤ ‖fderiv ℝ Λ q‖ * ‖w‖ * ‖v‖ := cn_nrm2 (fderiv ℝ Λ q) w v
  have hc1 : ∀ i : Fin 6, ‖E7.coord i.succ (ρ • Λ q v)‖ ≤ |ρ| * ‖Λ q‖ * ‖v‖ := fun i =>
    (cn_coord_smul_le ρ _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΛv (abs_nonneg _))
  have hc2 : ∀ j : Fin 6, ‖E7.coord j.succ (ρ • Λ q w)‖ ≤ |ρ| * ‖Λ q‖ * ‖w‖ := fun j =>
    (cn_coord_smul_le ρ _ _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΛw (abs_nonneg _))
  have hc3 : ∀ i : Fin 6, ‖E7.coord i.succ (ρ • fderiv ℝ Λ q w v)‖ ≤ |ρ| * ‖fderiv ℝ Λ q‖ * ‖w‖ * ‖v‖ := fun i =>
    (cn_coord_smul_le ρ _ _).trans (by
      rw [mul_assoc, mul_assoc, ← mul_assoc ‖fderiv ℝ Λ q‖]
      exact mul_le_mul_of_nonneg_left hdΛ (abs_nonneg _))
  have hinner : ∀ i : Fin 6, ‖∑ j : Fin 6, E7.coord j.succ (ρ • Λ q w) • DIter P [j] (DIter P [i] g) (Y q)‖ ≤
      6 * (|ρ| * ‖Λ q‖ * ‖w‖) * b2 := by
    intro i
    refine (norm_sum_le _ _).trans ?_
    have : ∀ j : Fin 6, ‖E7.coord j.succ (ρ • Λ q w) • DIter P [j] (DIter P [i] g) (Y q)‖ ≤
        (|ρ| * ‖Λ q‖ * ‖w‖) * b2 := fun j => by
      rw [norm_smul]
      exact mul_le_mul (hc2 j) (hb2 i j) (norm_nonneg _) (by positivity)
    refine (Finset.sum_le_sum fun j _ => this j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  have hper : ∀ i : Fin 6, ‖E7.coord i.succ (ρ • Λ q v) •
        ∑ j : Fin 6, E7.coord j.succ (ρ • Λ q w) • DIter P [j] (DIter P [i] g) (Y q) +
      E7.coord i.succ (ρ • fderiv ℝ Λ q w v) • DIter P [i] g (Y q)‖ ≤
      (|ρ| * ‖Λ q‖ * ‖v‖) * (6 * (|ρ| * ‖Λ q‖ * ‖w‖) * b2) + (|ρ| * ‖fderiv ℝ Λ q‖ * ‖w‖ * ‖v‖) * b1 := by
    intro i
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      exact mul_le_mul (hc1 i) (hinner i) (norm_nonneg _) (by positivity)
    · rw [norm_smul]
      exact mul_le_mul (hc3 i) (hb1 i) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum fun i _ => hper i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact le_of_eq (by ring)

end ChartNorm
end Approx
end EinsteinSmallDiameter
